import json
import h5py
import numpy as np
import pytest

from lab.suite.hdf import inspect_h5
from lab.suite.profile import pair, read_profile, verify_inventory


SOURCE = "gate.go_high(0)\ngate.go_low(0.0001)\n"
VERSIONS = {"labscript": "3.4", "labscript_devices": "3.4"}
DTYPE = np.dtype([("name", "S256"), ("class", h5py.string_dtype()),
                  ("parent", h5py.string_dtype()), ("parent port", h5py.string_dtype()),
                  ("properties", h5py.string_dtype())])


def _connections(f, *, port="p0", reverse=False):
    rows = [("prawn", "PrawnBlaster", "None", "None", "{}"),
            ("ni", "NI_DAQmx", "prawn", port, "{}")]
    ct = f.create_dataset("connection table", data=np.array(rows[::-1] if reverse else rows,
                                                           dtype=DTYPE), compression="gzip")
    ct.attrs["master_pseudoclock"] = "prawn"


@pytest.fixture
def instance(tmp_path):
    source = tmp_path / "timing.py"
    source.write_bytes(SOURCE.replace("\n", "\r\n").encode("utf-8"))
    standalone = tmp_path / "known-connection.h5"
    with h5py.File(standalone, "w") as fixture:
        _connections(fixture, reverse=True)
    profile = {"connection_sha256": inspect_h5(standalone)["connection_sha256"],
               "plugin_versions": VERSIONS}
    shot = tmp_path / "shot.h5"
    with h5py.File(shot, "w") as fixture:
        fixture.attrs["labscript_version"] = VERSIONS["labscript"]
        fixture.attrs["labscript_devices_version"] = VERSIONS["labscript_devices"]
        fixture.attrs["run number"] = 2
        fixture.create_dataset("script", data=SOURCE)
        _connections(fixture)
        g = fixture.create_group("globals")
        g.attrs["enabled"] = True
        g.attrs["duration"] = 0.001
        g.attrs["unused"] = h5py.Reference()
        recipe = g.create_group("my_group")
        recipe.attrs["duration"] = "arange(0, stop)"
        recipe.create_group("expansion").attrs["duration"] = "outer"
        fixture.create_dataset("/devices/ni/DO", data=np.array([0, 2, 0], dtype="<u4"))
    return source, shot, profile


def test_pair_exact_source_params_connection_versions(instance):
    source, path, profile = instance
    report = inspect_h5(path, ["/devices/ni/DO"])
    assert report["kind"] == "compiled"
    assert report["tables"]["/devices/ni/DO"].tolist() == [0, 2, 0]
    assert report["globals"] == {"duration": 0.001, "enabled": True, "unused": None}
    assert not pair(source, report, {"enabled": True, "duration": 0.001, "unused": None}, profile)


def test_expanded_parameters_are_exact_and_typed(instance):
    source, path, profile = instance
    report = inspect_h5(path)
    actual = report["globals"]
    cases = [{**actual, "enabled": 1}, {**actual, "duration": 0.0010000001}, {"enabled": True}]
    for altered in cases:
        assert "GLOBALS_MISMATCH" in {gap["reason"] for gap in pair(source, report, altered, profile)}


def test_globals_recipe_is_never_compiled_or_expanded(tmp_path):
    path = tmp_path / "recipe.h5"
    with h5py.File(path, "w") as f:
        recipe = f.create_group("globals/params")
        recipe.attrs["flag"] = "True"
        recipe.attrs["width"] = "eval('any expression')"
        recipe.create_group("expansion").attrs["width"] = "outer"
    row = inspect_h5(path)
    assert row["globals"] is None
    assert row["kind"] == "globals_only"
    assert row["compiled_sha256"] is None
    assert row["globals_recipe_groups"] == {"params": 2}


def test_append_changes_archive_and_not_compiled_dataset_digest(instance):
    _, path, _ = instance
    old = inspect_h5(path)
    with h5py.File(path, "a") as file:
        file["results/summary"] = [1, 2, 3]
    new = inspect_h5(path)
    assert old["archive_sha256"] != new["archive_sha256"]
    assert old["compiled_sha256"] == new["compiled_sha256"]
    assert new["append_layers"] == ["results"]
    with h5py.File(path, "a") as file:
        file["devices/ni/DO"][1] = 1
    assert inspect_h5(path)["compiled_sha256"] != old["compiled_sha256"]


def test_each_missing_or_mismatched_anchor_has_location(instance):
    source, path, profile = instance
    report = inspect_h5(path)
    source.write_text(SOURCE.replace("0.0001", "0.0002"), encoding="utf-8")
    report["plugin_versions"] = {"labscript": "3.5", "labscript_devices": "3.4"}
    broken = {**profile, "connection_sha256": "e" * 64}
    gaps = pair(source, report, None, broken)
    assert {gap["reason"] for gap in gaps} == {
        "SCRIPT_MISMATCH", "CONNECTION_MISMATCH", "VERSION_MISMATCH", "MISSING_EXPANDED_GLOBALS"}
    assert all(gap.get("location") for gap in gaps)


@pytest.mark.parametrize("layout", ["external-link", "soft-link", "external-data", "virtual", "reference"])
def test_unsafe_data_layout_is_never_returned(tmp_path, layout):
    fixture = tmp_path / "unsafe.h5"
    with h5py.File(fixture, "w") as f:
        f.create_group("devices/ni")
        parent = f["devices/ni"]
        if layout == "external-link":
            parent["DO"] = h5py.ExternalLink("other.h5", "/somewhere")
        elif layout == "soft-link":
            parent["DO"] = h5py.SoftLink("/target")
        elif layout == "external-data":
            parent.create_dataset("DO", (1,), "i", external=[("unavailable.raw", 0, 4)])
        elif layout == "virtual":
            virtual = h5py.VirtualLayout((1,), dtype=np.uint32)
            virtual[:] = h5py.VirtualSource("other.h5", "data", (1,))
            parent.create_virtual_dataset("DO", virtual)
        else:
            parent.create_dataset("DO", (1,), h5py.ref_dtype)
    row = inspect_h5(fixture, ["/devices/ni/DO"])
    assert row["kind"] == "unreadable"
    assert row["tables"] == {}
    assert row["gaps"][0]["reason"] == "UNREADABLE"


def test_profile_rejects_physical_port_alias(tmp_path):
    path = tmp_path / "profile.json"
    doc = {"schema_version": 1, "tick_ns": 1, "plugin_versions": VERSIONS,
           "clocks": [{"id": "c0", "dataset": "/devices/prawn/PULSE_PROGRAM_0",
                        "half_cycle_ticks": 10, "start_tick": 0, "minimum_half_period": 2,
                        "max_instructions": 500}],
           "ni": [{"device": "ni", "clock_id": "c0", "digital": {
               "one": "port0/line0", "alias": "port0/line00"}}]}
    path.write_text(json.dumps(doc), encoding="utf-8")
    with pytest.raises(ValueError, match="物理端口"):
        read_profile(path)
    del doc["ni"][0]["digital"]["alias"]
    path.write_text(json.dumps(doc), encoding="utf-8")
    assert read_profile(path)["ni"][0]["digital"] == {"one": "port0/line0"}


def test_inventory_pins_clock_index_and_port():
    def entry(name, klass, parent, port):
        return {"name": name, "class": klass, "parent": parent, "parent port": port}

    shot = {"master_pseudoclock": "pr",
            "prawn_properties": {"pr": {"clock_frequency": 1e8, "is_master_pseudoclock": True,
                                         "max_instructions": 30000,
                                         "external_clock_pin": "Content-Type: application/json null"}},
            "connection_rows": [
        entry("pr", "PrawnBlaster", "None", "None"),
        entry("pc", "_PrawnBlasterPseudoclock", "pr", "pseudoclock 0"),
        entry("line", "ClockLine", "pc", "GPIO 9"),
        entry("ni", "NI_PXIe_6363", "line", "internal"),
        entry("gate", "DigitalOut", "ni", "port0/line1")]}
    clock = {"id": "c", "dataset": "/devices/pr/PULSE_PROGRAM_0", "half_cycle_ticks": 10,
             "start_tick": 0, "max_instructions": 30000}
    ni = {"device": "ni", "clock_id": "c", "digital": {"gate": "port0/line1"}}
    profile = {"clocks": [clock], "ni": [ni], "tick_ns": 1}
    assert not verify_inventory(profile, shot)
    clock["half_cycle_ticks"] = 20
    assert verify_inventory(profile, shot)[0]["reason"] == "CLOCK_PROPERTIES_MISMATCH"
    clock["dataset"] = "/devices/pr/PULSE_PROGRAM_1"
    ni["digital"]["gate"] = "port0/line2"
    assert [item["reason"] for item in verify_inventory(profile, shot)] == [
        "CLOCK_LINEAGE_UNBOUND", "CHANNEL_MAP_MISMATCH"]


@pytest.mark.parametrize("property_name", ["properties", "unit conversion params"])
def test_canonical_tagged_properties_digest(tmp_path, property_name):
    def create(dest, props):
        with h5py.File(dest, "w") as file:
            table = file.create_dataset("connection table", data=np.array([
                ("pr", "PrawnBlaster", "None", "None", props)
            ], dtype=np.dtype([(name, DTYPE[name]) for name in DTYPE.names[:4]]
                               + [(property_name, h5py.string_dtype())])))
            table.attrs["master_pseudoclock"] = "pr"

    first, second = tmp_path / "first.h5", tmp_path / "second.h5"
    create(first, 'Content-Type: application/json {"b":1, "a":2}')
    create(second, 'Content-Type: application/json {"a":2,"b":1}')
    assert inspect_h5(first)["connection_sha256"] == inspect_h5(second)["connection_sha256"]
    create(second, 'Content-Type: application/json {"a":2,"a":1}')
    assert inspect_h5(second)["gaps"][0]["reason"] == "UNREADABLE_CONNECTION"


def test_connection_problem_retains_independent_script_witness(tmp_path):
    path = tmp_path / "shot.h5"
    with h5py.File(path, "w") as file:
        file["script"] = SOURCE
        file["devices/ni/DO"] = [0, 2, 0]
        file["connection table"] = np.array([
            ("a", "DigitalOut", "ni", "port0/line1", "{}"),
            ("b", "DigitalOut", "ni", "port0/line1", "{}"),
            ("ni", "NI_PXIe_6363", "None", "None", "{}")
        ], dtype=DTYPE)
    report = inspect_h5(path)
    assert report["gaps"][0]["reason"] == "UNREADABLE_CONNECTION"
    assert report["script_sha256"]
    source = tmp_path / "different.py"
    source.write_text("# different\n", encoding="utf-8")
    assert "SCRIPT_MISMATCH" in {gap["reason"] for gap in pair(source, report, None, None)}
