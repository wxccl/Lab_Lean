"""Decode the buffered nonzero NI-DAQmx output subset of labscript-devices v3.3.0.

The layout and the worker's final duplicate exclusion are documented at
9d7ce7a3fe7b59a19be21d66ab0abe2a251e91ea. Output is the submitted command
trace. The first sample is an assignment, independent of earlier line state.
"""
from __future__ import annotations

from decimal import Decimal
import re

import numpy as np


DO_LINE = re.compile(r"(port[0-9]+)/line([0-9]+)")
AO_LINE = re.compile(r"ao[0-9]+")


def _mapping(config, field):
    result = config.get(field, {})
    if (
        not isinstance(result, dict)
        or any(not isinstance(k, str) or not k or not isinstance(v, str) for k, v in result.items())
        or len(set(result.values())) != len(result)
    ):
        raise ValueError(f"NI {field} wiring needs unique channel names and ports")
    return result


def _columns(table, kind, names, times, dataset):
    if (
        not isinstance(table, np.ndarray)
        or table.ndim != 1
        or not table.dtype.names
        or len(table) != len(times)
        or len(table) < 2
    ):
        raise ValueError(f"{dataset}: exactly one record per rising tick plus recognised completion edge required")
    columns = set(table.dtype.names)
    if columns != names:
        raise ValueError(f"{dataset}: mapped fields differ from the compiled table {sorted(columns)}")
    for name in columns:
        field = table.dtype.fields[name][0]
        if kind == "digital" and (field.kind, field.itemsize) not in {("u", 1), ("u", 2), ("u", 4)}:
            raise ValueError(f"{dataset}.{name}: packed port must be uint8/16/32")
        if kind == "analog":
            if (field.kind, field.itemsize) != ("f", 4):
                raise ValueError(f"{dataset}.{name}: analog sample must be float32")
            if not np.all(np.isfinite(table[name])):
                first = int(np.flatnonzero(~np.isfinite(table[name]))[0])
                raise ValueError(f"{dataset}[{first}].{name}: non-finite analog sample")
    if not any(np.any(table[name]) for name in columns):
        raise ValueError(f"{dataset}: worker uses static all-zero fallback, not verified on clock")
    for name in sorted(columns):
        if table[name][-1] != table[name][-2]:
            raise ValueError(f"{dataset}[{len(table)-1}].{name}: terminal duplicate differs from previous sample")


def _changes(samples, ticks, channel, kind, dataset, field, decoder):
    events = []
    last = None
    for index, (tick, sample) in enumerate(zip(ticks, samples[:-1])):
        value = decoder(sample)
        if index == 0 or value != last:
            events.append({
                "channel": channel, "tick": tick, "kind": kind, "value": value,
                "location": f"{dataset}[{index}].{field}",
            })
            last = value
    return events


def decode_ni(tables: dict, config: dict, clocks: dict[str, list[int]]) -> list[dict]:
    """Project packed DO and float32 AO onto the explicitly bound rising clock."""
    device = config.get("device")
    if not isinstance(device, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", device):
        raise ValueError("NI device name is not a valid Labscript identifier")
    clock_name = config.get("clock_id")
    if not isinstance(clock_name, str):
        raise ValueError(f"{device}: NI requires a bound rising clock ID")
    ticks = clocks.get(clock_name)
    if (
        not ticks
        or any(type(tick) is not int or tick < 0 for tick in ticks)
        or any(left >= right for left, right in zip(ticks, ticks[1:]))
    ):
        raise ValueError(f"{device}: NI clock {clock_name} is missing or not strictly increasing")
    digital, analog = _mapping(config, "digital"), _mapping(config, "analog")
    if set(digital).intersection(analog):
        raise ValueError(f"{device}: one logical channel maps to both analog and digital outputs")
    for mode in ("static_DO", "static_AO"):
        if mode in config and config[mode] is not False:
            raise ValueError(f"{device}: {mode} is outside the buffered NI subset")

    required = {label for label, mapping in (("DO", digital), ("AO", analog)) if mapping}
    if not required or set(tables) != required:
        raise ValueError(f"{device}: mismatched NI tables and bindings, need {sorted(required)}")
    events = []
    if digital:
        dataset = f"/devices/{device}/DO"
        table = tables["DO"]
        parsed = {}
        for channel, connection in digital.items():
            match = DO_LINE.fullmatch(connection)
            if not match or len(match[2]) > 2:
                raise ValueError(f"{dataset}: invalid port and line {connection}")
            parsed[channel] = (match[1], int(match[2]))
        if len(set(parsed.values())) != len(parsed):
            raise ValueError(f"{dataset}: aliased physical output")
        _columns(table, "digital", {port for port, _ in parsed.values()}, ticks, dataset)
        for port in table.dtype.names:
            bits = table.dtype.fields[port][0].itemsize * 8
            lines = {index for field, index in parsed.values() if field == port}
            if max(lines) >= bits:
                raise ValueError(f"{dataset}.{port}: bound line exceeds packed port width")
            unbound_mask = ((1 << bits) - 1) ^ sum(1 << line for line in lines)
            unbound = np.flatnonzero(table[port] & unbound_mask)
            if len(unbound):
                raise ValueError(f"{dataset}[{int(unbound[0])}].{port}: asserted bit has no channel binding")
        for channel, (port, index) in parsed.items():
            def bit(sample, mask=1 << index):
                return bool(int(sample) & mask)

            events.extend(_changes(table[port], ticks, channel, "digital", dataset, port, bit))
    if analog:
        dataset = f"/devices/{device}/AO"
        if any(not AO_LINE.fullmatch(connection) for connection in analog.values()):
            raise ValueError(f"{dataset}: expected aoN analog channel names")
        table = tables["AO"]
        _columns(table, "analog", set(analog.values()), ticks, dataset)

        def exact_voltage(sample):
            number = float(sample)
            return format(Decimal.from_float(number), "f") if number else "0"

        for channel, connection in analog.items():
            events.extend(_changes(table[connection], ticks, channel, "analog", dataset, connection, exact_voltage))
    return sorted(events, key=lambda event: (event["tick"], event["channel"]))
