"""Emit one public synthetic Prawn/NI shot with the upstream Suite compiler.

Run in a disposable Python environment containing labscript 3.4.2 and
labscript-devices 3.3.0. This script owns all declarations and requests.
It accepts an output directory only and uses an isolated Suite profile.
"""
from pathlib import Path
import argparse
import os


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--request-one-tick-late", action="store_true",
                        help="keep compiled output fixed and shift the requested rising edge")
    args = parser.parse_args()
    target = args.output.resolve()
    target.mkdir(exist_ok=False)
    # Upstream docs mode skips the zlock client and HDF monkeypatch.
    os.environ["READTHEDOCS"] = "1"
    os.environ["MPLBACKEND"] = "Agg"
    os.environ["QT_QPA_PLATFORM"] = "offscreen"

    import labscript_profile
    labscript_profile.LABSCRIPT_SUITE_PROFILE = target / "isolated_profile"
    config_file = labscript_profile.default_labconfig_path()
    config_file.parent.mkdir(parents=True)
    config_file.write_text("[paths]\nshared_drive = " + target.as_posix() + "\n",
                           encoding="utf-8")

    import labscript
    import labscript_devices
    from labscript_devices.PrawnBlaster.labscript_devices import PrawnBlaster
    from labscript_devices.NI_DAQmx.models.NI_PXIe_6363 import NI_PXIe_6363
    import h5py

    if (labscript.__version__, labscript_devices.__version__) != ("3.4.2", "3.3.0"):
        raise SystemExit("need labscript 3.4.2 and labscript-devices 3.3.0")

    request = target / "request.py"
    # Independent public comparison input, expressed in canonical 10 ns ticks.
    rise = 101 if args.request_one_tick_late else 100
    request.write_bytes(("gate.go_low(0*tick)\nspare.go_low(0*tick)\n"
                         f"gate.go_high({rise}*tick)\ngate.go_low(200*tick)\n").encode("ascii"))
    h5_path = target / "trusted-shot.h5"
    labscript.labscript_init(str(h5_path), str(request), new=True)
    prawn = PrawnBlaster("prawn", com_port="UNUSED", use_wait_monitor=False)
    ni = NI_PXIe_6363("ni", parent_device=prawn.clocklines[0], MAX_name="OfflineFixture",
                     clock_terminal="/OfflineFixture/PFI0")
    gate = labscript.DigitalOut("gate", ni, "port0/line1")
    spare = labscript.DigitalOut("spare", ni, "port0/line2")
    labscript.start()
    gate.go_low(0.0)
    spare.go_low(0.0)
    gate.go_high(0.000001)
    gate.go_low(0.000002)
    labscript.stop(0.000003)
    labscript.labscript_cleanup()

    # Explicit fixture provenance for the independently pinned toolchain.
    with h5py.File(h5_path, "r+") as h5:
        h5.attrs["labscript_version"] = labscript.__version__
        h5.attrs["labscript_devices_version"] = labscript_devices.__version__
        h5.attrs["run number"] = 0
        h5.require_group("globals")
        print("Prawn rows", h5["devices/prawn/PULSE_PROGRAM_0"][:].tolist())
        print("NI DO words", h5["devices/ni/DO"][:].tolist())
    print(h5_path)


if __name__ == "__main__":
    main()
