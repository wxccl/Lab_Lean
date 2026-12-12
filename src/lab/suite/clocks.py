"""Read one audited, no-WAIT PrawnBlaster program on a common integer grid.

The clock layout follows labscript-devices v3.3.0 (9d7ce7a) with the same
columns accepted in newer uint32 storage. Explicit configuration supplies
trigger origin, cycle conversion, instruction capacity and firmware minimum.
No device libraries are imported and this decoder does not program hardware.
"""
from __future__ import annotations

import re

import numpy as np


MAX_RISING_EDGES = 250_000
MAX_UINT32 = (1 << 32) - 1


def _parameter(config, name, lower, upper):
    value = config.get(name)
    if type(value) is not int or not lower <= value <= upper:
        raise ValueError(f"PrawnBlaster needs {name} in [{lower}, {upper}]")
    return value


def decode_clock(table, config: dict) -> dict[str, list[int]]:
    """Expand rising ticks without treating WAIT or stop as a clock edge."""
    clock = config.get("id")
    dataset = config.get("dataset")
    if not isinstance(clock, str) or not clock:
        raise ValueError("PrawnBlaster clock ID is missing")
    if not isinstance(dataset, str) or not re.fullmatch(
        r"/devices/[^/]+/PULSE_PROGRAM_[0-3]", dataset
    ):
        raise ValueError("PrawnBlaster PULSE_PROGRAM_i dataset path is invalid")
    multiplier = _parameter(config, "half_cycle_ticks", 1, 10**12)
    start = _parameter(config, "start_tick", 0, 10**18)
    minimum = _parameter(config, "minimum_half_period", 5, MAX_UINT32)
    capacity = _parameter(config, "max_instructions", 1, 60_000)

    if (
        not isinstance(table, np.ndarray)
        or table.ndim != 1
        or table.dtype.names != ("half_period", "reps")
        or not 1 <= len(table) <= capacity
    ):
        raise ValueError(f"{dataset}: invalid rank, instruction fields or capacity")
    columns = [table.dtype.fields[name][0] for name in table.dtype.names]
    if columns[0] != columns[1] or (columns[0].kind, columns[0].itemsize) not in {
        ("i", 4), ("i", 8), ("u", 4)
    }:
        raise ValueError(f"{dataset}: instruction fields must use platform int or uint32")

    tick = start
    rising = []
    for index, row in enumerate(table):
        half_period, reps = int(row["half_period"]), int(row["reps"])
        location = f"{dataset}[{index}]"
        if half_period == reps == 0:
            if index != len(table) - 1:
                raise ValueError(f"{location}: stop before the end of the pulse program")
            break
        if reps == 0 and 0 < half_period <= MAX_UINT32:
            raise ValueError(f"{location}: WAIT requires trigger/resume timing evidence")
        if not (minimum <= half_period <= MAX_UINT32 and 1 <= reps <= MAX_UINT32):
            raise ValueError(f"{location}: half-period or repeat count outside supported range")
        if len(rising) + reps > MAX_RISING_EDGES:
            raise ValueError(f"{location}: rising-edge expansion exceeds {MAX_RISING_EDGES}")
        step = 2 * half_period * multiplier
        end = tick + reps * step
        if end > 10**18:
            raise ValueError(f"{location}: clock span exceeds the integer grid")
        rising.extend(range(tick, end, step))
        tick = end
    else:
        # Compiler omits explicit stop at capacity; audited firmware reserves a zero slot.
        if len(table) != capacity:
            raise ValueError(f"{dataset}: terminal stop is missing")
    if not rising:
        raise ValueError(f"{dataset}: no rising edge")
    return {clock: rising}
