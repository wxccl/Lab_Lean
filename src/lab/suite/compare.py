"""Compare independent request and compiled effective traces."""
from collections import defaultdict
from fractions import Fraction


def _value(event):
    value = event["value"]
    if event["kind"] == "digital":
        if type(value) is not bool:
            raise ValueError("数字事件值应为真或假")
        return value
    return Fraction(value)


def _streams(events):
    grouped = defaultdict(list)
    for event in events:
        grouped[(event["channel"],event["kind"])].append(event)
    for key, rows in grouped.items():
        by_tick = {}
        for event in sorted(rows, key=lambda row:row["tick"]):
            tick = event["tick"]
            if tick in by_tick and _value(event) != _value(by_tick[tick]):
                raise ValueError(f"{key[0]} 在同一 tick 有互斥赋值")
            by_tick.setdefault(tick, event)
        effective = []
        for event in by_tick.values():
            if not effective or _value(event) != _value(effective[-1]):
                effective.append(event)
        grouped[key] = effective
    return grouped


def first_mismatch(requested, compiled):
    """Compare only channels with an independently known initial request."""
    expected, actual = _streams(requested), _streams(compiled)
    mismatches = []
    for key, rows in expected.items():
        decoded = actual.get(key, [])
        for index in range(max(len(rows),len(decoded))):
            request = rows[index] if index < len(rows) else None
            payload = decoded[index] if index < len(decoded) else None
            if request and payload:
                if (request["tick"],_value(request)) == (payload["tick"],_value(payload)):
                    continue
                reason = "VALUE" if request["tick"] == payload["tick"] else "TIMING"
            else:
                reason = "MISSING" if request else "EXTRA"
            tick = min(e["tick"] for e in (request,payload) if e)
            mismatches.append((tick,key,reason,request,payload))
            break
    if not mismatches:
        return None
    tick, key, reason, request, payload = min(mismatches, key=lambda row:(row[0],row[1]))
    return {"reason":reason, "first_tick":tick, "channel":key[0],
            "requested":request, "compiled":payload}
