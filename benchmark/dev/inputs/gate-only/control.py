"""Bench timing request for the synthetic beacon."""
origin = 13 * tick
length = 34 * tick
beacon.go_high(origin)
beacon.go_low(origin + length)
