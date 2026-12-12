"""Geometric arm control event listing."""
lead = 27 * tick
arm_switch.go_high(lead)
arm_switch.go_low(lead + 30 * tick)
