"""Independent numerical checks on the frozen finite-pump GPS model."""
import math

import pytest

from lab.science.gps import PAIR_ORDER, UnsupportedGPS, simulate_gps


def pulses(angles, phases=(0, 0, 0, 0)):
    return [{"id":name,"modes":[a,b],"angle_turns":theta,"phase_turns":phase}
            for (name,a,b),theta,phase in zip(PAIR_ORDER,angles,phases)]


def initial(total=2, action=0):
    return {"total_atoms":total,"manifold":"F1","exchange_action_rad":action,
            "coupling_phase_turns":"1/11"}


def marginal(output):
    return {(row["H"], row["S"]): row["p"] for row in output["joint"]}


@pytest.mark.parametrize("route", ["matrix","occupation"])
def test_two_atoms_exact_ladder_and_pump_at_mw3(route):
    output = simulate_gps(initial(action=1),pulses(("1/2",0,0,"1/2")),route=route)
    joint = marginal(output)
    assert joint[0,0] == pytest.approx(math.cos(1)**2)
    assert joint[1,1] == pytest.approx(math.sin(1)**2)
    assert output["pump_before_mw3"] == pytest.approx(2*math.cos(1)**2)
    assert output["steps"][2]["mean"]["A"] == pytest.approx(math.sin(1)**2)


@pytest.mark.parametrize("route", ["matrix","occupation"])
def test_displacement_and_finite_spin_counter_are_signal(route):
    output = simulate_gps(initial(),pulses(("1/2",0,"1/4","1/2")),route=route)
    joint = marginal(output)
    assert [joint[0,k] for k in range(3)] == pytest.approx([.25,.5,.25])
    assert sum(row["p"] for row in output["joint"] if row["H"]!=0) == pytest.approx(0)


@pytest.mark.parametrize("route", ["matrix","occupation"])
def test_readout_preserves_weight_of_discarded_f2_sectors(route):
    output = simulate_gps(initial(),pulses((0,0,"1/4",0)),
                          {"angle_turns":"1/2","phase_turns":"1/5"},route=route)
    joint = marginal(output)
    assert [joint[0,k] for k in range(3)] == pytest.approx([.25,.5,.25])
    inferred = {row["A"]:row["p"] for row in output["cleared_f2_population"]}
    assert inferred == pytest.approx({0:.25,1:.5,2:.25})


def test_generic_pulses_and_fock_state_two_independent_routes():
    p = pulses(("1/2","1/6","1/7","1/2"),("1/13","1/4","2/7","-1/8"))
    readout = {"angle_turns":"1/9","phase_turns":"1/17"}
    matrix = simulate_gps(initial(7,"2/3"),p,readout)
    occupation = simulate_gps(initial(7,"2/3"),p,readout,route="occupation")
    assert marginal(occupation) == pytest.approx(marginal(matrix),abs=2e-11)
    assert all(step["norm"]==pytest.approx(1) for step in matrix["steps"])


@pytest.mark.parametrize("route", ["matrix","occupation"])
def test_conditional_interference_distinguishes_phase_sign(route):
    readout = {"angle_turns":"1/4","phase_turns":0}
    first = pulses(("1/2",0,"1/4","1/2"),(0,0,"1/4",0))
    second = pulses(("1/2",0,"1/4","1/2"),(0,0,"-1/4",0))
    destructive = marginal(simulate_gps(initial(action=1),first,readout,route=route))
    constructive = marginal(simulate_gps(initial(action=1),second,readout,route=route))
    # In the H=1 sector the final S amplitude is proportional to
    # -exp(-i phi_MW3) / 2 - i / 2. For phi=+pi/2 this cancels.
    assert destructive[1,1] == pytest.approx(0,abs=1e-12)
    assert constructive[1,1] == pytest.approx(math.sin(1)**2)


def test_wrong_manifold_order_overlap_and_nonzero_leakage_need_model():
    valid = pulses(("1/2","1/6","1/7","1/2"))
    with pytest.raises(UnsupportedGPS,match="F=1"):
        simulate_gps(dict(initial(),manifold="F2"),valid)
    with pytest.raises(UnsupportedGPS,match="顺序"):
        simulate_gps(initial(),[valid[1],valid[0],*valid[2:]])
    with pytest.raises(UnsupportedGPS,match="同时"):
        simulate_gps(initial(),[dict(valid[0],start_tick=0,end_tick=5),
                               dict(valid[1],start_tick=4,end_tick=6),*valid[2:]])
    with pytest.raises(UnsupportedGPS,match="串扰"):
        simulate_gps(initial(),[dict(valid[0],leakage="1/100"),*valid[1:]])
