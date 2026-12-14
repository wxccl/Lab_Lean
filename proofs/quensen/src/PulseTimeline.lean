import Std

namespace PulseTimeline
open Std Lean.Grind
set_option maxRecDepth 4096

inductive Gate where
  | firstSwap | mixing | lastSwap
  deriving DecidableEq, Repr

inductive Mode where
  | minus | plus | auxiliary
  deriving DecidableEq, Repr

def transition : Gate → Mode × Mode
  | .firstSwap | .lastSwap => (.minus, .auxiliary)
  | .mixing => (.plus, .auxiliary)

structure Target where
  gate : Gate
  effectiveUs : Rat
  offsetHz : Int
  deriving DecidableEq, Repr

def firstSwap : Target := ⟨.firstSwap, 1538/10, -670520⟩
def mixing (width : Rat) : Target := ⟨.mixing, width, 670390⟩
def lastSwap : Target := ⟨.lastSwap, 1538/10, -670520⟩

/-- Paper target list in chronological order. Width is effective time in microseconds. -/
def target : Fin 7 → List Target
  | 0 => []
  | 1 => [firstSwap, lastSwap]
  | 2 => [firstSwap, mixing (766/100), lastSwap]
  | 3 => [firstSwap, mixing (108/10), lastSwap]
  | 4 => [firstSwap, mixing (154/10), lastSwap]
  | 5 => [firstSwap, mixing (188/10), lastSwap]
  | 6 => [firstSwap, mixing 85, lastSwap]

-- ZH 对任意两组论文场景，只有两组门目标的有序列表完全相等时，两者才是同一场景。
theorem distinctTargets (i j : Fin 7) (h : target i = target j) : i = j := by
  have checked : ∀ a b : Fin 7, target a = target b → a = b := by decide +kernel
  exact checked i j h

def angleOverPi (rabiHz widthUs : Rat) : Rat := 2*rabiHz*widthUs/1000000
def nominalAngleOverPi (widthUs : Rat) : Rat := angleOverPi 2940 widthUs

-- ZH 对五个方法页中门有效宽度，按名义拉比频率 2940 Hz 换算的转角除以 π 如所列有理数。
theorem nominalAngles :
    ([766/100, 108/10, 154/10, 188/10, 85] : List Rat).map nominalAngleOverPi =
    [112602/2500000, 3969/62500, 11319/125000, 6909/62500, 2499/5000] := by
  decide +kernel

-- ZH 第七组的三门名义有效宽度之和为 392.6 微秒。
theorem balancedWidth : ((target 6).map Target.effectiveUs).sum = 3926/10 := by
  decide +kernel

-- ZH 85 微秒下，2.94 kHz 名义频率所得角度比 π/2 少 π/5000；用 2.90 kHz 替换会给出另一数值。
theorem nominalDeficit :
    (1:Rat)/2 - nominalAngleOverPi 85 = 1/5000 ∧
    angleOverPi 2900 85 = 493/1000 := by
  decide +kernel

def accumulatedTurns (initial : Rat) (slicesHzSec : List (Rat × Rat)) : Rat :=
  initial + (slicesHzSec.map (fun seg => seg.1 * seg.2)).sum

def samePhase (a b : Rat) : Prop := ∃ k : Int, a = b + (k : Rat)

-- ZH 若开始时的两相位相差整数圈，则累计任意同一列频率与持续时间之后仍相差整数圈。
theorem phaseAccumulation (a b : Rat) (xs : List (Rat × Rat)) (h : samePhase a b) :
    samePhase (accumulatedTurns a xs) (accumulatedTurns b xs) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  unfold accumulatedTurns
  rw [hk]
  grind

-- ZH 若释放后 0.5 毫秒开梯度、梯度持续 6 毫秒、再等 3.5 毫秒探测，则探测在释放后 10 毫秒开始；净化开始相对探测提前 2.5 毫秒，按该起点解释为 7.5 毫秒。
theorem releaseMarkers : (5:Rat)/10 + 6 = 65/10 ∧
    (65:Rat)/10 + 35/10 = 10 ∧ (10:Rat) - 25/10 = 75/10 := by
  decide +kernel

structure Event where
  gate : Gate
  startTick : Int
  stopTick : Int
  deriving DecidableEq, Repr

def valid : List Event → Bool
  | [] => true
  | [e] => decide (e.startTick < e.stopTick)
  | e :: next :: rest =>
      decide (e.startTick < e.stopTick ∧ e.stopTick ≤ next.startTick) &&
      valid (next :: rest)

/-- Checks ordered gate identities, multiplicity, positivity and non-overlap only. -/
def matchesGateOrder (id : Fin 7) (events : List Event) : Bool :=
  decide (events.map Event.gate = (target id).map Target.gate) && valid events

-- ZH 在任意已给定的事件列表中，若第七组门序检查通过，则事件标签恰为首门、中门、末门且各出现一次。
theorem emitsExactlyThree (events : List Event) (h : matchesGateOrder 6 events = true) :
    events.map Event.gate = [.firstSwap, .mixing, .lastSwap] := by
  simp [matchesGateOrder, target, firstSwap, mixing, lastSwap] at h
  exact h.1

-- ZH 对任意相邻两门，一旦第一门结束晚于第二门开始，合法性检查失败。
theorem rejectsOverlap (e next : Event) (tail : List Event) (overlap : next.startTick < e.stopTick) :
    valid (e :: next :: tail) = false := by
  have notLe : ¬ e.stopTick ≤ next.startTick := by omega
  simp [valid, notLe]

-- ZH 若真实与量化的开始及结束分别最多相差半个周期，宽度差的绝对值至多一个周期。
theorem endpointQuantization (start stop roundedStart roundedStop tick : Rat)
    (h₁ : -tick/2 ≤ roundedStart - start) (h₂ : roundedStart - start ≤ tick/2)
    (h₃ : -tick/2 ≤ roundedStop - stop) (h₄ : roundedStop - stop ≤ tick/2) :
    -tick ≤ (roundedStop - roundedStart) - (stop - start) ∧
      (roundedStop - roundedStart) - (stop - start) ≤ tick := by
  grind

#print axioms distinctTargets
#print axioms nominalAngles
#print axioms balancedWidth
#print axioms nominalDeficit
#print axioms phaseAccumulation
#print axioms releaseMarkers
#print axioms emitsExactlyThree
#print axioms rejectsOverlap
#print axioms endpointQuantization
end PulseTimeline
