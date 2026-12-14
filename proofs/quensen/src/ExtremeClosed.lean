import ExtremeRegisters
import Blocks

noncomputable section

namespace Quensen.Extreme

open Register

-- ZH 对 N>1 和真实单体可生成态，式（22）与式（23）各自的合法根号输入给出其印刷式的自旋半数下界。
theorem ensemble_k1 {N : Nat} (e : Ensemble N 1) (hN : 1 < N) :
    (0 ≤ u22 N 1 (out e).s → u22 N 1 (out e).s ≤ 1 ∧
      (spinLength N : ℝ)*(u22 N 1 (out e).s/2) ≤ (out e).v) ∧
    (0 ≤ u23 N 1 (out e).s → u23 N 1 (out e).s ≤ 1 ∧
      (spinLength N : ℝ)*(u23 N 1 (out e).s/2) ≤ (out e).v) := by
  exact qubit_mixed hN (toExtreme physicalQubit_chunk e)
#print axioms ensemble_k1

-- ZH 对 N>2 和真实二体可生成态，在各自根号输入非负时，两条印刷不等式均由自旋一凸下界严格推出。
theorem ensemble_k2 {N : Nat} (e : Ensemble N 2) (hN : 2 < N) :
    (0 ≤ u22 N 2 (out e).s → u22 N 2 (out e).s ≤ 1 ∧
      (spinLength N : ℝ)*spinOneG realRoots (u22 N 2 (out e).s) ≤ (out e).v) ∧
    (0 ≤ u23 N 2 (out e).s → u23 N 2 (out e).s ≤ 1 ∧
      (spinLength N : ℝ)*spinOneG realRoots (u23 N 2 (out e).s) ≤ (out e).v) := by
  let L : Block ℝ → Prop := fun b => b.j*spinOneG realRoots b.t ≤ b.v
  have hlocal : ∀ b : Chunk, b.n ≤ 2 → L b.m := physicalSpinTwo_chunk
  obtain ⟨mono, conv⟩ := spinOne_shape realRoots
  exact mixed_bound (by decide) hN conv mono (fun _ _ h => h) (toExtreme hlocal e)
#print axioms ensemble_k2

end Quensen.Extreme
