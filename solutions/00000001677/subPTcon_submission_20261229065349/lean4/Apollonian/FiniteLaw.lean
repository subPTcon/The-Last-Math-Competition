import Apollonian.History
import Apollonian.Uniform

/-! Joint finite-horizon probabilities. The event can inspect the
potentials at every step and the final normalized-Laplacian gap. -/

noncomputable section
namespace TLMC.P00000001677.Uniform
open scoped Classical

def probability (n : ℕ) (A : Event) : ℝ := run (seed n) A (labels n) (seed n).initial

theorem trivial_event (n : ℕ) : probability n (fun _ _ => True) = 1 :=
  (schedule n).run_one

theorem final_gap (n : ℕ) : probability n (exceptional n) = 0 := by
  simpa [probability, labels] using (schedule n).exception_zero

theorem same_tail (n : ℕ) (c ε : ℝ) :
    probability n (fun _ y => ε ≤ |y-c|) = outside c ε n := by
  rw [probability, marginal (B := fun y => ε ≤ |y-c|)]
  rfl

/-- The right side is independent of the final horizon. -/
theorem maximal {ε : ℝ} (he : 0 < ε) {k n : ℕ} (hk : k ≤ n) :
    probability n (hit k ε) ≤ 6 * (1/ε) * decay k := by
  have bound := (schedule n).hit_bound he k (by simpa [labels] using hk)
  rw [decay_initial, mul_one, Nat.zero_add, potential_initial] at bound
  exact bound.trans_eq (by ring)

end TLMC.P00000001677.Uniform
