import Apollonian.Trial

/-! A uniform bound in terms of the order only. No independence,
distribution on histories or balance of the three branches is assumed. -/

noncomputable section
namespace TLMC.P00000001677
open Finset SimpleGraph

/-- s is the volume of the selected block, i its internal incidence
count and w the total volume. The cut has size s - i. -/
theorem ratio_estimate {r s i w : ℝ} (hr : 0 < r)
    (size : 3*(r+1) ≤ s) (small : (r+1)*s ≤ w) (cut : s ≤ 2*i + 3) :
    (s-i)*w / (s*(w-s)) ≤ 1/2 + 1/r := by
  have hs : 0 < s := by linarith
  have hsw : s < w := by nlinarith [mul_pos hr hs]
  have hw := hs.trans hsw
  have first : 2*(r+1)*(s-i) ≤ (r+2)*s := by
    linarith only [size, mul_le_mul_of_nonneg_left cut (show 0 ≤ r+1 by linarith)]
  have second : r*w ≤ (r+1)*(w-s) := by linarith only [small]
  rw [show 1/2 + 1/r = (r+2)/(2*r) by field_simp]
  apply (div_le_div_iff₀ (mul_pos hs (sub_pos.mpr hsw)) (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < r+1 by linarith)
  calc
    _ = (2*(r+1)*(s-i)) * (r*w) := by ring
    _ ≤ ((r+2)*s) * (r*w) := mul_le_mul_of_nonneg_right first (by positivity)
    _ ≤ ((r+2)*s) * ((r+1)*(w-s)) := mul_le_mul_of_nonneg_left second (by positivity)
    _ = _ := by ring

namespace Network
variable {V : Type} [Fintype V] [DecidableEq V] (N : Network V)

/-- For every network, including small ones, the infimum in the
definition of gap is attained by a positive eigenvalue. -/
theorem gap_spec : IsLeast (positiveSpectrum (normalized N.graph)) (gap N.graph) ∧
    gap N.graph ≤ 2 := by
  let x := N.f.a
  have p : 0 < vol N.graph {x} := by simpa [vol] using N.degree_pos x
  have q : 2 * vol N.graph {x} ≤ vol N.graph univ := by
    have small : vol N.graph {x} ≤ Fintype.card V := by
      simpa [vol] using card_le_univ (N.graph.neighborFinset x)
    have n := N.order
    have e := N.total
    omega
  obtain ⟨spec, bound⟩ := cut_bound N.graph N.connected N.degree_pos {x} (by omega) p
  refine ⟨spec, bound.trans ?_⟩
  have s : 0 < (vol N.graph {x} : ℝ) := by exact_mod_cast p
  have t : 2 * (vol N.graph {x} : ℝ) ≤ (vol N.graph univ : ℝ) := by exact_mod_cast q
  apply (div_le_iff₀ (mul_pos s (by linarith))).mpr
  nlinarith [mul_le_mul_of_nonneg_left t s.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (inc N.graph {x} {x}))
      (Nat.cast_nonneg (α := ℝ) (vol N.graph univ))]

theorem gap_pos : 0 < gap N.graph := N.gap_spec.1.1.1

/-- The finite, pathwise bound. -/
theorem finite_bound (r : ℕ) (hr : 1 ≤ r)
    (hn : 3 * (r+1)^2 + 2 ≤ Fintype.card V) :
    gap N.graph ≤ 1/2 + 1/(r : ℝ) := by
  have hn' : 2*(r+1) + 3 ≤ Fintype.card V := by nlinarith
  obtain ⟨S, block⟩ := N.block (k := r+1) (by omega) hn'
  obtain ⟨lo, hi, cut⟩ := N.block_counts block
  have size : 3*(r+1) ≤ vol N.graph S := by omega
  have small : (r+1)*vol N.graph S ≤ vol N.graph univ := by
    nlinarith only [hn, N.total, Nat.mul_le_mul_left (r+1) hi]
  have lt : vol N.graph S < vol N.graph univ := by nlinarith
  have p : 0 < vol N.graph S := by omega
  have bound := (cut_bound N.graph N.connected N.degree_pos S lt p).2
  exact bound.trans (ratio_estimate (by exact_mod_cast (show 0 < r by omega))
    (by exact_mod_cast size) (by exact_mod_cast small) (by exact_mod_cast cut))

end Network
end TLMC.P00000001677
