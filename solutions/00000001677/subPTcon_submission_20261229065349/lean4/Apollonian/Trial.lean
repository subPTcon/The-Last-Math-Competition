import Apollonian.Normalized

/-! Center the indicator of a vertex set by its degree-weighted mean.
This gives an exact expression involving the volumes of the two sides.
-/

noncomputable section
namespace TLMC.P00000001677
open Matrix Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def mark (S : Finset V) (i : V) : ℝ := if i ∈ S then 1 else 0

theorem mass_mark (S : Finset V) : mass G (mark S) = vol G S := by
  simp [mass, mark, vol, mul_ite, ← sum_filter]

theorem square_mark (S : Finset V) : square G (mark S) = vol G S := by
  simp [square, mark, vol, mul_ite, ← sum_filter, ite_pow]

theorem energy_mark (S : Finset V) :
    energy G (mark S) = (vol G S : ℝ) - (inc G S S : ℝ) := by
  rw [energy_eq, square_mark]
  congr 1
  have count (i : V) :
      (G.adjMatrix ℝ *ᵥ mark S) i = ((G.neighborFinset i ∩ S).card : ℝ) := by
    rw [adjMatrix_mulVec_apply]
    have e : G.neighborFinset i ∩ S = (G.neighborFinset i).filter (· ∈ S) := by
      ext; simp
    simp [mark, e, sum_boole]
  simp only [dotProduct, count, inc, arcs, Nat.cast_sum]
  simp [mark, ite_mul, ← sum_filter]

omit [DecidableEq V] in
theorem mass_shift (x : V → ℝ) (r : ℝ) :
    mass G (fun i => x i - r) = mass G x - (vol G univ : ℝ) * r := by
  simp [mass, mul_sub, sum_sub_distrib, vol, sum_mul]

omit [DecidableEq V] in
theorem square_shift (x : V → ℝ) (r : ℝ) :
    square G (fun i => x i - r) =
      square G x - 2 * r * mass G x + (vol G univ : ℝ) * r^2 := by
  simp only [square, mass, vol, Nat.cast_sum, mul_sum, sum_mul,
    ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem cut_bound (hc : G.Connected) (hd : ∀ i, 0 < G.degree i)
    (S : Finset V) (small : vol G S < vol G univ) (big : 0 < vol G S) :
    IsLeast (positiveSpectrum (normalized G)) (gap G) ∧
    gap G ≤ ((vol G S : ℝ) - (inc G S S : ℝ)) * (vol G univ : ℝ) /
      ((vol G S : ℝ) * ((vol G univ : ℝ) - (vol G S : ℝ))) := by
  let s := (vol G S : ℝ)
  let w := (vol G univ : ℝ)
  have hs : 0 < s := by unfold s; exact_mod_cast big
  have hsw : s < w := by unfold s w; exact_mod_cast small
  have hw := hs.trans hsw
  let x := fun i => mark S i - s / w
  have center : mass G x = 0 := by
    rw [mass_shift, mass_mark]
    change s - w * (s/w) = 0
    field_simp
  have sqx : square G x = s * (w-s) / w := by
    rw [square_shift, square_mark, mass_mark]
    change s - 2 * (s / w) * s + w * (s/w)^2 = _
    field_simp
    ring
  have hx : 0 < square G x := by
    rw [sqx]
    exact div_pos (mul_pos hs (sub_pos.mpr hsw)) hw
  have h := gap_bound hc hd x center hx
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [sqx, shift, energy_mark, div_div_eq_mul_div]

end TLMC.P00000001677
