import Apollonian.Estimate

/-! A matching lower bound for a graph with two universal vertices
and all remaining degrees at most four. -/

noncomputable section
namespace TLMC.P00000001677
open Finset Matrix SimpleGraph
variable {V : Type} [DecidableEq V] [Fintype V]

private theorem split_sum {a b : V} (ne : a ≠ b) (f : V → ℝ) :
    ∑ v, f v = f a + f b + ∑ v ∈ (univ.erase a).erase b, f v := by
  rw [add_assoc, add_sum_erase _ _ (mem_erase.mpr ⟨ne.symm, mem_univ b⟩),
    add_sum_erase _ _ (mem_univ a)]

section
variable (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ)

private def term (u v : V) : ℝ := if G.Adj u v then (x u - x v)^2 else 0

omit [DecidableEq V] [Fintype V] in
private theorem term_pos (u v : V) : 0 ≤ term G x u v := by
  unfold term
  split <;> positivity

omit [DecidableEq V] [Fintype V] in
private theorem term_symm (u v : V) : term G x u v = term G x v u := by
  by_cases adj : G.Adj u v
  · simp only [term, if_pos adj, if_pos adj.symm, sub_sq_comm (x u) (x v)]
  · have no : ¬ G.Adj v u := fun e => adj e.symm
    simp [term, adj, no]

omit [DecidableEq V] [Fintype V] in
private theorem hub_row {a : V} (ha : ∀ v, v ≠ a → G.Adj a v) (v : V) :
    term G x a v = (x a - x v)^2 := by
  by_cases hv : v = a
  · subst v; simp [term]
  · simp [term, ha v hv]

omit [DecidableEq V] [Fintype V] in
private theorem two_rows {a b : V} (ha : ∀ v, v ≠ a → G.Adj a v)
    (hb : ∀ v, v ≠ b → G.Adj b v) (opp : x a + x b = 0) (v : V) :
    term G x a v + term G x b v = 2*(x v)^2 + ((x a)^2+(x b)^2) := by
  rw [hub_row G x ha, hub_row G x hb]
  linarith only [congrArg (fun z => z * x v) opp]

private theorem centered {a b : V} (ne : a ≠ b) (ha : ∀ v, v ≠ a → G.Adj a v)
    (hb : ∀ v, v ≠ b → G.Adj b v) (low : ∀ v, v ≠ a → v ≠ b → G.degree v ≤ 4)
    (opp : x a + x b = 0) : square G x ≤ 2 * energy G x := by
  let R := (univ.erase a).erase b
  let H := (x a)^2 + (x b)^2
  let row (v : V) := ∑ w, term G x v w
  have rows : row a + row b = 2 * (∑ v, (x v)^2) + (Fintype.card V : ℝ)*H := by
    unfold row
    rw [← sum_add_distrib]
    simp_rw [two_rows G x ha hb opp]
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  have per (v : V) : 2*(x v)^2 ≤ row v := by
    unfold row
    rw [split_sum ne, term_symm G x v a, term_symm G x v b, two_rows G x ha hb opp]
    exact le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (sum_nonneg fun w _ => term_pos G x v w))
  have rim : (∑ v ∈ R, (G.degree v : ℝ) * (x v)^2) ≤
      2 * (∑ v ∈ R, (x v)^2) + ∑ v ∈ R, row v := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro v hv
    obtain ⟨vb, va, _⟩ := (show v ≠ b ∧ v ≠ a ∧ v ∈ (univ : Finset V) by
      simpa only [R, mem_erase] using hv)
    have dv : (G.degree v : ℝ) ≤ 4 := by exact_mod_cast low v va vb
    linarith only [mul_le_mul_of_nonneg_right dv (sq_nonneg (x v)), per v]
  have cap (v : V) : (G.degree v : ℝ) * (x v)^2 ≤ (Fintype.card V : ℝ) * (x v)^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast (show G.degree v ≤ Fintype.card V by
      simpa using card_le_univ (G.neighborFinset v))
  have sub : ∑ v ∈ R, (x v)^2 ≤ ∑ v, (x v)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  rw [← energy_double, square, split_sum ne]
  change _ ≤ ∑ v, row v
  rw [split_sum ne, rows]
  unfold H
  change _ + (∑ v ∈ R, (G.degree v : ℝ) * (x v)^2) ≤ _ + ∑ v ∈ R, row v
  linarith only [cap a, cap b, rim, sub]

end

theorem Network.hub_bound (N : Network V) {a b : V} (ne : a ≠ b)
    (ha : ∀ v, v ≠ a → N.graph.Adj a v) (hb : ∀ v, v ≠ b → N.graph.Adj b v)
    (low : ∀ v, v ≠ a → v ≠ b → N.graph.degree v ≤ 4) : 1/2 ≤ gap N.graph := by
  obtain ⟨p, y, hy, eq⟩ := N.gap_spec.1.1
  let x := inverseRoot N.graph *ᵥ y
  have scale_x : scale N.graph x = y := rescale N.degree_pos y
  have zero : mass N.graph x = 0 := by
    rw [← scaled_mass, scale_x]
    exact eigen_orth (norm_symm _) (norm_null N.degree_pos) p.ne' eq
  let r := (x a + x b)/2
  have opp : (x a - r) + (x b - r) = 0 := by unfold r; ring
  have h := centered N.graph (fun i => x i - r) ne ha hb low opp
  rw [square_shift, zero, mul_zero, sub_zero] at h
  have sq : 0 ≤ (vol N.graph univ : ℝ)*r^2 := by positivity
  rw [shift, ← scaled_square, ← scaled_energy N.degree_pos, scale_x, eq,
    dotProduct_smul, smul_eq_mul] at h
  apply le_of_mul_le_mul_right _ (self_pos hy)
  linarith

end TLMC.P00000001677
