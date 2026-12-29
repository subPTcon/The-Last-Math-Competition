import Apollonian.Estimate

/-! The bound holds uniformly over all histories and all vertex
labels. The index n is only a lower bound on the number of vertices. -/

noncomputable section
namespace TLMC.P00000001677
open Filter Topology

def Possible (n : ℕ) (x : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (N : Network V),
    n ≤ Fintype.card V ∧ x = gap N.graph

theorem possible_gap {V : Type} [Fintype V] [DecidableEq V] (N : Network V)
    {n : ℕ} (order : n ≤ Fintype.card V) : Possible n (gap N.graph) :=
  ⟨V, inferInstance, inferInstance, N, order, rfl⟩

theorem uniform_bound {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, Possible n x → x < 1/2 + ε := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1/ε)
  have pos : 0 < (r : ℝ) := lt_trans (by positivity) hr
  have small : 1/(r : ℝ) < ε := (div_lt_iff₀ pos).mpr (by
    linarith only [(div_lt_iff₀ he).mp hr])
  apply (eventually_ge_atTop (3*(r+1)^2+2)).mono
  rintro n hn _ ⟨V, fin, dec, N, size, rfl⟩
  have rp : 0 < r := by exact_mod_cast pos
  exact lt_of_le_of_lt (N.finite_bound r rp (hn.trans size)) (by linarith)

/-- The entire support eventually stays a fixed distance from c. -/
theorem separation {c : ℝ} (hc : 1/2 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ x, Possible n x → δ ≤ dist x c := by
  let δ := (c-1/2)/2
  have pos : 0 < δ := by unfold δ; linarith
  refine ⟨δ, pos, (uniform_bound pos).mono ?_⟩
  intro n hn x hx
  rw [Real.dist_eq]
  have upper := hn x hx
  unfold δ at *
  linarith only [upper, neg_le_abs (x-c)]

/-- This also applies to trajectories whose orders merely tend to infinity. -/
theorem pathwise {X : ℕ → ℝ} {k : ℕ → ℕ} (grow : Tendsto k atTop atTop)
    (support : ∀ᶠ n in atTop, Possible (k n) (X n)) :
    ¬ ∃ c : ℝ, 1/2 < c ∧ Tendsto X atTop (𝓝 c) := by
  rintro ⟨c, hc, limit⟩
  obtain ⟨δ, pos, far⟩ := separation hc
  obtain ⟨n, hs, hf, hl⟩ := (support.and
    ((grow.eventually far).and (Metric.tendsto_nhds.mp limit δ pos))).exists
  exact not_lt_of_ge (hf (X n) hs) hl

end TLMC.P00000001677
