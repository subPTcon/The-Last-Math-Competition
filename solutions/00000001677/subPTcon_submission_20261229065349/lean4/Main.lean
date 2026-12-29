import Apollonian.Distribution
import Apollonian.Sharp
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-! The Last Math Competition, 00000001677.
The normalized-Laplacian spectral gap of the uniform random
Apollonian network cannot converge to any c greater than one half. -/

noncomputable section
namespace TLMC.P00000001677

/-- Link the matrices directly to Mathlib's combinatorial Laplacian. -/
theorem normalized_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    normalized G = inverseRoot G * G.lapMatrix ℝ * inverseRoot G := rfl

/-- No auxiliary graph or probability hypotheses. The law at every
order is the explicit finite average over uniform face choices. -/
theorem main : ¬ ∃ c : ℝ, 1/2 < c ∧ Uniform.Concentrates c := by
  rintro ⟨c, hc, limit⟩
  exact Uniform.no_positive_limit (by linarith : 0 < c) limit

end TLMC.P00000001677

#print axioms TLMC.P00000001677.main
#print axioms TLMC.P00000001677.Network.gap_spec
#print axioms TLMC.P00000001677.Network.finite_bound
#print axioms TLMC.P00000001677.pathwise
#print axioms TLMC.P00000001677.no_convergence_in_probability
#print axioms TLMC.P00000001677.Uniform.mean_zero
#print axioms TLMC.P00000001677.Uniform.concentrates_zero
#print axioms TLMC.P00000001677.Uniform.Realizes.in_probability
#print axioms TLMC.P00000001677.Uniform.Realizes.almost_sure
#print axioms TLMC.P00000001677.Fan.sharp
