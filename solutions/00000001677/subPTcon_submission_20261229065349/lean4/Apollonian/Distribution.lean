import Apollonian.Limit
import Apollonian.AlmostSure
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Consequences on arbitrary probability spaces. The negative result
uses support alone. Uniform face selection additionally gives limit zero. -/

noncomputable section
namespace TLMC.P00000001677
open MeasureTheory Filter Topology
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- Even the support may vary arbitrarily with the index. The lower
bound on graph orders may be any function tending to infinity. -/
theorem no_convergence_in_probability [IsProbabilityMeasure μ] {k : ℕ → ℕ}
    (grow : Tendsto k atTop atTop) (support : ∀ n, ∀ᵐ ω ∂μ, Possible (k n) (X n ω)) :
    ¬ ∃ c : ℝ, 1/2 < c ∧ TendstoInMeasure μ X atTop (fun _ => c) := by
  rintro ⟨c, hc, limit⟩
  obtain ⟨δ, pos, far⟩ := separation hc
  have full : ∀ᶠ n in atTop, μ {ω | δ ≤ dist (X n ω) c} = 1 := by
    apply (grow.eventually far).mono
    intro n hn
    rw [← measure_univ (μ := μ)]
    apply measure_congr
    apply (support n).mono
    intro ω hw
    exact propext (iff_true_intro (hn (X n ω) hw))
  have fixed : Tendsto (fun n => μ {ω | δ ≤ dist (X n ω) c}) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (full.mono fun _ h => h.symm)
  exact one_ne_zero (tendsto_nhds_unique fixed (limit δ pos))

theorem no_path_limit_ae {k : ℕ → ℕ} (grow : Tendsto k atTop atTop)
    (support : ∀ n, ∀ᵐ ω ∂μ, Possible (k n) (X n ω)) :
    ∀ᵐ ω ∂μ, ¬ ∃ c : ℝ, 1/2 < c ∧ Tendsto (fun n => X n ω) atTop (𝓝 c) := by
  apply (ae_all_iff.mpr support).mono
  intro ω h
  exact pathwise grow (Eventually.of_forall h)

namespace Uniform

theorem Realizes.in_probability {P : ℕ → Ω → ℝ} (law : Realizes μ P X) :
    TendstoInMeasure μ X atTop (fun _ => 0) := by
  intro ε he
  have limit := ENNReal.tendsto_ofReal (concentrates_zero ε he)
  rw [ENNReal.ofReal_zero] at limit
  apply limit.congr
  intro n
  simpa only [same_tail, Real.dist_eq] using
    (law n (fun _ y => ε ≤ |y-0|)).symm

end Uniform
end TLMC.P00000001677
