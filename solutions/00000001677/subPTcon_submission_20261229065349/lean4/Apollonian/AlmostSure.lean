import Apollonian.FiniteLaw
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Almost-sure convergence for any realization of the ordinary uniform
growth process. Only finite joint laws enter the hypothesis. -/

noncomputable section
namespace TLMC.P00000001677.Uniform
open Filter Topology MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P X : ℕ → Ω → ℝ}

/-- Values through step n, followed by zeros, as in run. -/
def prefixOf (P : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Trace :=
  fun i => if i ≤ n then P i ω else 0

/-- P is the sum of the two recorded ratios and X is the gap. The
distribution on the right is computed by choosing actual faces. This
definition makes no asymptotic assumptions on either quantity. -/
def Realizes (μ : Measure Ω) (P X : ℕ → Ω → ℝ) : Prop :=
  ∀ (n : ℕ) (A : Event), μ {ω | A (prefixOf P n ω) (X n ω)} =
    ENNReal.ofReal (probability n A)

theorem Realizes.sandwich (law : Realizes μ P X) :
    ∀ᵐ ω ∂μ, ∀ n, 0 ≤ X n ω ∧ X n ω ≤ 2 * P n ω := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  simpa [exceptional, prefixOf, final_gap] using
    (law n (exceptional n)).trans (by rw [final_gap, ENNReal.ofReal_zero])

/-- A single estimate controls the entire infinite tail. -/
theorem Realizes.ever (law : Realizes μ P X) {ε : ℝ} (he : 0 < ε) (k : ℕ) :
    μ {ω | ∃ i, k ≤ i ∧ ε ≤ P i ω} ≤ ENNReal.ofReal (6 * (1/ε) * decay k) := by
  let A : ℕ → Set Ω := fun n => {ω | ∃ i, k ≤ i ∧ i ≤ n+k ∧ ε ≤ P i ω}
  have inc : Monotone A := by
    intro n m h ω hw
    obtain ⟨i, lo, hi, e⟩ := hw
    exact ⟨i, lo, by omega, e⟩
  have union : {ω | ∃ i, k ≤ i ∧ ε ≤ P i ω} = ⋃ n, A n := by
    ext ω
    constructor
    · rintro ⟨i, lo, e⟩
      exact Set.mem_iUnion.mpr ⟨i, i, lo, by omega, e⟩
    · intro hw
      obtain ⟨_, i, lo, _, e⟩ := Set.mem_iUnion.mp hw
      exact ⟨i, lo, e⟩
  rw [union, inc.measure_iUnion]
  apply iSup_le
  intro n
  have eq : A n = {ω | hit k ε (prefixOf P (n+k) ω) (X (n+k) ω)} := by
    ext ω
    constructor
    · rintro ⟨i, lo, hi, e⟩
      exact ⟨i, lo, by simpa [prefixOf, hi] using e⟩
    · rintro ⟨i, lo, e⟩
      by_cases hi : i ≤ n+k
      · exact ⟨i, lo, hi, by simpa [prefixOf, hi] using e⟩
      · simp [prefixOf, hi, not_le.mpr he] at e
  rw [eq, law]
  exact ENNReal.ofReal_le_ofReal (maximal he (by omega))

theorem Realizes.eventually_small (law : Realizes μ P X) {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, P i ω < ε := by
  have lim : Tendsto (fun k => ENNReal.ofReal (6 * (1/ε) * decay k)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (decay_zero.const_mul (6 * (1/ε)))
  rw [ae_iff]
  apply le_antisymm _ bot_le
  apply ge_of_tendsto' lim
  intro k
  apply le_trans _ (law.ever he k)
  apply measure_mono
  intro ω bad
  by_contra miss
  apply bad
  exact eventually_atTop.mpr ⟨k, fun i hi => lt_of_not_ge (fun e => miss ⟨i, hi, e⟩)⟩

theorem Realizes.almost_sure (law : Realizes μ P X) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 0) := by
  have small : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ᶠ i in atTop, P i ω < 1 / ((m : ℝ) + 1) :=
    ae_all_iff.mpr (fun _ => law.eventually_small (by positivity))
  apply (law.sandwich.and small).mono
  rintro ω ⟨bounds, tails⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨m, hm⟩ := exists_nat_gt (2/ε)
  have tiny : 2 * (1 / ((m : ℝ)+1)) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ he).mp hm]
  apply (tails m).mono
  intro i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (bounds i).1]
  linarith only [hi, tiny, (bounds i).2]

end TLMC.P00000001677.Uniform
