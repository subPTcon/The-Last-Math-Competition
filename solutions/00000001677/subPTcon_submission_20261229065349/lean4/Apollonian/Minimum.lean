import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
An elementary finite-dimensional variational principle. The spectrum below
is defined by the actual matrix eigenvector equation. A unit minimizer on
the complement of a null vector is shown to be an eigenvector by a
one-variable perturbation, with no choice of eigenvalue ordering.
-/

noncomputable section
namespace TLMC.P00000001677

open Matrix Finset
variable {V : Type} [Fintype V]

def positiveSpectrum (M : Matrix V V ℝ) : Set ℝ :=
  {a | 0 < a ∧ ∃ v : V → ℝ, v ≠ 0 ∧ M *ᵥ v = a • v}

theorem self_pos {v : V → ℝ} (h : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (sum_nonneg (fun i _ => mul_self_nonneg (v i)))
    (Ne.symm (mt dotProduct_self_eq_zero.mp h))

theorem swap_dot {M : Matrix V V ℝ} (h : M.IsSymm) (x y : V → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq]

theorem eigen_orth {M : Matrix V V ℝ} (h : M.IsSymm) {b : V → ℝ} (null : M *ᵥ b = 0)
    {v : V → ℝ} {a : ℝ} (nz : a ≠ 0) (e : M *ᵥ v = a • v) :
    b ⬝ᵥ v = 0 := by
  have d := swap_dot h b v
  rw [null, zero_dotProduct, e, dotProduct_smul, smul_eq_mul] at d
  exact (mul_eq_zero.mp d).resolve_left nz

private def slice (b : V → ℝ) : Set (V → ℝ) := {v | b ⬝ᵥ v = 0 ∧ v ⬝ᵥ v = 1}

private theorem slice_compact (b : V → ℝ) : IsCompact (slice b) := by
  have c₁ : Continuous (fun v : V → ℝ => b ⬝ᵥ v) :=
    continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)
  have c₂ : Continuous (fun v : V → ℝ => v ⬝ᵥ v) :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).mul (continuous_apply i)
  have closed : IsClosed (slice b) :=
    (isClosed_eq c₁ continuous_const).inter (isClosed_eq c₂ continuous_const)
  apply (isCompact_Icc (a := fun _ : V => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset closed
  intro x hx
  have bound (i : V) : -1 ≤ x i ∧ x i ≤ 1 := by
    rw [← abs_le, ← sq_le_one_iff_abs_le_one, sq]
    exact (single_le_sum (f := fun j => x j * x j)
      (fun j _ => mul_self_nonneg _) (mem_univ i)).trans_eq hx.2
  exact ⟨fun i => (bound i).1, fun i => (bound i).2⟩

private theorem unit_scale {b v : V → ℝ} (orth : b ⬝ᵥ v = 0) (pos : 0 < v ⬝ᵥ v) :
    ∃ t : ℝ, 0 < t ∧ t • v ∈ slice b := by
  let r := Real.sqrt (v ⬝ᵥ v)
  have hr := Real.sqrt_pos.mpr pos
  have hr2 : r^2 = v ⬝ᵥ v := Real.sq_sqrt pos.le
  refine ⟨r⁻¹, inv_pos.mpr hr, ?_, ?_⟩
  · rw [dotProduct_smul, orth, smul_zero]
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hr2]
    have nr : r ≠ 0 := hr.ne'
    field_simp
    ring

private theorem minimum {M : Matrix V V ℝ} {b : V → ℝ} (ne : (slice b).Nonempty) :
    ∃ x ∈ slice b, ∀ y : V → ℝ, b ⬝ᵥ y = 0 →
      (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ y) ≤ y ⬝ᵥ (M *ᵥ y) := by
  have cont : Continuous (fun v : V → ℝ => v ⬝ᵥ (M *ᵥ v)) := by
    unfold mulVec dotProduct
    exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul
      (continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j))
  obtain ⟨x, hx, small⟩ := (slice_compact b).exists_isMinOn ne cont.continuousOn
  refine ⟨x, hx, ?_⟩
  intro y hy
  by_cases zero : y = 0
  · simp [zero]
  obtain ⟨t, ht, h⟩ := unit_scale hy (self_pos zero)
  have eq := h.2
  have low : x ⬝ᵥ (M *ᵥ x) ≤ (t • y) ⬝ᵥ (M *ᵥ (t • y)) := small h
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at eq low
  apply le_of_mul_le_mul_left _ (mul_pos ht ht)
  calc
    _ = (x ⬝ᵥ (M *ᵥ x)) * (t * (t * (y ⬝ᵥ y))) := by ring
    _ = _ := by rw [eq, mul_one]
    _ ≤ _ := low
    _ = _ := by ring

/-- The residual is orthogonal to b. Testing the minimum inequality
on residual + t • x kills the quadratic term in t. -/
private theorem minimizer_eigen {M : Matrix V V ℝ} (h : M.IsSymm)
    {b : V → ℝ} (null : M *ᵥ b = 0) {x : V → ℝ} (hx : x ∈ slice b)
    (small : ∀ y : V → ℝ, b ⬝ᵥ y = 0 → (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ y) ≤ y ⬝ᵥ (M *ᵥ y)) :
    M *ᵥ x = (x ⬝ᵥ (M *ᵥ x)) • x := by
  let a := x ⬝ᵥ (M *ᵥ x)
  let r := M *ᵥ x - a • x
  have hr : b ⬝ᵥ r = 0 := by
    dsimp only [r]
    rw [dotProduct_sub, swap_dot h, null, zero_dotProduct, dotProduct_smul, hx.1, smul_zero,
      sub_zero]
  have cross : r ⬝ᵥ (M *ᵥ x) - a * (r ⬝ᵥ x) = r ⬝ᵥ r := by
    conv_rhs => rhs; unfold r
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have line (t : ℝ) :
      0 ≤ (r ⬝ᵥ (M *ᵥ r) - a * (r ⬝ᵥ r)) + 2 * t * (r ⬝ᵥ r) := by
    have eq : b ⬝ᵥ (r + t • x) = 0 := by
      rw [dotProduct_add, dotProduct_smul, hr, hx.1, smul_zero, zero_add]
    have q := small _ eq
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hx.2] at q
    rw [swap_dot h x r, dotProduct_comm (M *ᵥ x) r, dotProduct_comm x r] at q
    conv_rhs => rhs; rhs; rw [← cross]
    unfold a
    linarith only [q]
  change M *ᵥ x = a • x
  apply sub_eq_zero.mp
  change r = 0
  classical
  by_contra nz
  have pr := self_pos nz
  let y := r ⬝ᵥ (M *ᵥ r) - a * (r ⬝ᵥ r)
  have e : 2 * (-(y + 1) / (2 * (r ⬝ᵥ r))) * (r ⬝ᵥ r) = -(y + 1) := by
    field_simp
    ring
  have bad := line (-(y + 1) / (2 * (r ⬝ᵥ r)))
  rw [e] at bad
  change 0 ≤ y + -(y + 1) at bad
  linarith

theorem least_positive {M : Matrix V V ℝ} (symm : M.IsSymm)
    {b : V → ℝ} (null : M *ᵥ b = 0)
    (strict : ∀ v : V → ℝ, b ⬝ᵥ v = 0 → v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v))
    {w : V → ℝ} (hw : b ⬝ᵥ w = 0) (pos : 0 < w ⬝ᵥ w) :
    IsLeast (positiveSpectrum M) (sInf (positiveSpectrum M)) ∧
    sInf (positiveSpectrum M) ≤ (w ⬝ᵥ (M *ᵥ w)) / (w ⬝ᵥ w) := by
  obtain ⟨t, _, ht⟩ := unit_scale hw pos
  obtain ⟨x, hx, small⟩ := minimum (M := M) (show (slice b).Nonempty from ⟨_, ht⟩)
  have nz : x ≠ 0 := by
    intro h
    have := hx.2
    simp [h] at this
  have best : IsLeast (positiveSpectrum M) (x ⬝ᵥ (M *ᵥ x)) := by
    refine ⟨⟨strict x hx.1 nz, x, nz, minimizer_eigen symm null hx small⟩, ?_⟩
    rintro a ⟨pa, v, nv, ev⟩
    have h := small v (eigen_orth symm null pa.ne' ev)
    rw [ev, dotProduct_smul, smul_eq_mul] at h
    exact le_of_mul_le_mul_right h (self_pos nv)
  rw [best.csInf_eq]
  exact ⟨best, (le_div_iff₀ pos).mpr (small _ hw)⟩

end TLMC.P00000001677
