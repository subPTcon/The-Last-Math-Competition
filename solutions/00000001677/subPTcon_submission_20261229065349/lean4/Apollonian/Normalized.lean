import Apollonian.Form

/-! Normalized Laplacian and spectral gap. The variational bound below
is a theorem about the least positive matrix eigenvalue. -/

noncomputable section
namespace TLMC.P00000001677
open Matrix SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def root (i : V) : ℝ := Real.sqrt (G.degree i : ℝ)

def scale (x : V → ℝ) : V → ℝ := fun i => root G i * x i

def inverseRoot : Matrix V V ℝ := diagonal (fun i => (root G i)⁻¹)

/-- D^(-1/2) (D-A) D^(-1/2) for the ordinary undirected graph. -/
def normalized : Matrix V V ℝ := inverseRoot G * lap G * inverseRoot G

def gap : ℝ := sInf (positiveSpectrum (normalized G))

theorem norm_symm : (normalized G).IsSymm := by
  have h : (inverseRoot G).IsSymm := isSymm_diagonal _
  rw [Matrix.IsSymm, normalized, transpose_mul, transpose_mul, h.eq, (lap_symm G).eq,
    Matrix.mul_assoc]

omit [DecidableEq V] in
theorem root_sq (i : V) : (root G i)^2 = (G.degree i : ℝ) :=
  Real.sq_sqrt (by positivity)

omit [DecidableEq V] in
theorem scaled_mass (x : V → ℝ) : root G ⬝ᵥ scale G x = mass G x := by
  simp only [scale, dotProduct, mass, ← mul_assoc, ← sq, root_sq]

omit [DecidableEq V] in
theorem scaled_square (x : V → ℝ) : scale G x ⬝ᵥ scale G x = square G x := by
  apply sum_congr rfl
  intro i _
  dsimp only [scale]
  rw [← sq, mul_pow, root_sq]

variable {G}

omit [DecidableEq V] in
theorem root_pos (hd : ∀ i, 0 < G.degree i) (i : V) : 0 < root G i :=
  Real.sqrt_pos.mpr (by exact_mod_cast hd i)

theorem unscale (hd : ∀ i, 0 < G.degree i) (x : V → ℝ) :
    inverseRoot G *ᵥ scale G x = x := by
  ext i
  rw [inverseRoot, mulVec_diagonal, scale, inv_mul_cancel_left₀ (root_pos hd i).ne']

theorem rescale (hd : ∀ i, 0 < G.degree i) (y : V → ℝ) :
    scale G (inverseRoot G *ᵥ y) = y := by
  ext i
  rw [scale, inverseRoot, mulVec_diagonal, mul_inv_cancel_left₀ (root_pos hd i).ne']

theorem norm_null (hd : ∀ i, 0 < G.degree i) : normalized G *ᵥ root G = 0 := by
  have e : scale G (fun _ => 1) = root G := by ext i; simp [scale]
  rw [← e, normalized, ← mulVec_mulVec, ← mulVec_mulVec, unscale hd, lap_one, mulVec_zero]

theorem scaled_energy (hd : ∀ i, 0 < G.degree i) (x : V → ℝ) :
    scale G x ⬝ᵥ (normalized G *ᵥ scale G x) = energy G x := by
  have d : (inverseRoot G).IsSymm := isSymm_diagonal _
  rw [normalized, ← mulVec_mulVec, ← mulVec_mulVec, swap_dot d, unscale hd, energy]

/-- The nullspace is exactly the multiples of the square-root degree vector. -/
theorem zero_form_iff (hc : G.Connected) (hd : ∀ i, 0 < G.degree i) (y : V → ℝ) :
    y ⬝ᵥ (normalized G *ᵥ y) = 0 ↔ ∃ c : ℝ, y = c • root G := by
  constructor
  · intro h
    let x := inverseRoot G *ᵥ y
    have s : scale G x = y := rescale hd y
    have z : energy G x = 0 := by rw [← scaled_energy hd x, s, h]
    obtain ⟨i⟩ := hc.nonempty
    refine ⟨x i, ?_⟩
    rw [← s]
    ext j
    simp only [scale, Pi.smul_apply, smul_eq_mul, constant_of_zero G hc z j i, mul_comm]
  · rintro ⟨a, rfl⟩
    rw [mulVec_smul, norm_null hd, smul_zero, dotProduct_zero]

theorem norm_nonneg (hd : ∀ i, 0 < G.degree i) (y : V → ℝ) :
    0 ≤ y ⬝ᵥ (normalized G *ᵥ y) := by
  have e := energy_nonneg G (inverseRoot G *ᵥ y)
  rwa [← scaled_energy hd, rescale hd] at e

theorem norm_strict (hc : G.Connected) (hd : ∀ i, 0 < G.degree i)
    (y : V → ℝ) (orth : root G ⬝ᵥ y = 0) (nz : y ≠ 0) :
    0 < y ⬝ᵥ (normalized G *ᵥ y) := by
  apply lt_of_le_of_ne (norm_nonneg hd y)
  intro he
  obtain ⟨a, ha⟩ := (zero_form_iff hc hd y).mp he.symm
  have h : y ⬝ᵥ y = 0 := by
    conv_lhs => lhs; rw [ha]
    rw [smul_dotProduct, orth, smul_zero]
  exact nz (dotProduct_self_eq_zero.mp h)

/-- Weighted mean zero is precisely orthogonality after rescaling. -/
theorem gap_bound (hc : G.Connected) (hd : ∀ i, 0 < G.degree i)
    (x : V → ℝ) (hx : mass G x = 0) (pos : 0 < square G x) :
    IsLeast (positiveSpectrum (normalized G)) (gap G) ∧
    gap G ≤ energy G x / square G x := by
  have h := least_positive (norm_symm G) (norm_null hd) (norm_strict hc hd)
    ((scaled_mass G x).trans hx) ((scaled_square G x).symm ▸ pos : 0 < scale G x ⬝ᵥ scale G x)
  rwa [scaled_square, scaled_energy hd] at h

end TLMC.P00000001677
