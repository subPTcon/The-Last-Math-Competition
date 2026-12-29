import Apollonian.Counts
import Apollonian.Minimum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-! The unweighted edge energy and diagonal degree form. -/

noncomputable section
namespace TLMC.P00000001677
open Finset SimpleGraph Matrix

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def degDiag : Matrix V V ℝ := diagonal (fun i => (G.degree i : ℝ))

def lap : Matrix V V ℝ := degDiag G - G.adjMatrix ℝ

def mass (x : V → ℝ) : ℝ := ∑ i, (G.degree i : ℝ) * x i

def square (x : V → ℝ) : ℝ := ∑ i, (G.degree i : ℝ) * (x i)^2

def energy (x : V → ℝ) : ℝ := x ⬝ᵥ (lap G *ᵥ x)

theorem lap_symm : (lap G).IsSymm :=
  (isSymm_diagonal _).sub G.isSymm_adjMatrix

theorem diag_dot (x : V → ℝ) : x ⬝ᵥ (degDiag G *ᵥ x) = square G x := by
  simp only [dotProduct, degDiag, mulVec_diagonal, square]
  apply sum_congr rfl
  intro _ _
  ring

theorem energy_eq (x : V → ℝ) :
    energy G x = square G x - x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  rw [energy, lap, sub_mulVec, dotProduct_sub, diag_dot]

theorem lap_one : lap G *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  ext i
  simp [lap, degDiag, sub_mulVec, mulVec_diagonal, adjMatrix_mulVec_apply]

theorem shift (x : V → ℝ) (r : ℝ) :
    energy G (fun i => x i - r) = energy G x := by
  have null : lap G *ᵥ (fun _ => r) = 0 := by
    have e : (fun _ : V => r) = r • (fun _ => (1 : ℝ)) := by ext; simp
    rw [e, mulVec_smul, lap_one, smul_zero]
  change (x - fun _ => r) ⬝ᵥ (lap G *ᵥ (x - fun _ => r)) = _
  rw [mulVec_sub, null, sub_zero, sub_dotProduct, swap_dot (lap_symm G) (fun _ => r),
    null, zero_dotProduct, sub_zero]
  rfl

omit [DecidableEq V] in
private theorem sum_row (x : V → ℝ) :
    (∑ i : V, ∑ j : V, if G.Adj i j then (x i)^2 else 0) = square G x := by
  have q := G.dotProduct_mulVec_adjMatrix (fun i => (x i)^2) (fun _ => (1 : ℝ))
  simp only [mul_one] at q
  rw [← q]
  simp only [dotProduct, adjMatrix_mulVec_apply, sum_const, nsmul_eq_mul,
    card_neighborFinset_eq_degree, mul_one, one_mul, square, mul_comm]

/-- Twice the ordinary unweighted edge energy. -/
theorem energy_double (x : V → ℝ) :
    (∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j)^2 else 0) = 2 * energy G x := by
  have col : (∑ i : V, ∑ j : V, if G.Adj i j then (x j)^2 else 0) = square G x := by
    rw [sum_comm, ← sum_row G x]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact if_congr (G.adj_comm j i) rfl rfl
  calc
    _ = (∑ i : V, ∑ j : V, if G.Adj i j then (x i)^2 else 0) +
        (∑ i : V, ∑ j : V, if G.Adj i j then (x j)^2 else 0) -
        2 * (∑ i : V, ∑ j : V, if G.Adj i j then x i * x j else 0) := by
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      split <;> ring
    _ = _ := by
      rw [sum_row, col, energy_eq, dotProduct_mulVec_adjMatrix]
      ring

theorem energy_nonneg (x : V → ℝ) : 0 ≤ energy G x := by
  have pos : 0 ≤ 2 * energy G x := by
    rw [← energy_double]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity
  linarith

theorem constant_of_zero (hc : G.Connected) {x : V → ℝ} (h : energy G x = 0) (i j : V) :
    x i = x j := by
  have row := energy_double G x
  rw [h, mul_zero] at row
  have eq (a b : V) (adj : G.Adj a b) : x a = x b := by
    have z := (sum_eq_zero_iff_of_nonneg
      (fun _ _ => sum_nonneg fun _ _ => by split <;> positivity)).mp row a (mem_univ _)
    have w := (sum_eq_zero_iff_of_nonneg (fun _ _ => by split <;> positivity)).mp z b (mem_univ _)
    simpa [adj, sub_eq_zero] using w
  obtain ⟨walk⟩ := hc i j
  induction walk with
  | nil => rfl
  | cons e _ ih => exact (eq _ _ e).trans ih

end TLMC.P00000001677
