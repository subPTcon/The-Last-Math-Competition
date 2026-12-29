import Apollonian.Minimum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Positivity

/-! The deterministic majorant for the uniform model.
A sixth-power estimate avoids logarithms and infinite products. -/

noncomputable section
namespace TLMC.P00000001677
open Filter Topology

def factor (j : ℕ) : ℝ := (2*(j : ℝ) + 3 - 1/3) / (2*(j : ℝ) + 3)

def decay (n : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ) 1 (fun j d => d * factor j) n

theorem decay_initial : decay 0 = 1 := rfl

theorem decay_succ (j : ℕ) : decay (j+1) = decay j * factor j := rfl

theorem factor_pos (j : ℕ) : 0 < factor j := by
  unfold factor
  exact div_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)

theorem decay_pos (j : ℕ) : 0 < decay j := by
  induction j with
  | zero => norm_num [decay_initial]
  | succ j ih => exact mul_pos ih (factor_pos j)

private theorem one_step (j : ℕ) :
    factor j ^ 6 * (2*(j : ℝ)+3+2) ≤ 2*(j : ℝ)+3 := by
  let F := 2*(j : ℝ)+3
  let t := 1/(3*F)
  have hf : 0 < F := by unfold F; positivity
  have ht : 0 < t := by unfold t; positivity
  have hq : factor j = 1-t := by
    change (F-1/3)/F = 1-1/(3*F)
    field_simp
    ring
  have bern : F+2 ≤ (1+t)^6 * F := by
    calc
      _ = (1 + (6 : ℕ)*t)*F := by norm_num [t]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by linarith) 6) hf.le
  have near : factor j * (1+t) ≤ 1 := by rw [hq]; nlinarith [sq_nonneg t]
  have p := factor_pos j
  calc
    _ ≤ factor j ^ 6 * ((1+t)^6 * F) := mul_le_mul_of_nonneg_left bern (by positivity)
    _ = (factor j * (1+t))^6 * F := by rw [mul_pow, mul_assoc]
    _ ≤ 1^6 * F :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) near _) hf.le
    _ = _ := by simp [F]

theorem decay_bound (j : ℕ) : decay j ^ 6 * (2*(j : ℝ)+3) ≤ 3 := by
  induction j with
  | zero => norm_num [decay_initial]
  | succ j ih =>
    rw [decay_succ, mul_pow, mul_assoc,
      show 2*((j+1 : ℕ) : ℝ)+3 = 2*(j : ℝ)+3+2 by push_cast; ring]
    exact (mul_le_mul_of_nonneg_left (one_step j) (by positivity)).trans ih

theorem decay_zero : Tendsto decay atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n, hn⟩ := exists_nat_gt (3 / ε^6)
  apply (eventually_ge_atTop n).mono
  intro j hj
  rw [Real.dist_eq, sub_zero, abs_of_pos (decay_pos j)]
  by_contra! high
  have large : 3 / ε^6 < 2*(j : ℝ)+3 := by
    have hj' : (n : ℝ) ≤ j := by exact_mod_cast hj
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hlt := (div_lt_iff₀ (by positivity : 0 < ε^6)).mp large
  have hpow := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.le high 6)
    (by positivity : (0 : ℝ) ≤ 2*j+3)
  linarith only [hlt, hpow, decay_bound j]

end TLMC.P00000001677
