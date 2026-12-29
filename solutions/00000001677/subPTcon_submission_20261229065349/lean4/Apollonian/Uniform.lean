import Apollonian.Average
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Sum

/-! An explicit sequence of finite laws with n+4 vertices. The first
four labels form the initial triangle and its first subdivision.
The other n labels are inserted in increasing order. -/

noncomputable section
namespace TLMC.P00000001677.Uniform
open Filter Topology

abbrev Vertex (n : ℕ) := Fin 4 ⊕ Fin n

def seed (n : ℕ) : Seed (Vertex n) where
  f := ⟨.inl 0, .inl 1, .inl 2⟩
  d := .inl 3
  proper := by simp [Face.Proper]
  out := by simp

def labels (n : ℕ) : List (Vertex n) := (List.finRange n).map Sum.inr

theorem order (n : ℕ) : Fintype.card (Vertex n) = n+4 := by
  simp [Vertex, Nat.add_comm]

theorem schedule (n : ℕ) : Schedule (seed n) (seed n).initial (labels n) 0 := by
  apply Seed.schedule
  · exact (List.nodup_finRange n).map Sum.inr_injective
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    simp [seed]
  · rintro (i | i)
    · fin_cases i <;> simp [seed]
    · exact .inr (.inr (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))

def expect (n : ℕ) (pay : Stage (Vertex n) → ℝ) : ℝ :=
  avg pay (labels n) (seed n).initial

theorem total_mass (n : ℕ) : expect n (fun _ => 1) = 1 := (schedule n).mass_one

def mean (n : ℕ) : ℝ := expect n payoff

def indicator {V : Type} [DecidableEq V] [Fintype V] (c ε : ℝ) (D : Stage V) : ℝ :=
  if ε ≤ |payoff D - c| then 1 else 0

/-- The exact probability of a deviation of at least ε from c. -/
def outside (c ε : ℝ) (n : ℕ) : ℝ := expect n (indicator c ε)

def Concentrates (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (outside c ε) atTop (𝓝 0)

theorem mean_bound (n : ℕ) : 0 ≤ mean n ∧ mean n ≤ 12 * decay n := by
  have bound := (schedule n).start payoff (C := 2) (by norm_num) (fun _ h => h.terminal)
  norm_num [labels] at bound
  exact bound

theorem outside_bound (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    0 ≤ outside 0 ε n ∧ outside 0 ε n ≤ 6 * (2/ε) * decay n := by
  have bound := (schedule n).start (indicator 0 ε) (C := 2/ε) (by positivity)
  rw [show (labels n).length = n by simp [labels]] at bound
  apply bound
  intro D h done
  obtain ⟨lo, hi⟩ := h.terminal done
  rw [indicator, sub_zero, abs_of_nonneg lo, div_mul_eq_mul_div]
  split
  · exact ⟨zero_le_one, (le_div_iff₀ he).mpr (by linarith)⟩
  · exact ⟨le_rfl, div_nonneg (lo.trans hi) he.le⟩

theorem mean_zero : Tendsto mean atTop (𝓝 0) :=
  squeeze_zero (fun n => (mean_bound n).1) (fun n => (mean_bound n).2)
    (by simpa using decay_zero.const_mul 12)

theorem concentrates_zero : Concentrates 0 := by
  intro ε he
  exact squeeze_zero (fun n => (outside_bound n he).1) (fun n => (outside_bound n he).2)
    (by simpa using decay_zero.const_mul (6 * (2/ε)))

/-- For this explicit law, even a strictly positive limit below the
conjectured threshold is impossible. -/
theorem no_positive_limit {c : ℝ} (hc : 0 < c) : ¬ Concentrates c := by
  intro H
  have half : 0 < c/2 := by linarith
  have lim := (concentrates_zero _ half).add (H _ half)
  have low : ∀ n, 1 ≤ outside 0 (c/2) n + outside c (c/2) n := by
    intro n
    apply (schedule n).lower_sum
    intro D
    simp only [indicator, sub_zero]
    split <;> split <;> norm_num1
    all_goals linarith [le_abs_self (payoff D), neg_le_abs (payoff D-c)]
  have := ge_of_tendsto' lim low
  linarith

end TLMC.P00000001677.Uniform
