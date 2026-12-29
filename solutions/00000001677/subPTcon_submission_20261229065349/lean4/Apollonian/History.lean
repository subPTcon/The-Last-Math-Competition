import Apollonian.Average

/-! Keep the complete list of potentials as well as the graph at the
horizon. Values beyond the chosen horizon are padded with zero. The
probability of every event is defined by actual uniform subdivision. -/

noncomputable section
namespace TLMC.P00000001677
open Finset
open scoped Classical

abbrev Trace := ℕ → ℝ
abbrev Event := Trace → ℝ → Prop

def prepend (r : ℝ) (p : Trace) : Trace
  | 0 => r
  | i+1 => p i

def hit (k : ℕ) (ε : ℝ) : Event := fun p _ => ∃ i, k ≤ i ∧ ε ≤ p i

def exceptional (k : ℕ) : Event := fun p y => ¬ (0 ≤ y ∧ y ≤ 2 * p k)

variable {V : Type} [DecidableEq V] [Fintype V]

def run (s : Seed V) (A : Event) (xs : List V) : Stage V → ℝ :=
  xs.foldr (β := Event → Stage V → ℝ)
    (fun x cont B D =>
      (∑ g ∈ D.all.front, cont (fun p y => B (prepend (potential s D) p) y)
        (D.next x g)) / D.all.front.card)
    (fun B D => if B (prepend (potential s D) 0) (payoff D) then 1 else 0) A

theorem run_nil (s : Seed V) (A : Event) (D : Stage V) :
    run s A [] D = if A (prepend (potential s D) 0) (payoff D) then 1 else 0 := rfl

theorem run_cons (s : Seed V) (A : Event) (x : V) (xs : List V) (D : Stage V) :
    run s A (x :: xs) D =
      (∑ g ∈ D.all.front, run s (fun p y => A (prepend (potential s D) p) y)
        xs (D.next x g)) / D.all.front.card := rfl

theorem marginal (s : Seed V) (xs : List V) (D : Stage V) (B : ℝ → Prop) :
    run s (fun _ y => B y) xs D = avg (fun E => if B (payoff E) then 1 else 0) xs D := by
  induction xs generalizing D with
  | nil => rfl
  | cons x xs ih => simp only [run_cons, avg_cons, ih]

namespace Schedule
variable {s : Seed V} {D : Stage V} {xs : List V} {j : ℕ}

theorem run_one (h : Schedule s D xs j) : run s (fun _ _ => True) xs D = 1 := by
  simpa using (marginal s xs D (fun _ => True)).trans (by simpa using h.mass_one)

theorem exception_zero (h : Schedule s D xs j) : run s (exceptional xs.length) xs D = 0 := by
  induction xs generalizing D j with
  | nil =>
    exact if_neg (not_not_intro (h.valid.terminal h.done))
  | cons x xs ih =>
    rw [run_cons, List.length_cons]
    have eq : (fun p y => exceptional (xs.length + 1) (prepend (potential s D) p) y) =
        exceptional xs.length := rfl
    rw [eq, sum_congr rfl (fun _ hg => ih (h.next hg))]
    simp

private theorem hit_now {ε : ℝ} (h : Schedule s D xs j) (hi : ε ≤ potential s D) :
    run s (hit 0 ε) xs D = 1 := by
  cases xs with
  | nil => exact if_pos ⟨0, le_rfl, hi⟩
  | cons x xs =>
    have eq : (fun p y => hit 0 ε (prepend (potential s D) p) y) = (fun _ _ => True) := by
      funext p y
      exact propext (iff_true_intro ⟨0, le_rfl, hi⟩)
    have pos : 0 < (D.all.front.card : ℝ) := by exact_mod_cast h.positive
    rw [run_cons, eq, sum_congr rfl (fun _ hg => (h.next hg).run_one)]
    simp [pos.ne']

private theorem hit_later {k : ℕ} {ε r : ℝ} (no : k = 0 → r < ε) :
    (fun p y => hit k ε (prepend r p) y) = hit (k-1) ε := by
  funext p y
  apply propext
  constructor
  · rintro ⟨i, h, hi⟩
    cases i with
    | zero => exact (not_le.mpr (no (by omega)) hi).elim
    | succ i => exact ⟨i, by omega, hi⟩
  · rintro ⟨i, h, hi⟩
    exact ⟨i+1, by omega, hi⟩

/-- Elementary maximal inequality by stopping at the first crossing. -/
theorem hit_bound {ε : ℝ} (he : 0 < ε) (h : Schedule s D xs j) (k : ℕ) (hk : k ≤ xs.length) :
    run s (hit k ε) xs D * decay j ≤ (1/ε) * decay (j+k) * potential s D := by
  induction xs generalizing D j k with
  | nil =>
    have kz : k = 0 := by simpa using hk
    subst k
    rw [run_nil, Nat.add_zero]
    split
    · rename_i high
      obtain ⟨i, _, hi⟩ := high
      have large : ε ≤ potential s D := by
        cases i with
        | zero => exact hi
        | succ i => exact (not_le.mpr he hi).elim
      rw [one_mul, one_div, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ he]
      exact mul_le_mul_of_nonneg_left large (decay_pos _).le
    · rw [zero_mul]
      exact mul_nonneg (mul_nonneg (by positivity) (decay_pos _).le) (potential_nonneg _ _)
  | cons x xs ih =>
    by_cases now : k = 0 ∧ ε ≤ potential s D
    · rw [now.1, h.hit_now now.2, Nat.add_zero, one_mul, one_div,
        inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ he]
      exact mul_le_mul_of_nonneg_left now.2 (decay_pos _).le
    rw [run_cons, hit_later (k := k) (r := potential s D) (ε := ε)
      (fun e => lt_of_not_ge (fun hi => now ⟨e, hi⟩))]
    apply h.step_bound (mul_nonneg (by positivity) (decay_pos _).le)
    intro g hg
    have bound := ih (h.next hg) (k-1) (by simp only [List.length_cons] at hk; omega)
    apply bound.trans
    apply mul_le_mul_of_nonneg_right _ (potential_nonneg _ _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases z : k = 0
    · rw [z, Nat.zero_sub, Nat.add_zero, Nat.add_zero, decay_succ]
      apply mul_le_of_le_one_right (decay_pos _).le
      unfold factor
      exact (div_le_one (by positivity)).mpr (by linarith)
    · exact le_of_eq (congrArg decay (by omega))

end Schedule
end TLMC.P00000001677
