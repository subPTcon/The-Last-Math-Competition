import Apollonian.Network
import Mathlib.Data.Fintype.Fin

/-! A deterministic history that always selects the face containing a
fixed edge. In order of birth, the other vertices form a path. -/

noncomputable section
namespace TLMC.P00000001677.Fan
open Finset

abbrev Vertex (n : ℕ) := Fin (n+3)

def a (n : ℕ) : Vertex n := ⟨0, by omega⟩
def b (n : ℕ) : Vertex n := ⟨1, by omega⟩
def c (n : ℕ) : Vertex n := ⟨2, by omega⟩
def outer (n : ℕ) : Face (Vertex n) := ⟨a n, b n, c n⟩

variable {n : ℕ}

def prev (v : Vertex n) : Vertex n := ⟨v.val-1, by omega⟩
def after (v : Vertex n) : Vertex n := ⟨min (v.val+1) (n+2), by omega⟩

def parents (v : Vertex n) : Finset (Vertex n) :=
  if v.val = 0 then {b n}
  else if v.val = 1 then {c n}
  else if v.val = 2 then {a n}
  else {a n, b n, prev v}

def born (n j : ℕ) : Finset (Vertex n) :=
  univ.filter (fun v => 3 ≤ v.val ∧ v.val ≤ j+2)

def active (j : ℕ) (hj : j ≤ n) : Face (Vertex n) :=
  ⟨a n, b n, ⟨j+2, by omega⟩⟩

theorem history (j : ℕ) (hj : j ≤ n) :
    ∃ A, Patch parents (outer n) (born n j) A ∧ active j hj ∈ A := by
  induction j with
  | zero =>
    have emp : born n 0 = ∅ := by
      ext v
      simp [born]
      omega
    rw [emp]
    exact ⟨{outer n}, .seed, mem_singleton_self _⟩
  | succ j ih =>
    have hj' : j ≤ n := by omega
    obtain ⟨A, patch, act⟩ := ih hj'
    let v : Vertex n := ⟨j+3, by omega⟩
    have eqn : born n (j+1) = insert v (born n j) := by
      ext u
      simp [born, v, Fin.ext_iff]
      omega
    have fresh : v ∉ born n j ∪ (outer n).corners := by
      simp [born, v, outer, a, b, c, Fin.ext_iff]
    have par : parents v = (active j hj').corners := by
      have v0 : v.val ≠ 0 := by unfold v; simp
      have v1 : v.val ≠ 1 := by unfold v; simp
      have v2 : v.val ≠ 2 := by unfold v; simp
      rw [parents, if_neg v0, if_neg v1, if_neg v2]
      rfl
    rw [eqn]
    refine ⟨_, patch.step act fresh par, mem_union_right _ ?_⟩
    exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))

def net (n : ℕ) : Network (Vertex n) where
  p := parents
  f := outer n
  proper := by
    change a n ≠ b n ∧ a n ≠ c n ∧ b n ≠ c n
    simp [a, b, c, Fin.ext_iff]
  pa := rfl
  pb := rfl
  pc := rfl
  s := born n n
  t := ∅
  frontS := (history n le_rfl).choose
  frontT := {outer n}
  first := (history n le_rfl).choose_spec.1
  second := .seed
  apart := by simp
  cover := by
    intro v
    simp only [outer, Face.mem, a, b, c, born, mem_filter, mem_univ, true_and, Fin.ext_iff]
    omega

theorem hubs (n : ℕ) :
    (∀ v, v ≠ a n → (net n).graph.Adj (a n) v) ∧
    (∀ v, v ≠ b n → (net n).graph.Adj (b n) v) := by
  constructor
  · intro v ne
    change v ∈ ({b n} : Finset _) ∨ a n ∈ parents v
    have hv : v.val ≠ 0 := fun e => ne (Fin.ext e)
    by_cases h : v.val = 1
    · exact .inl (mem_singleton.mpr (Fin.ext h))
    right
    rw [parents, if_neg hv, if_neg h]
    split <;> simp
  · intro v ne
    change v ∈ ({c n} : Finset _) ∨ b n ∈ parents v
    have hv : v.val ≠ 1 := fun e => ne (Fin.ext e)
    by_cases h : v.val = 2
    · exact .inl (mem_singleton.mpr (Fin.ext h))
    right
    rw [parents]
    split
    · exact mem_singleton_self _
    · simp

theorem rim (v : Vertex n) (va : v ≠ a n) (vb : v ≠ b n) :
    (net n).graph.neighborFinset v ⊆ {a n, b n, prev v, after v} := by
  intro u hu
  rw [SimpleGraph.mem_neighborFinset, Network.adj_iff] at hu
  change u ∈ parents v ∨ v ∈ parents u at hu
  simp only [Ne, parents, a, b, c, prev, after, mem_insert, mem_singleton, Fin.ext_iff] at va vb hu ⊢
  split_ifs at hu <;> simp only [mem_insert, mem_singleton, Fin.ext_iff, prev, a, b, c] at hu <;> omega

end TLMC.P00000001677.Fan
