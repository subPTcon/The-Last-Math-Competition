import Apollonian.Tree

/-!
A whole subtriangle receives no later edges from outside its interior.
Descending through any child of size at least k gives a subtriangle of
size between k and 3k whose vertices, except the first, have local parents.
-/

namespace TLMC.P00000001677
open Finset
variable {V : Type} [DecidableEq V]

/-- A vertex using an interior vertex as an older neighbor is itself inside. -/
def ClosedIn (p : V → Finset V) (S : Finset V) : Prop :=
  ∀ ⦃u v⦄, v ∈ S → v ∈ p u → u ∈ S

/-- All three neighbors acquired at birth are counted. At least one is
internal except possibly for the first vertex. -/
structure Block (p : V → Finset V) (S : Finset V) (k : ℕ) : Prop where
  low : k ≤ S.card
  high : S.card ≤ 3*k
  closed : ClosedIn p S
  three : ∀ v ∈ S, (p v).card = 3
  linked : ∃ r ∈ S, ∀ v ∈ S, v ≠ r → (p v ∩ S).Nonempty

namespace Tree
variable {p : V → Finset V} {f : Face V} {x : V} {L M R S : Finset V}
  {A B C : Finset (Face V)}

private theorem localize {D : Finset V} {u v : V} {a : Face V}
    (h : Tree p a D A) (child : a ∈ f.children x) (hu : u ∈ D)
    (edge : v ∈ p u) (ne : v ≠ x) (away : v ∉ f.corners) : v ∈ D := by
  rcases mem_union.mp (h.support u hu edge) with z | z
  · exact z
  · exact False.elim ((mem_insert.mp ((Face.child child).2 z)).elim ne away)

private theorem children_closed
    (birth : p x = f.corners) (new : x ∉ L ∪ M ∪ R)
    (lm : Disjoint L M) (lr : Disjoint L R) (mr : Disjoint M R)
    (l : Tree p (f.left x) L A) (m : Tree p (f.mid x) M B) (r : Tree p (f.right x) R C)
    (apart : Disjoint (insert x (L ∪ M ∪ R)) f.corners)
    (closed : ClosedIn p (insert x (L ∪ M ∪ R))) :
    ClosedIn p L ∧ ClosedIn p M ∧ ClosedIn p R := by
  have same : ∀ {u v}, v ∈ L ∪ M ∪ R → v ∈ p u →
      (u ∈ L ∧ v ∈ L) ∨ (u ∈ M ∧ v ∈ M) ∨ (u ∈ R ∧ v ∈ R) := by
    intro u v hv edge
    have vs := mem_insert_of_mem hv (b := x)
    have ne : v ≠ x := by rintro rfl; exact new hv
    have away := disjoint_left.mp apart vs
    have hu := closed vs edge
    simp only [mem_insert, mem_union] at hu
    rcases hu with rfl | (hu | hu) | hu
    · exact (away (birth ▸ edge)).elim
    · exact .inl ⟨hu, localize l (by simp [Face.children]) hu edge ne away⟩
    · exact .inr (.inl ⟨hu, localize m (by simp [Face.children]) hu edge ne away⟩)
    · exact .inr (.inr ⟨hu, localize r (by simp [Face.children]) hu edge ne away⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro u v hv e
    rcases same (by simp [hv]) e with a | a | a
    · exact a.1
    · exact (disjoint_left.mp lm hv a.2).elim
    · exact (disjoint_left.mp lr hv a.2).elim
  · intro u v hv e
    rcases same (by simp [hv]) e with a | a | a
    · exact (disjoint_left.mp lm a.2 hv).elim
    · exact a.1
    · exact (disjoint_left.mp mr hv a.2).elim
  · intro u v hv e
    rcases same (by simp [hv]) e with a | a | a
    · exact (disjoint_left.mp lr a.2 hv).elim
    · exact (disjoint_left.mp mr a.2 hv).elim
    · exact a.1

theorem select_block (tree : Tree p f S A) {k : ℕ} (hk : 0 < k)
    (large : k ≤ S.card) (apart : Disjoint S f.corners)
    (closed : ClosedIn p S) (three : ∀ v ∈ S, (p v).card = 3) :
    ∃ T, Block p T k := by
  induction tree with
  | leaf => simp at large; omega
  | @node f x L M R A B C birth new lm lr mr l m r il im ir =>
    let D := insert x (L ∪ M ∪ R)
    have sl : L ⊆ D := fun v h => by simp [D, h]
    have sm : M ⊆ D := fun v h => by simp [D, h]
    have sr : R ⊆ D := fun v h => by simp [D, h]
    have clean : ∀ {E : Finset V} {g : Face V}, E ⊆ D → x ∉ E → g ∈ f.children x →
        Disjoint E g.corners := by
      intro E g e nx child
      apply disjoint_left.mpr
      intro v hv h
      rcases mem_insert.mp ((Face.child child).2 h) with rfl | h
      · exact nx hv
      · exact disjoint_left.mp apart (e hv) h
    obtain ⟨cl, cm, cr⟩ := children_closed birth new lm lr mr l m r apart closed
    simp only [mem_union, not_or] at new
    by_cases hl : k ≤ L.card
    · exact il hl (clean sl new.1.1 (by simp [Face.children])) cl (fun _ h => three _ (sl h))
    by_cases hm : k ≤ M.card
    · exact im hm (clean sm new.1.2 (by simp [Face.children])) cm (fun _ h => three _ (sm h))
    by_cases hr : k ≤ R.card
    · exact ir hr (clean sr new.2 (by simp [Face.children])) cr (fun _ h => three _ (sr h))
    have high : D.card ≤ 3*k := by
      change (insert x (L ∪ M ∪ R)).card ≤ _
      have := card_insert_le x (L ∪ M ∪ R)
      have := card_union_le L M
      have := card_union_le (L ∪ M) R
      omega
    have xd : x ∈ D := mem_insert_self _ _
    refine ⟨D, large, high, closed, three, x, xd, ?_⟩
    intro v hv ne
    have a := (mem_insert.mp hv).resolve_left ne
    simp only [mem_union] at a
    rcases a with (a | a) | a
    · exact l.hit sl ⟨x, mem_inter.mpr ⟨by simp [Face.left], xd⟩⟩ v a
    · exact m.hit sm ⟨x, mem_inter.mpr ⟨by simp [Face.mid], xd⟩⟩ v a
    · exact r.hit sr ⟨x, mem_inter.mpr ⟨by simp [Face.right], xd⟩⟩ v a

end Tree
end TLMC.P00000001677
