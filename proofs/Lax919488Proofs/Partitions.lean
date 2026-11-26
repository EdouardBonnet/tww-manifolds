import Lax228581.TwinWidth
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Lax919488Proofs.Partitions

open Lax228581.TwinWidth

variable {V A : Type} [Fintype V] [DecidableEq V] [DecidableEq A] (G : SimpleGraph V)

def block (p : V → A) (a : A) : Finset V := Finset.univ.filter (p · = a)

def parts (p : V → A) : Finset (Finset V) := Finset.univ.image (fun v => block p (p v))

omit [DecidableEq V] in
@[simp] theorem mem_block {p : V → A} {v : V} {a : A} : v ∈ block p a ↔ p v = a := by
  simp [block]

theorem mem_parts {p : V → A} {B : Finset V} :
    B ∈ parts p ↔ ∃ v, block p (p v) = B := by simp [parts]

def Mixed (p : V → A) (a b : A) : Prop :=
  a ≠ b ∧ (∃ u v, p u = a ∧ p v = b ∧ G.Adj u v) ∧
    ∃ u v, p u = a ∧ p v = b ∧ ¬ G.Adj u v

def Bounded (p : V → A) (d : ℕ) : Prop :=
  ∀ a, ∃ S : Finset A, S.card ≤ d ∧ ∀ b, Mixed G p a b → b ∈ S

theorem degree_bound {p : V → A} {d : ℕ} (h : Bounded G p d) {B : Finset V}
    (hB : B ∈ parts p) : redDegree G (parts p) B ≤ d := by
  classical
  obtain ⟨v, rfl⟩ := mem_parts.mp hB
  obtain ⟨S, hS, cov⟩ := h (p v)
  have sub : {C | C ∈ parts p ∧ C ≠ block p (p v) ∧ ¬ Homogeneous G (block p (p v)) C} ⊆
      (↑(S.image (block p)) : Set (Finset V)) := by
    intro C ⟨hc, ne, hm⟩
    obtain ⟨w, rfl⟩ := mem_parts.mp hc
    apply Finset.mem_image.mpr
    refine ⟨p w, cov _ ⟨fun e => ne (congrArg (block p) e.symm), ?_, ?_⟩, rfl⟩
    · by_contra! hn
      exact hm (.inr (fun u hu z hz => hn u z (mem_block.mp hu) (mem_block.mp hz)))
    · by_contra! hn
      exact hm (.inl (fun u hu z hz => hn u z (mem_block.mp hu) (mem_block.mp hz)))
  exact (Set.ncard_le_ncard sub).trans (by rw [Set.ncard_coe_finset]; exact (Finset.card_image_le.trans hS :
    (S.image (block p)).card ≤ d))

def move (a b : A) (x : A) : A := if x = a then b else x

theorem move_parts (p : V → A) (a b : A) :
    parts (move a b ∘ p) = parts p ∨
      ∃ X ∈ parts p, ∃ Y ∈ parts p, X ≠ Y ∧
        parts (move a b ∘ p) = insert (X ∪ Y) (((parts p).erase X).erase Y) := by
  classical
  by_cases ab : a = b
  · left
    congr 1
    funext x
    simp [move, ab]; grind
  have other (v : V) (ha : p v ≠ a) (hb : p v ≠ b) :
      block (move a b ∘ p) (move a b (p v)) = block p (p v) := by
    ext z
    simp only [mem_block, Function.comp_apply, move, if_neg ha]
    split_ifs <;> grind
  have joined : block (move a b ∘ p) b = block p a ∪ block p b := by
    ext z
    simp only [mem_block, Finset.mem_union, Function.comp_apply, move]
    split_ifs <;> grind
  have image_eq : parts (move a b ∘ p) =
      Finset.univ.image (fun v => if p v = a ∨ p v = b then block p a ∪ block p b
        else block p (p v)) := by
    apply Finset.image_congr
    intro v _
    dsimp only [Function.comp_apply]
    split_ifs with h
    · rcases h with h|h <;> simpa [h, move, ab, Ne.symm ab] using joined
    · exact other v (fun e => h (.inl e)) (fun e => h (.inr e))
  rw [image_eq]
  by_cases ha : ∃ v, p v = a
  · by_cases hb : ∃ v, p v = b
    · right
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      have inj {v : V} {t : A} (he : block p (p v) = block p t) : p v = t := by
        apply mem_block.mp
        rw [← he]
        simp
      have ne : block p a ≠ block p b := by
        rw [← hx, ← hy]
        exact fun e => ab (hx.symm.trans ((inj e).trans hy))
      refine ⟨block p a, mem_parts.mpr ⟨x, by rw [hx]⟩, block p b,
        mem_parts.mpr ⟨y, by rw [hy]⟩, ne, ?_⟩
      ext C
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase, mem_parts]
      constructor
      · rintro ⟨v, h⟩
        split_ifs at h with H
        · exact .inl h.symm
        · subst C
          exact .inr ⟨fun e => H (.inr (inj e)), fun e => H (.inl (inj e)), v, rfl⟩
      · rintro (rfl | ⟨nb, na, v, rfl⟩)
        · exact ⟨x, by simp [hx]⟩
        · exact ⟨v, if_neg (by rintro (h|h); exact na (congrArg _ h); exact nb (congrArg _ h))⟩
    · left
      have em : block p b = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by simpa using hb)
      apply Finset.image_congr
      intro v _
      dsimp only
      split_ifs with H
      · rcases H with h|h
        · simp [em, h]
        · exact (hb ⟨v,h⟩).elim
      · rfl
  · left
    have em : block p a = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by simpa using ha)
    apply Finset.image_congr
    intro v _
    dsimp only
    split_ifs with H
    · rcases H with h|h
      · exact (ha ⟨v,h⟩).elim
      · simp [em, h]
    · rfl

set_option genSizeOf false in
set_option genInjectivity false in
/-- A tail of a contraction sequence, including its initial state. -/
structure Tail (d : ℕ) (P : Finset (Finset V)) where
  length : ℕ
  state : ℕ → Finset (Finset V)
  first : state 0 = P
  last : (state length).card ≤ 1
  step : ∀ i < length, ∃ X ∈ state i, ∃ Y ∈ state i, X ≠ Y ∧
    state (i+1) = insert (X ∪ Y) (((state i).erase X).erase Y)
  width : ∀ i ≤ length, ∀ B ∈ state i, redDegree G (state i) B ≤ d

theorem prepend {d : ℕ} {p : V → A} {a b : A} (good : Bounded G p d)
    (rest : Nonempty (Tail G d (parts (move a b ∘ p)))) : Nonempty (Tail G d (parts p)) := by
  obtain ⟨T⟩ := rest
  rcases move_parts p a b with same|merge
  · exact ⟨same ▸ T⟩
  refine ⟨⟨T.length+1, fun i => i.casesOn (parts p) T.state, rfl, T.last, ?_, ?_⟩⟩
  · rintro (_|i) hi
    · simpa [T.first] using merge
    · exact T.step i (by omega)
  · rintro (_|i) hi B hB
    · exact degree_bound G good hB
    · exact T.width i (by omega) B hB

theorem finish {d : ℕ} {p : V → A} (a : A) (h : ∀ v, p v = a) :
    Nonempty (Tail G d (parts p)) := by
  have sub : parts p ⊆ {block p a} := by
    intro B hB
    obtain ⟨v,rfl⟩ := mem_parts.mp hB
    simp [h v]
  refine ⟨⟨0, fun _ => parts p, rfl, (Finset.card_le_card sub).trans (by simp), by simp, ?_⟩⟩
  intro _ _ B hB
  apply degree_bound G _ hB
  intro t
  exact ⟨∅, by simp, by rintro b ⟨ne, ⟨u,v,hu,hv,_⟩,_⟩; exact (ne (by grind)).elim⟩

theorem from_injective {d : ℕ} {p : V → A} (inj : Function.Injective p)
    (tail : Nonempty (Tail G d (parts p))) : HasTwinWidthAtMost G d := by
  obtain ⟨T⟩ := tail
  have start : parts p = singletonPartition V := by
    apply Finset.image_congr
    intro v _
    ext x
    simp [inj.eq_iff]
  exact ⟨⟨T.length, T.state, T.first.trans start, T.last, T.step, fun i hi _ => T.width i hi _⟩⟩

end Lax919488Proofs.Partitions
