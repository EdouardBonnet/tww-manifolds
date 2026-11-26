import Lax919488Proofs.Partitions
import Lax919488.StackedPillows

namespace Lax919488Proofs.SmallDegree

open Lax919488Proofs.Partitions Lax228581.TwinWidth Lax919488.FacePairings

noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

private def active (p : V → V) := Finset.univ.image p

@[simp] private theorem in_active {p : V → V} {a : V} : a ∈ active p ↔ ∃ v, p v = a := by
  simp [active]

private theorem shrink {p : V → V} {a b : V} (hb : b ∈ active p) (ab : a ≠ b) :
    active (move a b ∘ p) = (active p).erase a := by
  ext c
  simp only [in_active,Finset.mem_erase,Function.comp_apply,move] at *
  constructor
  · rintro ⟨v,hv⟩
    split_ifs at hv with ea
    · subst c; exact ⟨ab.symm,hb⟩
    · exact ⟨hv ▸ ea,v,hv⟩
  · rintro ⟨ne,v,rfl⟩
    exact ⟨v,if_neg ne⟩

private theorem reduce (OK : (V → V) → Prop) (width : ∀ p, OK p → Bounded G p 4)
    (step : ∀ p, OK p → 1 < (active p).card → ∃ a ∈ active p, ∃ b ∈ active p,
      a ≠ b ∧ OK (move a b ∘ p)) {p : V → V} (good : OK p) : Nonempty (Tail G 4 (parts p)) := by
  classical
  induction hN : (active p).card using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases more : 1 < (active p).card
    · obtain ⟨a,ha,b,hb,ab,next⟩ := step p good more
      apply prepend G (width p good)
      apply ih _ _ next rfl
      rw [shrink hb ab,Finset.card_erase_of_mem ha]
      omega
    · have sub : parts p ⊆ (active p).image (block p) := by
        intro B hB
        obtain ⟨v,rfl⟩ := mem_parts.mp hB
        exact Finset.mem_image.mpr ⟨p v,in_active.mpr ⟨v,rfl⟩,rfl⟩
      have size := (Finset.card_le_card sub).trans Finset.card_image_le
      exact ⟨⟨0,fun _ => parts p,rfl,by omega,by simp,fun _ _ _ h => degree_bound G (width p good) h⟩⟩

theorem small_order (h : Fintype.card V ≤ 5) : HasTwinWidthAtMost G 4 := by
  classical
  apply from_injective G (p := id) Function.injective_id
  apply reduce G (fun _ => True) _ _ trivial
  · intro p _ a
    by_cases ha : a ∈ active p
    · refine ⟨(active p).erase a,?_,?_⟩
      · have hc : (active p).card ≤ Fintype.card V := Finset.card_le_univ _
        rw [Finset.card_erase_of_mem ha]
        omega
      · rintro b ⟨ne,⟨u,v,_,hv,_⟩,_⟩
        exact Finset.mem_erase.mpr ⟨ne.symm,in_active.mpr ⟨v,hv⟩⟩
    · exact ⟨∅,by simp,by rintro b ⟨_,⟨u,_,hu,_,_⟩,_⟩; exact (ha (in_active.mpr ⟨u,hu⟩)).elim⟩
  · intro p _ more
    obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp more
    exact ⟨a,ha,b,hb,ab,trivial⟩

private def nbr (p : V → V) (a : V) : Finset V := by
  classical
  exact Finset.univ.filter fun b => a ≠ b ∧ ∃ u v, p u = a ∧ p v = b ∧ G.Adj u v

@[simp] private theorem mem_nbr {p : V → V} {a b : V} : b ∈ nbr G p a ↔
    a ≠ b ∧ ∃ u v, p u = a ∧ p v = b ∧ G.Adj u v := by classical simp [nbr]

private theorem nbr_symm {p : V → V} {a b : V} (h : b ∈ nbr G p a) : a ∈ nbr G p b := by
  obtain ⟨ne,u,v,hu,hv,edge⟩ := (mem_nbr G).mp h
  exact (mem_nbr G).mpr ⟨ne.symm,v,u,hv,hu,edge.symm⟩

private theorem after {p : V → V} {a b : V}
    (degree : ∀ c, (nbr G p c).card ≤ 2)
    (choice : b ∈ nbr G p a ∨ ∀ c, nbr G p c = ∅) :
    ∀ c, (nbr G (move a b ∘ p) c).card ≤ 2 := by
  classical
  intro c
  by_cases cb : c = b
  · subst c
    have sub : nbr G (move a b ∘ p) b ⊆ ((nbr G p a).erase b) ∪ ((nbr G p b).erase a) := by
      intro t ht
      obtain ⟨ne,u,v,hu,hv,edge⟩ := (mem_nbr G).mp ht
      simp only [Function.comp_apply,move] at hu hv
      by_cases va : p v = a
      · simp_all
      rw [if_neg va] at hv
      subst t
      split_ifs at hu with ua
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne.symm,
          (mem_nbr G).mpr ⟨Ne.symm va,u,v,ua,rfl,edge⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨va,
          (mem_nbr G).mpr ⟨ne,u,v,hu,rfl,edge⟩⟩)
    have hc := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rcases choice with adj|none
    · rw [Finset.card_erase_of_mem adj,Finset.card_erase_of_mem (nbr_symm G adj)] at hc
      have := degree a
      have := degree b
      omega
    · simpa [none] using hc.trans (by simp [none] : ((nbr G p a).erase b).card + ((nbr G p b).erase a).card ≤ 2)
  · have sub : nbr G (move a b ∘ p) c ⊆ (nbr G p c).image (move a b) := by
      intro t ht
      obtain ⟨ne,u,v,hu,hv,edge⟩ := (mem_nbr G).mp ht
      change move a b (p u) = c at hu
      change move a b (p v) = t at hv
      have orig : p u = c := by unfold move at hu; split at hu <;> grind
      have diff : c ≠ p v := by
        rintro rfl
        exact ne (hu.symm.trans ((congrArg (move a b) orig).trans hv))
      exact Finset.mem_image.mpr ⟨p v,(mem_nbr G).mpr ⟨diff,u,v,orig,rfl,edge⟩,hv⟩
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (degree c))

private theorem max_degree_two (degree : ∀ a, (nbr G id a).card ≤ 2) : HasTwinWidthAtMost G 4 := by
  classical
  apply from_injective G (p := id) Function.injective_id
  apply reduce G (fun p => ∀ c, (nbr G p c).card ≤ 2) _ _ degree
  · intro p h a
    exact ⟨nbr G p a,(h a).trans (by decide),fun b h => (mem_nbr G).mpr ⟨h.1,h.2.1⟩⟩
  · intro p h more
    by_cases edge : ∃ a b, b ∈ nbr G p a
    · obtain ⟨a,b,adj⟩ := edge
      obtain ⟨ab,u,v,hu,hv,_⟩ := (mem_nbr G).mp adj
      exact ⟨a,in_active.mpr ⟨u,hu⟩,b,in_active.mpr ⟨v,hv⟩,ab,after G h (.inl adj)⟩
    · obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp more
      have none c := Finset.eq_empty_iff_forall_notMem.mpr (fun b hb => edge ⟨c,b,hb⟩)
      exact ⟨a,ha,b,hb,ab,after G h (.inr none)⟩

theorem curve {E : Type} (T : Diagram 1 V E) (valid : T.IsPairing) : HasTwinWidthAtMost T.dual 4 := by
  classical
  apply max_degree_two
  intro a
  let S := nbr T.dual id a
  have ports (b : S) : ∃ p : E × Bool,
      (T.side p.1 p.2).cell = a ∧ (T.side p.1 (!p.2)).cell = b.val := by
    obtain ⟨_,u,v,hu,hv,_,e,c,h₁,h₂⟩ := (mem_nbr T.dual).mp b.property
    exact ⟨(e,c),h₁.trans hu,h₂.trans hv⟩
  choose p hp using ports
  let facet (b : S) := (T.side (p b).1 (p b).2).frame 0
  have inj : Function.Injective facet := by
    intro b c eq
    have pe := valid (a₁ := p b) (a₂ := p c) (Prod.ext ((hp b).1.trans (hp c).1.symm) eq)
    exact Subtype.ext ((hp b).2.symm.trans (pe ▸ (hp c).2))
  have bound := Fintype.card_le_of_injective facet inj
  rw [Fintype.card_coe] at bound
  exact bound.trans_eq (Fintype.card_fin 2)

end
end Lax919488Proofs.SmallDegree
