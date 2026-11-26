import Lax919488.MultigraphTwinWidth
import Mathlib.Tactic

namespace Lax919488Proofs.Multiplicities

open Lax919488.FacePairings Lax919488.MultigraphTwinWidth Lax228581.TwinWidth

noncomputable section

variable {d : ℕ} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (T : Diagram d V E)

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem flip {e : E} {u v : V}
    (h : ∃ b, (T.side e b).cell = u ∧ (T.side e (!b)).cell = v) :
    ∃ b, (T.side e b).cell = v ∧ (T.side e (!b)).cell = u := by
  obtain ⟨b,hu,hv⟩ := h
  exact ⟨!b,hv,by simpa using hu⟩

omit [Fintype V] [DecidableEq V] in
private theorem mult_comm (u v : V) : edgeMultiplicity T u v = edgeMultiplicity T v u := by
  classical
  unfold edgeMultiplicity
  congr 1
  ext e
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨flip T,flip T⟩

omit [Fintype V] [DecidableEq V] in
private theorem support {u v : V} (h : u ≠ v) :
    T.dual.Adj u v ↔ 0 < edgeMultiplicity T u v := by
  classical
  simp [Diagram.dual,edgeMultiplicity,h,Finset.card_pos,Finset.Nonempty]

private def AllEdges (A B : Finset V) : Prop := ∀ u ∈ A, ∀ v ∈ B, T.dual.Adj u v
private def NoEdges (A B : Finset V) : Prop := ∀ u ∈ A, ∀ v ∈ B, ¬ T.dual.Adj u v

private def entry (A B : Finset V) : Entry := by
  classical
  exact if A = B then ⟨if A.card = 1 then ∑ u ∈ A, edgeMultiplicity T u u else 0,0⟩
    else if AllEdges T A B then
      ⟨if A.card = 1 ∧ B.card = 1 then max 1 (∑ u ∈ A, ∑ v ∈ B, edgeMultiplicity T u v) else 1,0⟩
    else if NoEdges T A B then ⟨0,0⟩ else ⟨0,1⟩

omit [Fintype V] in
private theorem entry_symm (A B : Finset V) : entry T A B = entry T B A := by
  classical
  by_cases eq : A = B
  · rw [eq]
  have allEq : AllEdges T A B ↔ AllEdges T B A :=
    ⟨fun h v hv u hu => (h u hu v hv).symm,fun h u hu v hv => (h v hv u hu).symm⟩
  have noEq : NoEdges T A B ↔ NoEdges T B A :=
    ⟨fun h v hv u hu ha => h u hu v hv ha.symm,fun h u hu v hv ha => h v hv u hu ha.symm⟩
  have sumEq : (∑ u ∈ A, ∑ v ∈ B, edgeMultiplicity T u v) =
      ∑ v ∈ B, ∑ u ∈ A, edgeMultiplicity T v u := by
    rw [Finset.sum_comm]
    simp_rw [mult_comm T _ _]
  simp only [entry,if_neg eq,if_neg (Ne.symm eq),allEq,noEq,sumEq,and_comm (a := A.card=1)]

omit [Fintype V] in
private theorem singleton_entry (u v : V) : entry T {u} {v} = ⟨edgeMultiplicity T u v,0⟩ := by
  classical
  by_cases eq : u=v
  · subst v; simp [entry]
  by_cases adj : T.dual.Adj u v
  · have pos := (support T eq).mp adj
    simp [entry,eq,AllEdges,adj]; exact pos
  · have zero : edgeMultiplicity T u v = 0 := Nat.eq_zero_of_not_pos (fun hp => adj ((support T eq).mpr hp))
    simp [entry,eq,AllEdges,NoEdges,adj,zero]

omit [Fintype V] in
private theorem black_iff {A B : Finset V} (ne : A ≠ B) :
    0 < (entry T A B).black ↔ AllEdges T A B := by
  classical
  simp only [entry,if_neg ne]
  split_ifs <;> simp_all

omit [Fintype V] in
private theorem blank_iff {A B : Finset V} (ne : A ≠ B) (ha : A.Nonempty) (hb : B.Nonempty) :
    entry T A B = ⟨0,0⟩ ↔ NoEdges T A B := by
  classical
  have contra (a : AllEdges T A B) (b : NoEdges T A B) := b _ ha.choose_spec _ hb.choose_spec
    (a _ ha.choose_spec _ hb.choose_spec)
  simp only [entry,if_neg ne]
  split_ifs <;> simp_all [Entry.mk.injEq]

private def Valid (P : Finset (Finset V)) : Prop :=
  (∀ A ∈ P, A.Nonempty) ∧ ∀ A ∈ P, ∀ B ∈ P, ∀ x ∈ A, x ∈ B → A = B

omit [Fintype E] in
private theorem stage_valid {k : ℕ} (S : PartitionSequence T.dual k) {i : ℕ}
    (hi : i ≤ S.stepCount) : Valid (S.partition i) := by
  classical
  induction i with
  | zero =>
    rw [S.starts]
    simp [Valid,singletonPartition]
  | succ i ih =>
    obtain ⟨A,ha,B,hb,ne,eq⟩ := S.step_merges i (by omega)
    obtain ⟨non,overlap⟩ := ih (by omega)
    rw [eq]
    constructor
    · intro C hc
      rcases Finset.mem_insert.mp hc with rfl|hc
      · exact (non A ha).mono Finset.subset_union_left
      · exact non C (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
    · simp only [Finset.mem_insert,Finset.mem_erase]
      grind

omit [Fintype V] in
private theorem union_large {P : Finset (Finset V)} (hp : Valid P) {A B : Finset V}
    (ha : A ∈ P) (hb : B ∈ P) (ne : A ≠ B) : (A ∪ B).card ≠ 1 := by
  obtain ⟨x,hx⟩ := hp.1 A ha
  obtain ⟨y,hy⟩ := hp.1 B hb
  have xy : x ≠ y := by rintro rfl; exact ne (hp.2 A ha B hb x hx hy)
  have := Finset.one_lt_card.mpr ⟨x,Finset.mem_union_left B hx,y,Finset.mem_union_right A hy,xy⟩
  omega

omit [Fintype V] in
private theorem merged {P : Finset (Finset V)} (hp : Valid P) {A B D : Finset V}
    (ha : A ∈ P) (hb : B ∈ P) (hd : D ∈ P) (ne : A ≠ B) (ad : A ≠ D) (bd : B ≠ D) :
    entry T (A ∪ B) D = combine (entry T A D) (entry T B D) := by
  classical
  obtain ⟨x,hx⟩ := hp.1 A ha
  have big := union_large hp ha hb ne
  have diff : A ∪ B ≠ D := by
    rintro rfl
    exact ad (hp.2 A ha _ hd x hx (Finset.mem_union_left B hx))
  have ae : AllEdges T (A ∪ B) D ↔ AllEdges T A D ∧ AllEdges T B D := by
    simp [AllEdges,or_imp,forall_and]
  have no : NoEdges T (A ∪ B) D ↔ NoEdges T A D ∧ NoEdges T B D := by
    simp [NoEdges,or_imp,forall_and]
  simp only [combine,black_iff T ad,black_iff T bd,blank_iff T ad (hp.1 _ ha) (hp.1 _ hd),
    blank_iff T bd (hp.1 _ hb) (hp.1 _ hd)]
  simp [entry,diff,big,ae,no]

omit [Fintype V] in
private theorem red_count (P : Finset (Finset V)) (A : Finset V) :
    ∑ B ∈ P, (entry T A B).red = redDegree T.dual P A := by
  classical
  have red (B : Finset V) : (entry T A B).red =
      if B ≠ A ∧ ¬ Homogeneous T.dual A B then 1 else 0 := by
    have hom : Homogeneous T.dual A B ↔ AllEdges T A B ∨ NoEdges T A B := Iff.rfl
    simp only [hom]
    unfold entry
    split_ifs <;> simp_all
  simp only [red,Finset.sum_boole]
  have eq : {B | B ∈ P ∧ B ≠ A ∧ ¬ Homogeneous T.dual A B} =
      (↑(P.filter (fun B => B ≠ A ∧ ¬ Homogeneous T.dual A B)) : Set (Finset V)) := by ext; simp
  rw [redDegree,eq,Set.ncard_coe_finset]
  congr 1

/--
---
conclusion: Lax919488.MultigraphTwinWidth.lift_sequence
---
Keep all original multiplicities between singleton parts. After a merge,
a homogeneous complete pair has one black edge, a homogeneous empty pair
has none, and a mixed pair has one red edge. These entries satisfy the
multigraph contraction rules and have the prescribed red degrees.
-/
theorem lift_sequence {k : ℕ} (h : HasTwinWidthAtMost T.dual k) : WidthAtMost T k := by
  classical
  obtain ⟨S⟩ := h
  refine ⟨⟨S.stepCount,S.partition,fun _ => entry T,fun _ => entry_symm T,S.starts,
    singleton_entry T,S.ends,?_,?_⟩⟩
  · intro i hi
    obtain ⟨A,ha,B,hb,ne,eq⟩ := S.step_merges i hi
    have hp := stage_valid T S hi.le
    have big := union_large hp ha hb ne
    refine ⟨A,ha,B,hb,ne,eq,by simp [entry,big],?_,fun _ _ _ _ => rfl⟩
    intro D hd
    simp only [Finset.mem_erase] at hd
    exact merged T hp ha hb hd.2.2 ne hd.2.1.symm hd.1.symm
  · intro i hi A ha
    rw [red_count]
    exact S.redDegree_le i hi ha

end
end Lax919488Proofs.Multiplicities
