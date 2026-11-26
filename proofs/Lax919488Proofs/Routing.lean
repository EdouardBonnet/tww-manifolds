import Lax919488Proofs.Partitions

namespace Lax919488Proofs.Routing

open Lax919488Proofs.Partitions Lax228581.TwinWidth

/-- Equal or neighboring vertices in the binary heap. -/
def Near (a b : ℕ) : Prop := a = b ∨ a / 2 = b ∨ b / 2 = a

private theorem children {a b : ℕ} (h : Near a b) :
    b = a ∨ b = a / 2 ∨ b = 2*a ∨ b = 2*a+1 := by
  unfold Near at h
  omega

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

abbrev Label := ℕ ⊕ ℕ

private def treeLabels (a : ℕ) : Finset Label :=
  {.inl (a/2), .inl (2*a), .inl (2*a+1)}

private theorem tree_mem {a b : ℕ} (adj : Near a b) (ne : a ≠ b) :
    Sum.inl b ∈ treeLabels a := by
  rcases children adj with h|h|h|h <;> simp_all [treeLabels]

private theorem foldTree (n : ℕ) (p : V → ℕ) (bound : ∀ v, p v ≤ n)
    (edge : ∀ u v, G.Adj u v → Near (p u) (p v)) :
    Nonempty (Tail G 4 (parts (Sum.inl (β := ℕ) ∘ p))) := by
  induction n generalizing p with
  | zero => exact finish G (.inl 0) (by intro v; simp [show p v = 0 by have := bound v; omega])
  | succ n ih =>
    let q := move (n+1) ((n+1)/2) ∘ p
    have small (v : V) : q v ≤ n := by
      have := bound v
      simp only [q, Function.comp_apply, move]
      split <;> omega
    have near (u v : V) (h : G.Adj u v) : Near (q u) (q v) := by
      have := bound u
      have := bound v
      have he := edge u v h
      unfold Near at *
      simp only [q, Function.comp_apply, move]
      split <;> split <;> omega
    have eqn : Sum.inl (β := ℕ) ∘ q =
        move (.inl (n+1)) (.inl ((n+1)/2)) ∘ (Sum.inl ∘ p) := by
      funext v
      simp only [q, Function.comp_apply, move, Sum.inl.injEq]
      split <;> rfl
    have rest := ih q small near
    rw [eqn] at rest
    apply prepend G _ rest
    rintro (a|a)
    · refine ⟨treeLabels a, ?_, ?_⟩
      · exact Finset.card_le_three.trans (by decide)
      · rintro _ ⟨ne,⟨u,v,hu,hv,h⟩,_⟩
        obtain rfl := Sum.inl.inj hu
        rw [← hv]
        exact tree_mem (edge u v h) (fun e => ne (hv ▸ congrArg Sum.inl e))
    · exact ⟨∅, by simp, by rintro _ ⟨_,⟨u,v,hu,_,_⟩,_⟩; cases hu⟩

set_option genSizeOf false in
set_option genInjectivity false in
/-- Original vertices have rank zero. The other vertices are numbered in the
order in which their paths are traversed, and are sent to internal tree nodes. -/
structure Route where
  node : V → ℕ
  rank : V → ℕ
  cutoff : ℕ
  original : ∀ v, rank v = 0 ↔ cutoff ≤ node v
  leaves : ∀ u v, rank u = 0 → rank v = 0 → node u = node v → u = v
  indices : ∀ u v, 0 < rank u → rank u = rank v → u = v
  walk : ∀ u v, G.Adj u v → Near (node u) (node v)
  consecutive : ∀ u v, G.Adj u v → 0 < rank u → 0 < rank v →
    rank u ≤ rank v + 1 ∧ rank v ≤ rank u + 1

variable {G} (R : Route G)

private def label (t : ℕ) (v : V) : Label :=
  if R.rank v ≤ t then .inl (R.node v) else .inr (R.rank v)

omit [Fintype V] [DecidableEq V] in
private theorem label_tree {t a : ℕ} {v : V} :
    label R t v = .inl a ↔ R.rank v ≤ t ∧ R.node v = a := by
  simp [label]; split <;> simp_all

omit [Fintype V] [DecidableEq V] in
private theorem label_loose {t a : ℕ} {v : V} :
    label R t v = .inr a ↔ t < R.rank v ∧ R.rank v = a := by
  simp [label]; split <;> simp_all

omit [Fintype V] [DecidableEq V] in
private theorem loose_unique {t a : ℕ} {u v : V} (hu : label R t u = .inr a)
    (hv : label R t v = .inr a) : u = v := by
  obtain ⟨_,h⟩ := (label_loose R).mp hu
  obtain ⟨_,h'⟩ := (label_loose R).mp hv
  exact R.indices u v (by omega) (h.trans h'.symm)

omit [DecidableEq V] in
private theorem width (t : ℕ) : Bounded G (label R t) 4 := by
  classical
  rintro (a|a)
  · refine ⟨insert (.inr (t+1)) (treeLabels a), ?_, ?_⟩
    · exact Finset.card_le_four
    · rintro (b|b) ⟨ne,⟨u,v,hu,hv,h⟩,⟨w,z,hw,hz,hn⟩⟩
      · obtain ⟨_,rfl⟩ := (label_tree R).mp hu
        obtain ⟨_,rfl⟩ := (label_tree R).mp hv
        exact Finset.mem_insert_of_mem (tree_mem (R.walk u v h) (fun e => ne (congrArg Sum.inl e)))
      · obtain rfl := loose_unique R hv hz
        obtain ⟨ru,nu⟩ := (label_tree R).mp hu
        obtain ⟨_,nw⟩ := (label_tree R).mp hw
        obtain ⟨rv,rfl⟩ := (label_loose R).mp hv
        have pu : 0 < R.rank u := by
          by_contra! zero
          have zu : R.rank u = 0 := by omega
          have zw := (R.original w).mpr (by rw [nw, ← nu]; exact (R.original u).mp zu)
          exact hn ((R.leaves u w zu zw (nu.trans nw.symm)) ▸ h)
        have := R.consecutive u v h pu (by omega)
        have eq : R.rank v = t+1 := by omega
        simp [eq]
  · by_cases occ : ∃ u, label R t u = .inr a
    · obtain ⟨x,hx⟩ := occ
      refine ⟨insert (.inl (R.node x)) (treeLabels (R.node x)), ?_, ?_⟩
      · exact Finset.card_le_four
      · rintro (b|b) ⟨_,⟨u,v,hu,hv,h⟩,⟨w,z,hw,hz,hn⟩⟩
        · obtain rfl := loose_unique R hx hu
          obtain ⟨_,rfl⟩ := (label_tree R).mp hv
          by_cases eq : R.node x = R.node v
          · simp [eq]
          · exact Finset.mem_insert_of_mem (tree_mem (R.walk x v h) eq)
        · obtain rfl := loose_unique R hu hw
          obtain rfl := loose_unique R hv hz
          exact (hn h).elim
    · exact ⟨∅, by simp, by rintro _ ⟨_,⟨u,_,hu,_,_⟩,_⟩; exact (occ ⟨u,hu⟩).elim⟩

include R in
theorem route_width : HasTwinWidthAtMost G 4 := by
  classical
  let N := Finset.univ.sup R.rank
  let K := Finset.univ.sup R.node
  have last : label R N = Sum.inl ∘ R.node := by
    funext v
    exact (label_tree R).mpr ⟨Finset.le_sup (Finset.mem_univ v),rfl⟩
  have start : Function.Injective (label R 0) := by
    intro u v h
    cases eq : label R 0 v with
    | inl b =>
      obtain ⟨hu,nu⟩ := (label_tree R).mp (h.trans eq)
      obtain ⟨hv,nv⟩ := (label_tree R).mp eq
      exact R.leaves u v (by omega) (by omega) (nu.trans nv.symm)
    | inr b => exact loose_unique R (h.trans eq) eq
  apply from_injective G start
  have down (j : ℕ) : Nonempty (Tail G 4 (parts (label R (N-j)))) := by
    induction j with
    | zero =>
      simp only [Nat.sub_zero,last]
      exact foldTree G K R.node (fun v => Finset.le_sup (Finset.mem_univ v)) R.walk
    | succ j ih =>
      by_cases h : j < N
      · let t := N-(j+1)
        have eq : N-j = t+1 := by dsimp [t]; omega
        rw [eq] at ih
        by_cases hit : ∃ v, R.rank v = t+1
        · obtain ⟨v,hv⟩ := hit
          have next : label R (t+1) = move (.inr (t+1)) (.inl (R.node v)) ∘ label R t := by
            funext w
            by_cases hw : R.rank w = t+1
            · obtain rfl := R.indices v w (by omega) (hv.trans hw.symm)
              simp [label,move,hw]
            · simp only [Function.comp_apply,label,move]
              by_cases hle : R.rank w ≤ t
              · simp [hle,show R.rank w ≤ t+1 by omega]
              · simp [hle,show ¬ R.rank w ≤ t+1 by omega,hw]
          rw [next] at ih
          exact prepend G (width R t) ih
        · have eq' : label R (t+1) = label R t := by
            funext v
            have hv : R.rank v ≠ t+1 := fun e => hit ⟨v,e⟩
            simp [label,show (R.rank v ≤ t+1) ↔ R.rank v ≤ t by omega]
          rw [eq'] at ih
          exact ih
      · simpa [show N-(j+1)=N-j by omega] using ih
  simpa using down N

end Lax919488Proofs.Routing
