import Lax919488.RefinedDual
import Lax919488Proofs.Routing
import Lax919488Proofs.SmallDegree
import Lax919488Proofs.Pairing
import Mathlib.Logic.Equiv.Fin.Basic

namespace Lax919488Proofs.DualWidth

open Lax919488.FacePairings Lax919488.StackedPillows Lax919488.RefinedDual
open Lax228581.TwinWidth Lax919488Proofs.Routing

private theorem reverseNear {a b : ℕ} (h : Near a b) : Near b a := by
  unfold Near at *
  omega

private def ancestor (a j : ℕ) := max 1 (a / 2^j)

private theorem up (a j : ℕ) : Near (ancestor a j) (ancestor a (j+1)) := by
  simp only [ancestor,Nat.pow_succ,← Nat.div_div_eq_div_mul,Near]
  omega

variable {d n m : ℕ} (T : Diagram d (Fin n) (Fin m))

private def leaf (k : ℕ) (v : Fin n) := 2^k + v.val

private def position (k s : ℕ) (e : Fin m) (i : Fin (2*s)) :=
  if i.val < s then ancestor (leaf k (T.side e false).cell) (i.val+1)
  else ancestor (leaf k (T.side e true).cell) (2*s-i.val)

private theorem root {k s : ℕ} (hn : n ≤ 2^k) (ks : k ≤ s) (v : Fin n) :
    ancestor (leaf k v) s = 1 := by
  have hs : 2^k ≤ 2^s := Nat.pow_le_pow_right (by decide) ks
  have hlt : leaf k v < 2 * 2^s := by dsimp [leaf]; omega
  have hdiv := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mpr hlt
  unfold ancestor
  omega

private theorem below {k : ℕ} (hk : 0 < k) (hn : n ≤ 2^k) (v : Fin n) {j : ℕ}
    (hj : 0 < j) : ancestor (leaf k v) j < 2^k := by
  have p : 1 < 2^k := Nat.one_lt_pow (by omega) (by decide)
  have two : 2 ≤ 2^j := by exact Nat.one_lt_pow (by omega) (by decide)
  have lt : leaf k v < (2^k) * 2^j := calc
    _ < (2^k)*2 := by dsimp [leaf]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ two
  have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j)).mpr lt
  unfold ancestor
  omega

private theorem next {k s : ℕ} (hn : n ≤ 2^k) (ks : k ≤ s)
    (e : Fin m) (i j : Fin (2*s)) (h : j.val = i.val+1) :
    Near (position T k s e i) (position T k s e j) := by
  unfold position
  split_ifs with hi hj hj
  · rw [h]
    exact up _ _
  · have a : i.val+1 = s := by omega
    have b : 2*s-j.val = s := by omega
    rw [a,b,root hn ks,root hn ks]
    exact .inl rfl
  · omega
  · have eq : 2*s-i.val = (2*s-j.val)+1 := by omega
    rw [eq]
    exact reverseNear (up _ _)

private def node (k s : ℕ) : Cell (Fin n) (Fin m) s → ℕ :=
  Sum.elim (leaf k) fun p => position T k s p.1 p.2

private def rank (s : ℕ) : Cell (Fin n) (Fin m) s → ℕ :=
  Sum.elim (fun _ => 0) fun p => (finProdFinEquiv p).val + 1

private theorem edgeData {k s : ℕ} (hn : n ≤ 2^k) (hk : 0 < k) (ks : k ≤ s)
    (e : Fin m) (z : Fin (s+1) ⊕ (Fin s × Fin d)) :
    let u := ((refine T s).side (e,z) false).cell
    let v := ((refine T s).side (e,z) true).cell
    Near (node T k s u) (node T k s v) ∧ (0 < rank s u → 0 < rank s v →
      rank s u ≤ rank s v + 1 ∧ rank s v ≤ rank s u + 1) := by
  have hs : 0 < s := by omega
  have zero (v : Fin n) : ancestor (leaf k v) 0 = leaf k v := by
    simp [ancestor,leaf,show 1 ≤ 2^k + v.val by have := Nat.two_pow_pos k; omega]
  rcases z with j|⟨j,f⟩
  · simp only [refine,seam,originalSide]
    split_ifs with hj he he
    · dsimp [node,rank]
      refine ⟨?_,by simp⟩
      dsimp [position,leftHalf]
      simp only [hj,Nat.mul_zero,if_pos hs]
      simpa [zero] using up (leaf k (T.side e false).cell) 0
    · omega
    · dsimp [node,rank]
      refine ⟨next T hn ks e _ _ (by dsimp [leftHalf,rightHalf]; omega),?_⟩
      simp [finProdFinEquiv,leftHalf,rightHalf]
      omega
    · dsimp [node,rank]
      refine ⟨?_,by simp⟩
      have eq : j.val = s := by omega
      have a : ¬ (2*(j.val-1)+1 < s) := by omega
      have b : 2*s-(2*(j.val-1)+1) = 1 := by omega
      simpa [position,rightHalf,a,b,zero] using reverseNear (up (leaf k (T.side e true).cell) 0)
  · change Near (position T k s e (leftHalf j)) (position T k s e (rightHalf j)) ∧ _
    refine ⟨next T hn ks e _ _ rfl,?_⟩
    simp [rank,refine,leftHalf,rightHalf,finProdFinEquiv]
    omega

private theorem large {k s : ℕ} (hn : n ≤ 2^k) (hk : 0 < k) (ks : k ≤ s) :
    HasTwinWidthAtMost (refine T s).dual 4 := by
  apply route_width (G := (refine T s).dual)
  refine ⟨node T k s,rank s,2^k,?_,?_,?_,?_,?_⟩
  · rintro (v|⟨e,i⟩)
    · simp [node,rank,leaf]
    · simp only [rank,node,Sum.elim_inr,Nat.add_one_ne_zero,false_iff,not_le]
      unfold position
      split <;> apply below hk hn <;> omega
  · rintro (u|u) (v|v) hu hv eq <;> simp_all [rank,node,leaf,Fin.ext_iff]
  · rintro (u|u) (v|v) hu eq <;> simp_all [rank]
    exact finProdFinEquiv.injective (Fin.ext eq)
  · rintro u v ⟨_,⟨e,z⟩,b,rfl,rfl⟩
    cases b
    · exact (edgeData T hn hk ks e z).1
    · exact reverseNear (edgeData T hn hk ks e z).1
  · rintro u v ⟨_,⟨e,z⟩,b,rfl,rfl⟩ hu hv
    cases b
    · exact (edgeData T hn hk ks e z).2 hu hv
    · exact ((edgeData T hn hk ks e z).2 hv hu).symm

private theorem small {s : ℕ} (hs : s = 0) (hn : n ≤ 1) :
    HasTwinWidthAtMost (refine T s).dual 4 := by
  subst s
  have sseq : Subsingleton (Cell (Fin n) (Fin m) 0) := ⟨by
    rintro (a|⟨_,i⟩) (b|⟨_,j⟩)
    · congr 1
      apply Fin.ext
      omega
    all_goals first | exact Fin.elim0 i | exact Fin.elim0 j⟩
  let v := fun _ : Cell (Fin n) (Fin m) 0 => 0
  exact Partitions.from_injective _ (p := v) (fun _ _ _ => Subsingleton.elim ..)
    (Partitions.finish _ 0 (fun _ => rfl))

/-- In dimension zero the formal empty facets can only give a matching.
Number the endpoints of each matched pair consecutively. -/
private theorem zero_dimension {n m : ℕ} (T : Diagram 0 (Fin n) (Fin m)) (valid : T.IsPairing) :
    HasTwinWidthAtMost (refine T 0).dual 4 := by
  classical
  let vertex (p : Fin m × Bool) := (T.side p.1 p.2).cell
  have unique : Function.Injective vertex := by
    intro p q eq
    apply valid
    exact Prod.ext eq (Fin.ext (by
      have := ((T.side p.1 p.2).frame 0).isLt
      have := ((T.side q.1 q.2).frame 0).isLt
      omega))
  let number (p : Fin m × Bool) := 2*p.1.val + (if p.2 then 2 else 1)
  have index_ne : Function.Injective number := by
    rintro ⟨e,a⟩ ⟨f,b⟩ he
    cases a <;> cases b <;> simp [number] at he ⊢ <;> omega
  let r (v : Fin n) := if h : ∃ p, vertex p = v then number h.choose else 2*m+v.val+1
  have port (p : Fin m × Bool) : r (vertex p) = number p := by
    have hp : ∃ q, vertex q = vertex p := ⟨p,rfl⟩
    simp only [r,dif_pos hp]
    rw [unique hp.choose_spec]
  have low (p : Fin m × Bool) : number p ≤ 2*m := by
    rcases p with ⟨e,a⟩
    cases a <;> simp [number]
    omega
  have positive (v : Fin n) : 0 < r v := by
    dsimp [r]; split
    · unfold number; split <;> omega
    · omega
  have inj : Function.Injective r := by
    intro u v eq
    unfold r at eq
    split at eq <;> split at eq
    · rename_i a b
      exact a.choose_spec.symm.trans ((congrArg vertex (index_ne eq)).trans b.choose_spec)
    · rename_i a _
      have := low a.choose
      omega
    · rename_i _ b
      have := low b.choose
      omega
    · apply Fin.ext; omega
  let old : Cell (Fin n) (Fin m) 0 → Fin n :=
    Sum.elim id fun p => Fin.elim0 p.2
  have oi : Function.Injective old := by
    rintro (u|⟨_,i⟩) (v|⟨_,j⟩) h
    · exact congrArg Sum.inl h
    all_goals first | exact Fin.elim0 i | exact Fin.elim0 j
  apply route_width (G := (refine T 0).dual)
  refine ⟨fun _ => 0,r ∘ old,1,?_,?_,?_,fun _ _ _ => .inl rfl,?_⟩
  · intro v; simp [Nat.ne_of_gt (positive (old v))]
  · intro u _ h; exact (False.elim ((positive (old u)).ne' h))
  · intro u v _ eq; exact oi (inj eq)
  · rintro _ _ ⟨_,⟨e,j|⟨i,_⟩⟩,b,rfl,rfl⟩
    · have eq : j = 0 := Fin.ext (by simp)
      subst j
      have B (a : Bool) : old ((refine T 0).side (e,.inl 0) a).cell = vertex (e,a) := by
        cases a <;> rfl
      simp only [Function.comp_apply,B,port]
      cases b <;> simp [number]
    · exact Fin.elim0 i

/--
---
conclusion: Lax919488.RefinedDual.dual_width
---
Process the subdivided dual edges one at a time. Place the original vertices
at leaves of a binary heap and move the interior vertices of each path up
the source branch and down the target branch. At every intermediate partition
a tree node has at most 3 tree neighbors and 1 extra neighbor on the current
path. Finally contract the tree from the leaves inward.
-/
theorem dual_width (h : T.IsPairing) :
    HasTwinWidthAtMost (refine T (depth d n)).dual 4 := by
  by_cases hd : d = 0
  · subst d; exact zero_dimension T h
  rw [depth,if_neg hd]
  by_cases hn : n ≤ 1
  · exact small T (by simp [layers,Nat.clog_of_right_le_one hn]) hn
  · have hk := Nat.clog_pos (b := 2) (n := n) (by decide) (by omega)
    exact large T (Nat.le_pow_clog (by decide) n) hk (by unfold layers; omega)

/--
---
conclusion: Lax919488.RefinedDual.short_dual_width
---
Each pillow supplies two interior vertices, which can both be zipped directly
onto the tree. A stack with one pillow per tree level therefore suffices.
Graphs on at most 5 vertices and graphs of maximum degree at most 2 already
have twin-width at most 4.
-/
theorem short_dual_width (h : T.IsPairing) :
    HasTwinWidthAtMost (refine T (shortLayers d n)).dual 4 := by
  by_cases small : n ≤ 5
  · rw [shortLayers,if_pos (.inr small)]
    exact SmallDegree.small_order _ (by simpa [Cell] using small)
  by_cases dim : d ≤ 1
  · rw [shortLayers,if_pos (.inl dim)]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp dim with rfl|rfl
    · exact zero_dimension T h
    · exact SmallDegree.curve _ (Pairing.valid T h)
  · rw [shortLayers,if_neg (not_or.mpr ⟨dim,small⟩)]
    exact large T (Nat.le_pow_clog (by decide) n)
      (Nat.clog_pos (by decide) (by omega)) le_rfl

end Lax919488Proofs.DualWidth
