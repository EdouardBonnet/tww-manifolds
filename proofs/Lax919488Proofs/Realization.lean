import Lax919488.PillowSubdivision
import Lax919488Proofs.SimplexSubdivision
import Lax919488Proofs.Pairing

namespace Lax919488Proofs.Realization

open Lax919488.FacePairings Lax919488.StackedPillows Lax919488Proofs.SimplexSubdivision

noncomputable section

variable {d : ℕ} {V E X : Type} [TopologicalSpace X]

def value (F : V → C(Simplex d,X)) (a : Side d V) (x : Simplex d) := F a.cell (frame a.frame x)

def Agrees (T : Diagram d V E) (F : V → C(Simplex d,X)) : Prop :=
  ∀ e (x : Simplex d), x.val 0 = 0 → value F (T.side e false) x = value F (T.side e true) x

def charts (T : Diagram d V E) (v : V) : C(Simplex d,T.Realization) := by
  letI : TopologicalSpace V := ⊥
  exact ⟨T.chart v, continuous_quot_mk.comp (continuous_const.prodMk continuous_id)⟩

theorem chart_agrees (T : Diagram d V E) : Agrees T (charts T) :=
  fun e x hx => Quot.sound (Diagram.Gluing.face e x hx)

def descend (T : Diagram d V E) (F : V → C(Simplex d,X)) (ok : Agrees T F) :
    C(T.Realization,X) := by
  letI : TopologicalSpace V := ⊥
  letI : DiscreteTopology V := ⟨rfl⟩
  let f : V × Simplex d → X := fun p => F p.1 p.2
  have eq : ∀ a b, T.Gluing a b → f a = f b := by
    rintro _ _ ⟨e,x,hx⟩
    exact ok e x hx
  exact ⟨Quot.lift f eq,continuous_quot_lift eq
    (continuous_prod_of_discrete_left.mpr fun v => (F v).continuous)⟩

@[simp] theorem descend_chart (T : Diagram d V E) (F : V → C(Simplex d,X)) (ok : Agrees T F)
    (v : V) (x : Simplex d) : descend T F ok (T.chart v x) = F v x := rfl

@[simp] private theorem frame_one (x : Simplex d) : frame 1 x = x := rfl

/-- The patches in a cell are indexed by the gluings oriented out of it. -/
abbrev Out (T : Diagram d V E) (v : V) := {e : E // (T.side e false).cell = v}

def source (T : Diagram d V E) (e : E) : Out T (T.side e false).cell := ⟨e,rfl⟩

def basis (T : Diagram d V E) (v : V) (e : Out T v) := (T.side e.val false).frame

def half {s : ℕ} (j : Fin s) (b : Bool) := if b then rightHalf j else leftHalf j

def localCharts (T : Diagram d V E) (s : ℕ) (F : Cell V E s → C(Simplex d,X)) (v : V) :
    Charts (Out T v) d X where
  core := F (.inl v)
  bead e j b := if hj : j<s then F (.inr (e.val,half ⟨j,hj⟩ b)) else F (.inl v)

private theorem seam_left (T : Diagram d V E) (s : ℕ) (F : Cell V E s → C(Simplex d,X))
    (e : E) (j : Fin (s+1)) (x : Simplex d) :
    value F (seam T s e j false) x =
      tip (basis T _) (localCharts T s F _) (source T e) j.val x := by
  rcases j with ⟨j,hj⟩
  cases j with
  | zero => rfl
  | succ j =>
    simp [value,seam,tip,localCharts,source,half,show j<s by omega]

private theorem seam_right (T : Diagram d V E) (s : ℕ) (F : Cell V E s → C(Simplex d,X))
    (e : E) (j : Fin (s+1)) (x : Simplex d) :
    value F (seam T s e j true) x = if hj : j.val<s then F (.inr (e,leftHalf ⟨j.val,hj⟩)) x
      else value (fun v => F (.inl v)) (T.side e true) x := by
  by_cases hj : j.val<s <;> simp [seam,value,hj,originalSide]

private theorem agrees_iff (T : Diagram d V E) (s : ℕ) (F : Cell V E s → C(Simplex d,X)) :
    Agrees (refine T s) F ↔
    (∀ v, Matches (basis T v) (fun _ => s) (localCharts T s F v)) ∧
    ∀ e (x : Simplex d), x.val 0 = 0 →
      tip (basis T _) (localCharts T s F _) (source T e) s x =
        value (fun v => F (.inl v)) (T.side e true) x := by
  constructor
  · intro H
    constructor
    · rintro v ⟨e,rfl⟩ j hj
      change j < s at hj
      constructor
      · intro x hx
        have he := H (e,.inl ⟨j,by omega⟩) x hx
        change value F (seam T s e _ false) x = value F (seam T s e _ true) x at he
        rw [seam_left,seam_right] at he
        simpa [localCharts,half,hj,source] using he
      · rintro x ⟨i,hi⟩
        let p : Equiv.Perm (Corner d) := Equiv.swap 0 i.succ
        have base : (frame p.symm x).val 0 = 0 := by
          change x.val (p 0) = 0
          simpa [p] using hi
        have he := H (e,.inr (⟨j,hj⟩,i)) (frame p.symm x) base
        change F (.inr (e,leftHalf _)) (frame p (frame p.symm x)) =
          F (.inr (e,rightHalf _)) (frame p (frame p.symm x)) at he
        simpa [localCharts,half,hj] using he
    · intro e x hx
      have he := H (e,.inl ⟨s,by omega⟩) x hx
      change value F (seam T s e _ false) x = value F (seam T s e _ true) x at he
      simpa only [seam_left,seam_right,lt_irrefl,dite_false] using he
  · rintro ⟨localOk,finish⟩ ⟨e,j|⟨j,i⟩⟩ x hx
    · change value F (seam T s e j false) x = value F (seam T s e j true) x
      rw [seam_left,seam_right]
      split_ifs with hj
      · simpa [localCharts,half,source,hj] using ((localOk _ (source T e) j.val hj).1 x hx)
      · have eq : j.val = s := by omega
        rw [eq]
        exact finish e x hx
    · let p : Equiv.Perm (Corner d) := Equiv.swap 0 i.succ
      let y := frame p x
      have side : y.val i.succ = 0 := by
        change x.val ((Equiv.swap 0 i.succ).symm i.succ) = 0
        simpa using hx
      have he := ((localOk _ (source T e) j.val j.isLt).2 y ⟨i,side⟩)
      change F (.inr (e,leftHalf j)) y = F (.inr (e,rightHalf j)) y
      simpa [localCharts,source,half,j.isLt] using he

variable (T : Diagram d V E) (s : ℕ)

private def owner : Cell V E s → V := Sum.elim id fun p => (T.side p.1 false).cell

variable (P : ∀ v, Patch (basis T v) (fun _ => s))

private def embedding : Cell V E s → C(Simplex d,Simplex d) :=
  Sum.elim (fun v => (P v).loc.core) fun ⟨e,i⟩ =>
    (P _).loc.bead (source T e) (i.val/2) (decide (i.val%2=1))

private theorem embed_half (v : V) (e : Out T v) (j : Fin s) (b : Bool) :
    embedding T s P (.inr (e.val,half j b)) = (P v).loc.bead e j.val b := by
  rcases e with ⟨e,rfl⟩
  cases b <;> simp [embedding,half,leftHalf,rightHalf,source,Nat.mul_add_div, Nat.add_mod]

private theorem embed_source (e : E) (j : Fin s) (b : Bool) :
    embedding T s P (.inr (e,half j b)) = (P _).loc.bead (source T e) j.val b :=
  embed_half T s P _ (source T e) j b

private def push (F : V → C(Simplex d,X)) (w : Cell V E s) :=
  (F (owner T s w)).comp (embedding T s P w)

private theorem pushed_bead (F : V → C(Simplex d,X)) (v : V) (e : Out T v)
    (j : ℕ) (hj : j<s) (b : Bool) (x : Simplex d) :
    (localCharts T s (push T s P F) v).bead e j b x = F v ((P v).loc.bead e j b x) := by
  rcases e with ⟨e,rfl⟩
  simp only [localCharts,dif_pos hj,push,ContinuousMap.comp_apply]
  rw [embed_source]
  rfl

private theorem pushed_tip (F : V → C(Simplex d,X)) (v : V) (e : Out T v)
    (j : ℕ) (hj : j≤s) (x : Simplex d) :
    tip (basis T v) (localCharts T s (push T s P F) v) e j x =
      F v (tip (basis T v) (P v).loc e j x) := by
  cases j with
  | zero => rfl
  | succ j => exact pushed_bead T s P F v e j (by omega) true x

private theorem free_target (h : T.IsPairing) (e : E) (x : Simplex d) (hx : x.val 0 = 0) :
    (P (T.side e true).cell).loc.core (frame (T.side e true).frame x) =
      frame (T.side e true).frame x := by
  apply (P _).free ((T.side e true).frame 0)
  · rintro ⟨f,hf⟩ eq
    have bad := h (a₁ := (f,false)) (a₂ := (e,true)) (Prod.ext hf eq)
    exact Bool.false_ne_true (congrArg Prod.snd bad)
  · change x.val ((T.side e true).frame.symm ((T.side e true).frame 0)) = 0
    simpa using hx

private theorem push_agrees (h : T.IsPairing) (F : V → C(Simplex d,X)) (good : Agrees T F) :
    Agrees (refine T s) (push T s P F) := by
  apply (agrees_iff ..).mpr
  constructor
  · intro v e j hj
    obtain ⟨seamEq,sideEq⟩ := (P v).compatible e j hj
    constructor
    · intro x hx
      rw [pushed_tip _ _ _ _ _ _ _ hj.le,pushed_bead _ _ _ _ _ _ _ hj,seamEq x hx]
    · intro x hx
      rw [pushed_bead _ _ _ _ _ _ _ hj,pushed_bead _ _ _ _ _ _ _ hj,sideEq x hx]
  · intro e x hx
    rw [pushed_tip _ _ _ _ _ _ _ le_rfl,(P _).ends _ _ hx]
    change _ = F _ ((P _).loc.core (frame (T.side e true).frame x))
    rw [free_target T s P h e x hx]
    exact good e x hx

private theorem covers_cell (v : V) (x : Simplex d) :
    ∃ w y, owner T s w = v ∧ embedding T s P w y = x := by
  rcases (P v).cover x with ⟨y,hy⟩|⟨e,j,hj,b,y,hy⟩
  · exact ⟨.inl v,y,rfl,hy⟩
  · refine ⟨.inr (e.val,half ⟨j,hj⟩ b),y,e.property,?_⟩
    rw [embed_half T s P v e]
    exact hy

private theorem assemble (h : T.IsPairing) (F : Cell V E s → C(Simplex d,X))
    (good : Agrees (refine T s) F) :
    ∃ g : V → C(Simplex d,X), Agrees T g ∧ ∀ w x, g (owner T s w) (embedding T s P w x) = F w x := by
  obtain ⟨ok,ends⟩ := (agrees_iff ..).mp good
  choose g core bead using fun v => (P v).extend _ (ok v)
  have tips (v : V) (e : Out T v) (j : ℕ) (hj : j≤s) (x : Simplex d) :
      g v (tip (basis T v) (P v).loc e j x) =
        tip (basis T v) (localCharts T s F v) e j x := by
    cases j with
    | zero => apply core
    | succ j => exact bead v e j (by omega) true x
  refine ⟨g,?_,?_⟩
  · intro e x hx
    let u := (T.side e false).cell
    let v := (T.side e true).cell
    change g u (frame (basis T u (source T e)) x) = g v (frame (T.side e true).frame x)
    rw [← (P u).ends (source T e) x hx,tips _ _ _ le_rfl,ends e x hx]
    rw [← free_target T s P h e x hx, core]
    rfl
  · rintro (v|⟨e,i⟩) x
    · exact core v x
    · let j : Fin s := ⟨i.val/2,by omega⟩
      let b := decide (i.val%2=1)
      have eq : i = half j b := by
        apply Fin.ext
        simp only [half,b,j]
        split <;> simp_all [leftHalf,rightHalf] <;> omega
      rw [eq,embed_source]
      have he := bead _ (source T e) j.val j.isLt b x
      simpa [localCharts,j.isLt,source,owner] using he

include P in
theorem refines (h : T.IsPairing) : (refine T s).Refines T := by
  let U := refine T s
  let down := descend U _ (push_agrees T s P h (charts T) (chart_agrees _))
  obtain ⟨g,good,acts⟩ := assemble T s P h (charts U) (chart_agrees U)
  let up := descend T g good
  have left (z : U.Realization) : up (down z) = z := by
    induction z using Quot.ind with
    | _ a => exact acts a.1 a.2
  have right (z : T.Realization) : down (up z) = z := by
    induction z using Quot.ind with
    | _ a =>
      obtain ⟨w,y,hw,he⟩ := covers_cell T s P a.1 a.2
      change down (g a.1 a.2) = T.chart a.1 a.2
      rw [← hw,← he,acts]
      rfl
  refine ⟨⟨⟨down,up,left,right⟩,down.continuous,up.continuous⟩,
    fun w => ⟨_,embedding T s P w,(embedding T s P w).continuous.isClosedEmbedding ?_,fun _ => rfl⟩⟩
  cases w with
  | inl v => exact (P v).coreInj
  | inr p => exact (P _).beadInj (source T p.1) (p.2.val/2) (by have := p.2.isLt; omega) _

/--
---
conclusion: Lax919488.PillowSubdivision.pillow_refinement
---
Cut the simplex at the source of each gluing into a smaller core and the two
halves of a pillow, keeping its other facets fixed. Iterate these cuts.
The local charts cover each old simplex and paste along exactly the specified
faces, giving inverse continuous maps on the two quotient realizations.
-/
theorem pillow_refinement {d n m : ℕ} (T : Diagram d (Fin n) (Fin m)) (s : ℕ)
    (hd : 0 < d ∨ s = 0) (h : T.IsPairing) : (refine T s).IsPairing ∧ (refine T s).Refines T := by
  refine ⟨Pairing.valid T h,?_⟩
  rcases hd with hd|rfl
  · let _ : NeZero d := ⟨hd.ne'⟩
    have get (v : Fin n) : Nonempty (Patch (basis T v) (fun _ => s)) := by
      apply exists_patch
      rintro ⟨e,he⟩ ⟨f,hf⟩ eq
      have E := h (a₁ := (e,false)) (a₂ := (f,false)) (Prod.ext (he.trans hf.symm) eq)
      exact Subtype.ext (congrArg Prod.fst E)
    exact refines T s (fun v => (get v).some) h
  · exact refines T 0 (fun v => emptyPatch (basis T v)) h

end
end Lax919488Proofs.Realization
