import Lax919488Proofs.PillowGeometry

namespace Lax919488Proofs.SimplexSubdivision

open Lax919488.FacePairings Lax919488Proofs.PillowGeometry

noncomputable section

variable {d : ℕ} {E : Type}

def frame (σ : Equiv.Perm (Corner d)) : C(Simplex d,Simplex d) :=
  ⟨reindex σ,by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply (σ.symm i)).comp continuous_subtype_val⟩

@[simp] theorem frame_inv (σ : Equiv.Perm (Corner d)) (x : Simplex d) :
    frame σ (frame σ.symm x) = x := by
  apply Subtype.ext
  funext i
  change x.val (σ (σ.symm i)) = x.val i
  simp

@[simp] theorem inv_frame (σ : Equiv.Perm (Corner d)) (x : Simplex d) :
    frame σ.symm (frame σ x) = x := frame_inv σ.symm x

theorem frame_injective (p : Equiv.Perm (Corner d)) : Function.Injective (frame p) :=
  fun {x y} h => by simpa using congrArg (frame p.symm) h

variable (σ : E → Equiv.Perm (Corner d))

set_option genSizeOf false in
set_option genInjectivity false in
/-- The core simplex and the two cells of each successive pillow on each arm. -/
structure Charts (E : Type) (d : ℕ) (X : Type) [TopologicalSpace X] where
  core : C(Simplex d,X)
  bead : E → ℕ → Bool → C(Simplex d,X)

variable {X : Type} [TopologicalSpace X]

def tip (A : Charts E d X) (e : E) : ℕ → Simplex d → X
  | 0 => fun x => A.core (frame (σ e) x)
  | j+1 => A.bead e j true

def Matches (D : E → ℕ) (A : Charts E d X) : Prop :=
  ∀ e j, j < D e →
    (∀ x : Simplex d, x.val 0 = 0 → tip σ A e j x = A.bead e j false x) ∧
    (∀ x : Simplex d, (∃ i : Fin d, x.val i.succ = 0) → A.bead e j false x = A.bead e j true x)

set_option genSizeOf false in
set_option genInjectivity false in
structure Patch (D : E → ℕ) where
  loc : Charts E d (Simplex d)
  coreInj : Function.Injective loc.core
  beadInj : ∀ e j, j < D e → ∀ b, Function.Injective (loc.bead e j b)
  compatible : Matches σ D loc
  ends : ∀ e (x : Simplex d), x.val 0 = 0 → tip σ loc e (D e) x = frame (σ e) x
  free : ∀ f, (∀ e, (σ e) 0 ≠ f) → ∀ x : Simplex d, x.val f = 0 → loc.core x = x
  cover : ∀ x, (∃ y, loc.core y = x) ∨
    ∃ e j, j < D e ∧ ∃ b y, loc.bead e j b y = x
  extend : ∀ {Y : Type} [TopologicalSpace Y] (A : Charts E d Y), Matches σ D A →
    ∃ q : C(Simplex d,Y), (∀ x, q (loc.core x) = A.core x) ∧
      ∀ e j, j < D e → ∀ b x, q (loc.bead e j b x) = A.bead e j b x

def emptyPatch : Patch σ (fun _ => 0) where
  loc := ⟨ContinuousMap.id _,fun _ _ _ => ContinuousMap.id _⟩
  coreInj := Function.injective_id
  beadInj := by intro e j h; exact (Nat.not_lt_zero j h).elim
  compatible := by intro e j h; exact (Nat.not_lt_zero j h).elim
  ends := by intros; rfl
  free := by intros; rfl
  cover := fun x => .inl ⟨x,rfl⟩
  extend := by intro Y _ A _; exact ⟨A.core,fun _ => rfl,by intro _ j h; omega⟩

variable [NeZero d]

private def coreMap (p : Equiv.Perm (Corner d)) :=
  (frame p).comp ((tile 2).comp (frame p.symm))

private theorem core_fixed (p : Equiv.Perm (Corner d)) (f : Corner d) (ne : p 0 ≠ f)
    (x : Simplex d) (hx : x.val f = 0) : coreMap p x = x := by
  have h : p.symm f ≠ 0 := by intro h; exact ne (by rw [← h,p.apply_symm_apply])
  obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero h
  have eq : (frame p.symm x).val j.succ = 0 := by
    change x.val (p j.succ) = 0
    rw [hj,p.apply_symm_apply,hx]
  change frame p (tile 2 (frame p.symm x)) = x
  rw [core_side _ ⟨j,eq⟩,frame_inv]

private def newBead (p : Equiv.Perm (Corner d)) (b : Bool) : C(Simplex d, Simplex d) :=
  (frame p).comp (tile (if b then 0 else 1))

private def inc [DecidableEq E] (D : E → ℕ) (a e : E) := if e = a then D e+1 else D e

private def grow [DecidableEq E] {D : E → ℕ} (P : Patch σ D) (a : E) (inj : Function.Injective
    (fun e => σ e 0)) : Patch σ (inc D a) := by
  let K := coreMap (σ a)
  let A : Charts E d (Simplex d) := ⟨K.comp P.loc.core,fun e j b =>
    if e = a ∧ j = D a then newBead (σ a) b else K.comp (P.loc.bead e j b)⟩
  have old e j (hj : j < D e) b x : A.bead e j b x = K (P.loc.bead e j b x) := by
    have no : ¬ (e=a ∧ j=D a) := by rintro ⟨rfl,rfl⟩; omega
    simp [A,no]
  have top b x : A.bead a (D a) b x = newBead (σ a) b x := by simp [A]
  have tip_old e j (hj : j ≤ D e) x : tip σ A e j x = K (tip σ P.loc e j x) := by
    cases j with
    | zero => rfl
    | succ j => exact old e j (by omega) true x
  have leD e : D e ≤ inc D a e := by unfold inc; split <;> omega
  have splitIndex e j (hj : j < inc D a e) : j < D e ∨ (e = a ∧ j = D a) := by
    unfold inc at hj
    split at hj <;> grind
  have kinj : Function.Injective K :=
    (frame_injective _).comp ((tile_injective 2).comp (frame_injective _))
  refine ⟨A,kinj.comp P.coreInj,?_,?_,?_,?_,?_,?_⟩
  · intro e j hj b
    rcases splitIndex e j hj with h|⟨rfl,rfl⟩
    · intro x y eq
      rw [old _ _ h,old _ _ h] at eq
      exact P.beadInj e j h b (kinj eq)
    · intro x y eq
      rw [top,top] at eq
      exact tile_injective _ (frame_injective _ eq)
  · intro e j hj
    rcases splitIndex e j hj with h|⟨rfl,rfl⟩
    · obtain ⟨seam,side⟩ := P.compatible e j h
      exact ⟨fun x hx => by rw [tip_old _ _ h.le,old _ _ h,seam x hx],
        fun x hx => by rw [old _ _ h,old _ _ h,side x hx]⟩
    · constructor
      · intro x hx
        rw [tip_old _ _ le_rfl,P.ends _ _ hx,top]
        simp only [K,coreMap,newBead,ContinuousMap.comp_apply,inv_frame,Bool.false_eq_true,
          if_false,seam_base x hx]
      · intro x hx
        rw [top,top]
        exact congrArg (frame (σ e)) (pillow_sides x hx)
  · intro e x hx
    by_cases he : e = a
    · subst e
      rw [show inc D a a = D a+1 by simp [inc],tip,top]
      exact congrArg (frame _) (outer_base x hx)
    · rw [inc,if_neg he,tip_old _ _ le_rfl,P.ends _ _ hx]
      apply core_fixed (σ a) ((σ e) 0) (fun eq => he (inj eq).symm)
      change x.val ((σ e).symm ((σ e) 0)) = 0
      simpa using hx
  · intro f hf x hx
    change K (P.loc.core x) = x
    rw [P.free f hf x hx]
    exact core_fixed _ _ (hf a) x hx
  · intro x
    obtain ⟨i,y,hy⟩ := covers (frame (σ a).symm x)
    have pasted : frame (σ a) (tile i y) = x := by rw [hy,frame_inv]
    fin_cases i
    · exact .inr ⟨a,D a,by simp [inc],true,y,(top ..).trans pasted⟩
    · exact .inr ⟨a,D a,by simp [inc],false,y,(top ..).trans pasted⟩
    · have hK : K (frame (σ a) y) = x := by simpa [K,coreMap] using pasted
      rcases P.cover (frame (σ a) y) with ⟨z,hz⟩|⟨e,j,hj,b,z,hz⟩
      · exact .inl ⟨z,(congrArg K hz).trans hK⟩
      · exact .inr ⟨e,j,hj.trans_le (leD e),b,z,(old _ _ hj ..).trans ((congrArg K hz).trans hK)⟩
  · intro Y _ B hB
    obtain ⟨q,hq,hb⟩ := P.extend B (fun e j hj => hB e j (hj.trans_le (leD e)))
    have htip e j (hj : j ≤ D e) x : q (tip σ P.loc e j x) = tip σ B e j x := by
      cases j with
      | zero => apply hq
      | succ j => exact hb e j (by omega) true x
    let F : Fin 3 → C(Simplex d,Y) := ![B.bead a (D a) true,B.bead a (D a) false,q.comp (frame (σ a))]
    obtain ⟨g,hg⟩ := paste F (by
      intro x hx
      change q (frame (σ a) x) = B.bead a (D a) false x
      rw [← P.ends a x hx,htip _ _ le_rfl]
      exact (hB a (D a) (by simp [inc])).1 x hx)
      (fun x hx => (hB a (D a) (by simp [inc])).2 x hx)
    let Q := g.comp (frame (σ a).symm)
    have core x : Q (K x) = q x := by
      change g (frame (σ a).symm (frame (σ a) (tile 2 (frame (σ a).symm x)))) = _
      rw [inv_frame,hg]
      exact congrArg q (frame_inv _ _)
    refine ⟨Q,fun x => (core _).trans (hq x),?_⟩
    intro e j hj b x
    rcases splitIndex e j hj with h|⟨rfl,rfl⟩
    · rw [old _ _ h,core,hb _ _ h]
    · rw [top]
      change g (frame (σ e).symm (frame (σ e) (tile _ x))) = _
      rw [inv_frame,hg]
      cases b <;> rfl

theorem exists_patch [Fintype E] (inj : Function.Injective (fun e => σ e 0)) (D : E → ℕ) :
    Nonempty (Patch σ D) := by
  classical
  induction hn : ∑ e, D e using Nat.strong_induction_on generalizing D with
  | h n ih =>
    by_cases zero : ∀ e, D e = 0
    · rw [show D = fun _ => 0 by funext e; exact zero e]
      exact ⟨emptyPatch σ⟩
    · obtain ⟨a,ha⟩ := not_forall.mp zero
      let D' := Function.update D a (D a-1)
      have eq : inc D' a = D := by
        funext e
        by_cases he : e=a <;> simp [inc,D',he,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ha)]
      have lt : ∑ e, D' e < n := by
        rw [← hn]
        apply Finset.sum_lt_sum
        · intro e _
          by_cases he : e=a <;> simp [D',he]
        · exact ⟨a,Finset.mem_univ _,by simp [D']; omega⟩
      obtain ⟨P⟩ := ih _ lt D' rfl
      exact eq ▸ ⟨grow σ P a inj⟩

end
end Lax919488Proofs.SimplexSubdivision
