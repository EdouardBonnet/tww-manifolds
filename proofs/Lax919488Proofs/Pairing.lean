import Lax919488.StackedPillows
import Mathlib.Tactic

namespace Lax919488Proofs.Pairing

open Lax919488.FacePairings Lax919488.StackedPillows

theorem valid {d s : ℕ} {V E : Type} (T : Diagram d V E) (h : T.IsPairing) :
    (refine T s).IsPairing := by
  have old (e f : E) (a b : Bool)
      (hc : (T.side e a).cell = (T.side f b).cell)
      (hf : (T.side e a).frame 0 = (T.side f b).frame 0) : e = f ∧ a = b :=
    Prod.mk.inj (h (a₁ := (e,a)) (a₂ := (f,b)) (Prod.ext hc hf))
  rintro ⟨⟨e,j|⟨j,i⟩⟩,a⟩ ⟨⟨f,k|⟨k,l⟩⟩,b⟩ eq <;> cases a <;> cases b <;>
    simp only [refine,seam,Side.port,originalSide] at eq <;>
    split_ifs at eq <;>
    simp [leftHalf,rightHalf] at eq ⊢ <;>
    grind [Fin.ext_iff]

end Lax919488Proofs.Pairing
