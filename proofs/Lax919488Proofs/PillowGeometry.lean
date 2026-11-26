import Lax919488.FacePairings
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

namespace Lax919488Proofs.PillowGeometry

open Lax919488.FacePairings
open scoped BigOperators

noncomputable section

variable {d : ℕ} [NeZero d]

def height (x : Simplex d) : ℝ := x.val 0 / d
def foot (x : Simplex d) (i : Fin d) : ℝ := x.val i.succ + height x
def roof (x : Simplex d) : ℝ := Finset.univ.inf' Finset.univ_nonempty (foot x)

private theorem pos : (0 : ℝ) < d := by exact_mod_cast (NeZero.pos d)

omit [NeZero d] in
private theorem height_nonneg (x : Simplex d) : 0 ≤ height x :=
  div_nonneg (x.property.1 _) (by positivity)

private theorem height_le (x : Simplex d) : height x ≤ roof x := by
  apply Finset.le_inf'
  intro i _
  dsimp [foot]
  linarith [x.property.1 i.succ]

private theorem roof_le (x : Simplex d) (i : Fin d) : roof x ≤ foot x i :=
  Finset.inf'_le _ (Finset.mem_univ i)

private theorem side_iff (x : Simplex d) :
    height x = roof x ↔ ∃ i : Fin d, x.val i.succ = 0 := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (foot x)
    refine ⟨i,?_⟩
    change roof x = foot x i at hi
    dsimp [foot] at hi
    linarith
  · rintro ⟨i,hi⟩
    apply le_antisymm (height_le x)
    simpa [foot,hi] using roof_le x i

private theorem base_iff (x : Simplex d) : height x = 0 ↔ x.val 0 = 0 := by
  simp [height, (pos (d := d)).ne']

private theorem sum_foot (x : Simplex d) : ∑ i, foot x i = 1 := by
  have hx := x.property.2
  rw [Fin.sum_univ_succ] at hx
  simp only [foot,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,height]
  field_simp [ne_of_gt (pos (d := d))]
  linarith

/-- Move on the interval over the same point of the distinguished facet. -/
def place (x : Simplex d) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ roof x) : Simplex d :=
  ⟨Fin.cases ((d : ℝ)*t) (fun i => foot x i-t), by
    intro i
    refine Fin.cases (by simpa using mul_nonneg (pos (d := d)).le lo) (fun j => ?_) i
    simpa using sub_nonneg.mpr (hi.trans (roof_le x j)), by
    rw [Fin.sum_univ_succ]
    simp [Finset.sum_sub_distrib,sum_foot]
    ⟩

@[simp] private theorem place_height (x : Simplex d) (t : ℝ) (lo hi) :
    height (place x t lo hi) = t := by
  change (d : ℝ)*t / d = t
  field_simp [ne_of_gt (pos (d := d))]

@[simp] private theorem place_foot (x : Simplex d) (t : ℝ) (lo hi) :
    foot (place x t lo hi) = foot x := by
  funext i
  change foot x i - t + height (place x t lo hi) = foot x i
  simp

@[simp] private theorem place_roof (x : Simplex d) (t : ℝ) (lo hi) :
    roof (place x t lo hi) = roof x := by simp [roof]

private theorem ext {x y : Simplex d} (hf : foot x = foot y) (ht : height x = height y) :
    x = y := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [height, (pos (d := d)).ne'] using ht
  · have := congrFun hf j
    dsimp [foot] at this
    linarith

private def level (i : Fin 3) (r t : ℝ) : ℝ :=
  if i = 0 then t/3 else if i = 1 then (2*r-t)/3 else (2*r+t)/3

private theorem level_bounds (i : Fin 3) (x : Simplex d) :
    0 ≤ level i (roof x) (height x) ∧ level i (roof x) (height x) ≤ roof x := by
  have := height_nonneg x
  have := height_le x
  unfold level
  split_ifs <;> constructor <;> linarith

def tile (i : Fin 3) : C(Simplex d, Simplex d) where
  toFun x := place x (level i (roof x) (height x))
    (level_bounds i x).1 (level_bounds i x).2
  continuous_toFun := by
    have hh : Continuous (height (d := d)) := (continuous_apply (0 : Corner d)).comp
      continuous_subtype_val |>.div_const _
    have hf (j : Fin d) : Continuous (fun x : Simplex d => foot x j) :=
      ((continuous_apply j.succ).comp continuous_subtype_val).add hh
    have hr : Continuous (roof (d := d)) :=
      Continuous.finset_inf'_apply _ (fun j _ => hf j)
    have ht : Continuous (fun x : Simplex d => level i (roof x) (height x)) := by
      unfold level
      split_ifs <;> fun_prop
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact continuous_const.mul ht
    · exact (hf k).sub ht

@[simp] private theorem tile_height (i : Fin 3) (x : Simplex d) :
    height (tile i x) = level i (roof x) (height x) := place_height x _ (level_bounds i x).1 (level_bounds i x).2
@[simp] private theorem tile_foot (i : Fin 3) (x : Simplex d) :
    foot (tile i x) = foot x := place_foot x _ (level_bounds i x).1 (level_bounds i x).2

theorem tile_injective (i : Fin 3) : Function.Injective (tile (d := d) i) := by
  intro x y eq
  have hf : foot x = foot y := by simpa using congrArg foot eq
  have hr : roof x = roof y := congrArg (Finset.univ.inf' Finset.univ_nonempty) hf
  have ht := congrArg height eq
  simp only [tile_height,hr,level] at ht
  apply ext hf
  split_ifs at ht <;> linarith

theorem outer_base (x : Simplex d) (h : x.val 0 = 0) : tile 0 x = x := by
  apply ext (tile_foot ..)
  simp [level, (base_iff x).mpr h]

theorem core_side (x : Simplex d) (h : ∃ j : Fin d, x.val j.succ = 0) : tile 2 x = x := by
  apply ext (tile_foot ..)
  simp [level, ← (side_iff x).mpr h]
  ring

theorem seam_base (x : Simplex d) (h : x.val 0 = 0) : tile 2 x = tile 1 x := by
  apply ext (by simp)
  simp [level,(base_iff x).mpr h]

theorem pillow_sides (x : Simplex d) (h : ∃ j : Fin d, x.val j.succ = 0) :
    tile 1 x = tile 0 x := by
  apply ext (by simp)
  simp [level,← (side_iff x).mpr h]
  ring

theorem covers (x : Simplex d) : ∃ i y, tile i y = x := by
  have lo := height_nonneg x
  have hi := height_le x
  have fromLevel (i : Fin 3) (t : ℝ) (ht : 0 ≤ t) (hr : t ≤ roof x)
      (eqn : level i (roof x) t = height x) : ∃ i y, tile i y = x := by
    refine ⟨i,place x t ht hr,ext (by simp) ?_⟩
    simpa using eqn
  by_cases hl : 3*height x ≤ roof x
  · apply fromLevel 0 (3*height x) (by linarith) hl
    simp [level]
  by_cases hm : 3*height x ≤ 2*roof x
  · apply fromLevel 1 (2*roof x-3*height x) (by linarith) (by linarith)
    simp [level]
  · apply fromLevel 2 (3*height x-2*roof x) (by linarith) (by linarith)
    simp [level]

/-- Paste the three charts of the cut simplex along their common facets. -/
theorem paste {X : Type} [TopologicalSpace X] (F : Fin 3 → C(Simplex d,X))
    (base : ∀ x : Simplex d, x.val 0 = 0 → F 2 x = F 1 x)
    (side : ∀ x : Simplex d, (∃ j : Fin d, x.val j.succ = 0) → F 1 x = F 0 x) :
    ∃ g : C(Simplex d,X), ∀ i x, g (tile i x) = F i x := by
  let q : Fin 3 × Simplex d → Simplex d := fun p => tile p.1 p.2
  have cq : Continuous q := continuous_prod_of_discrete_left.mpr (fun i => (tile i).continuous)
  have sq : Function.Surjective q := by
    intro x
    obtain ⟨i,y,h⟩ := covers x
    exact ⟨(i,y),h⟩
  have hq := cq.isClosedMap.isQuotientMap cq sq
  let f : C(Fin 3 × Simplex d,X) :=
    ⟨fun p => F p.1 p.2, continuous_prod_of_discrete_left.mpr fun i => (F i).continuous⟩
  have equal : ∀ a b, q a = q b → f a = f b := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    change tile i x = tile j y at eq
    have hf : foot x = foot y := by simpa using congrArg foot eq
    have hr : roof x = roof y := congrArg (Finset.univ.inf' Finset.univ_nonempty) hf
    have he := congrArg height eq
    simp only [tile_height,← hr] at he
    have lx := height_nonneg x
    have ly := height_nonneg y
    have ux := height_le x
    have uy := height_le y
    rw [← hr] at uy
    have ht : height x = height y := by
      fin_cases i <;> fin_cases j <;> simp [level] at he <;> linarith
    obtain rfl := ext hf ht
    change F i x = F j x
    have b (hz : height x = 0) := base x ((base_iff x).mp hz)
    have s (hs : height x = roof x) := side x ((side_iff x).mp hs)
    fin_cases i <;> fin_cases j <;> simp [level] at he <;>
      first | rfl | exact b (by linarith) | exact (b (by linarith)).symm |
        exact s (by linarith) | exact (s (by linarith)).symm |
        exact (b (by linarith)).trans (s (by linarith)) |
        exact ((b (by linarith)).trans (s (by linarith))).symm
  let Q : C(Fin 3 × Simplex d,Simplex d) := ⟨q,cq⟩
  have H : Topology.IsQuotientMap Q := hq
  have he : Function.FactorsThrough f Q := fun {a b} => equal a b
  exact ⟨H.lift f he, fun i x => DFunLike.congr_fun (H.lift_comp f he) (i,x)⟩

end
end Lax919488Proofs.PillowGeometry
