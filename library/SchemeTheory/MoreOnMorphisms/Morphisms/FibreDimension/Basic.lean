/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic

/-!
# The dimension of the fibres of a morphism of schemes

The dimension of the fibre of a morphism `f : X ⟶ Y` over a point is a function on `Y` with values
in `WithBot ℕ∞`; its value is `⊥` outside the image of `f`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.fiberDimension`

## Main results

* `AlgebraicGeometry.Scheme.Hom.fiberDimension_eq_of_isPullback`: for a morphism locally of finite
  type, the function of a base change is the composition with the morphism of bases.
* `AlgebraicGeometry.Scheme.Hom.fiberDimension_le_iff`: the dimension of a fibre is at most `d` if
  and only if its local dimensions are.

## References

* [Stacks Project, Lemma 37.30.2 (Tag 05F8)](https://stacks.math.columbia.edu/tag/05F8)
* [Stacks Project, Lemma 29.29.3 (Tag 02FY)](https://stacks.math.columbia.edu/tag/02FY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace Scheme.Hom

variable {X Y : Scheme.{u}}

/-- The dimension-of-fibres function of a morphism of schemes assigns to a point of the target the
dimension of the scheme-theoretic fibre over it. Points outside the image of the morphism have empty
fibre, hence dimension `⊥`. -/
@[stacks 05F8, ega "IV 14.2.4"]
noncomputable def fiberDimension (f : X ⟶ Y) : Y → WithBot ℕ∞ :=
  fun y ↦ topologicalKrullDim (f.fiber y)

/-- The dimension of a fibre is `⊥` exactly when that fibre is empty. -/
lemma fiberDimension_eq_bot_iff_isEmpty (f : X ⟶ Y) (y : Y) :
    f.fiberDimension y = ⊥ ↔ IsEmpty (f.fiber y) :=
  topologicalKrullDim_eq_bot_iff_isEmpty _

/-- Transporting a point of a fibre along an equality of base points commutes with the inclusion of
the fibre into the source. -/
lemma fiberι_cast (f : X ⟶ Y) {x : X} {y : Y} (h : f x = y) (z : f.fiber (f x)) :
    f.fiberι y (h ▸ z) = f.fiberι (f x) z := by cases h; rfl

/-- The point of the fibre over `y` determined by a point of the source lying over `y` is, after
transport along the equality of base points, the point one started from. -/
lemma cast_asFiber_fiberι (f : X ⟶ Y) (y : Y) (z : f.fiber y)
    (h : f (f.fiberι y z) = y) : h ▸ f.asFiber (f.fiberι y z) = z := by
  apply (f.fiberHomeo y).injective
  apply Subtype.ext
  simp only [Scheme.Hom.fiberHomeo_apply, fiberι_cast, Scheme.Hom.fiberι_asFiber]

/-- The local dimension of a fibre is unchanged by transporting its base point along an equality. -/
private lemma topologicalKrullDimAt_fiber_cast (f : X ⟶ Y) (x : X) (y : Y) (h : f x = y) :
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) =
      topologicalKrullDimAt (f.fiber y) (h ▸ f.asFiber x) := by cases h; rfl

/-- The local dimension of the fibre through a point of the source, computed at a point of the fibre
over a given base point, is the local dimension of that fibre at that point. -/
lemma topologicalKrullDimAt_fiber_fiberι (f : X ⟶ Y) (y : Y) (z : f.fiber y) :
    topologicalKrullDimAt (f.fiber (f (f.fiberι y z))) (f.asFiber (f.fiberι y z)) =
      topologicalKrullDimAt (f.fiber y) z := by
  rw [topologicalKrullDimAt_fiber_cast f _ y (apply_fiberι f y z),
    cast_asFiber_fiberι f y z (apply_fiberι f y z)]

/-- The dimension of a fibre is bounded by `d` exactly when the local dimension of the fibre through
every point of the source lying over the base point is. -/
lemma fiberDimension_le_iff (f : X ⟶ Y) (y : Y) (d : WithBot ℕ∞) :
    f.fiberDimension y ≤ d ↔
      ∀ x : X, f x = y → topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) ≤ d := by
  rw [fiberDimension, topologicalKrullDim_eq_iSup_topologicalKrullDimAt, iSup_le_iff]
  constructor
  · intro h x hx
    subst y
    exact h (f.asFiber x)
  · intro h z
    have hz := h (f.fiberι y z) (apply_fiberι f y z)
    rwa [topologicalKrullDimAt_fiber_fiberι] at hz

/-- The local dimension of the fibre through a point of the source is at most the dimension of that
fibre. -/
lemma topologicalKrullDimAt_fiber_le_fiberDimension (f : X ⟶ Y) {x : X} {y : Y}
    (h : f x = y) :
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) ≤ f.fiberDimension y :=
  (fiberDimension_le_iff f y _).mp le_rfl x h

/-- A lower bound for the local dimension of the fibre through a point of the source is a lower
bound for the dimension of that fibre. -/
lemma le_fiberDimension_of_le_topologicalKrullDimAt_fiber (f : X ⟶ Y) {x : X} {y : Y}
    {d : WithBot ℕ∞} (h : f x = y)
    (hd : d ≤ topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x)) :
    d ≤ f.fiberDimension y :=
  hd.trans (topologicalKrullDimAt_fiber_le_fiberDimension f h)

/-- The dimension-of-fibres function of a morphism locally of finite type is unchanged by base
change: for a pullback square with `f` locally of finite type, the dimension-of-fibres function of
the base change is the composite of that of `f` with the morphism of bases. -/
@[stacks 05F8]
lemma fiberDimension_eq_of_isPullback {X' Y' : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
    {f : X ⟶ Y} {g : Y' ⟶ Y} (hsq : IsPullback g' f' f g) [LocallyOfFiniteType f] :
    f'.fiberDimension = f.fiberDimension ∘ g := by
  funext y'
  refine le_antisymm ((fiberDimension_le_iff _ _ _).mpr fun x' hx' ↦ ?_) ?_
  · have hw : f (g' x') = g (f' x') := by
      simpa only [← Scheme.Hom.comp_apply] using congrArg (fun r : X' ⟶ Y ↦ r.base x') hsq.w
    rw [topologicalKrullDimAt_fiber_eq_of_isPullback hsq x']
    exact le_fiberDimension_of_le_topologicalKrullDimAt_fiber f (hw.trans (congrArg g hx'))
      le_rfl
  · refine (fiberDimension_le_iff _ _ _).mpr fun x hx ↦ ?_
    obtain ⟨x', hx'g, hx'f⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) x y' hx
    let z : X' := hsq.isoPullback.inv x'
    have hz : g' z = x := (congrArg (· x') hsq.isoPullback_inv_fst).trans hx'g
    have hzf : f' z = y' := (congrArg (· x') hsq.isoPullback_inv_snd).trans hx'f
    rw [← hz, ← topologicalKrullDimAt_fiber_eq_of_isPullback hsq z]
    exact le_fiberDimension_of_le_topologicalKrullDimAt_fiber f' hzf le_rfl

/-- For the chosen pullback: the dimension-of-fibres function of the base change of a morphism
locally of finite type along `g` is the composite of its own with `g`. -/
lemma fiberDimension_pullback_snd {Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    [LocallyOfFiniteType f] :
    (pullback.snd f g).fiberDimension = f.fiberDimension ∘ g :=
  fiberDimension_eq_of_isPullback (IsPullback.of_hasPullback f g)

end Scheme.Hom

end AlgebraicGeometry
