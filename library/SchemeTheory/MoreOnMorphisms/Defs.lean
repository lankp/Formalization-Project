/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Cohen–Macaulay morphisms

A morphism with locally Noetherian fibres is Cohen–Macaulay at a point if it is flat there and the
local ring of the fibre is Cohen–Macaulay.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.IsCohenMacaulayAt`: Cohen–Macaulay at a point of the source.
* `AlgebraicGeometry.Scheme.Hom.IsCohenMacaulay`: Cohen–Macaulay at every point of the source.

## Main results

* `AlgebraicGeometry.isLocallyNoetherian_fiber_of_locallyOfFinitePresentation`: the fibres of a
  morphism locally of finite presentation are locally Noetherian.

## References

* [Stacks Project, Tag 045R](https://stacks.math.columbia.edu/tag/045R)
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- The fibres of a morphism locally of finite presentation are locally Noetherian. -/
public theorem isLocallyNoetherian_fiber_of_locallyOfFinitePresentation {X S : Scheme.{u}}
    (f : X ⟶ S) [LocallyOfFinitePresentation f] (y : S) :
    IsLocallyNoetherian (f.fiber y) := by
  have : LocallyOfFiniteType (f.fiberToSpecResidueField y) := by
    change LocallyOfFiniteType (Limits.pullback.snd f (S.fromSpecResidueField y))
    infer_instance
  exact LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField y)

/-- The isomorphism between the fibres of a morphism over two equal points. -/
public noncomputable def fiberIsoOfEq {X S : Scheme.{u}} (f : X ⟶ S)
    {y y' : S} (h : y = y') : f.fiber y ≅ f.fiber y' := by
  cases h
  exact Iso.refl _

/-- The isomorphism `fiberIsoOfEq f h` commutes with the inclusions of the fibres. -/
@[simp]
theorem fiberIsoOfEq_hom_fiberι {X S : Scheme.{u}} (f : X ⟶ S)
    {y y' : S} (h : y = y') :
    (fiberIsoOfEq f h).hom ≫ f.fiberι y' = f.fiberι y := by
  cases h
  rfl

/-- Let `z` be the point of the fibre over `y` with image `x` in `X`.  Then `fiberIsoOfEq f h` maps
the point of the fibre over `f x` given by `x` to `z`. -/
public theorem fiberIsoOfEq_hom_asFiber {X S : Scheme.{u}} (f : X ⟶ S) {x : X} {y : S}
    (h : f x = y) (z : f.fiber y) (hz : f.fiberι y z = x) :
    (fiberIsoOfEq f h).hom (f.asFiber x) = z := by
  apply (f.fiberι y).isEmbedding.injective
  rw [← Scheme.Hom.comp_apply, fiberIsoOfEq_hom_fiberι, f.fiberι_asFiber, hz]

/-- Let `x'` be a point of `X ×[Y] Y'` over `y'`.  Under the isomorphism of the fibre of `X ×[Y] Y'
⟶ Y'` over `y'` with the base change of the fibre of `f` to the residue field of `y'`, the point
`x'` is mapped to the image of `x'` in `X`. -/
public theorem fiberι_fst_isoPullback_hom_asFiber {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (x' : (pullback f g : Scheme.{u})) :
    f.fiberι (g (pullback.snd f g x'))
        (pullback.fst (f.fiberToSpecResidueField _) (Spec.map (g.residueFieldMap _))
          ((isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback f g)
            (pullback.snd f g x')).isoPullback.hom ((pullback.snd f g).asFiber x'))) =
      pullback.fst f g x' := by
  let H := isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback f g)
    (pullback.snd f g x')
  have h : H.isoPullback.hom ≫ pullback.fst _ _ ≫ f.fiberι (g (pullback.snd f g x')) =
      (pullback.snd f g).fiberι (pullback.snd f g x') ≫ pullback.fst f g := by
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ f.fiberι _) H.isoPullback_hom_fst).trans (pullback.lift_fst _ _ _)
  exact (congrArg (fun k : _ ⟶ X ↦ k ((pullback.snd f g).asFiber x')) h).trans
    (congrArg (pullback.fst f g) ((pullback.snd f g).fiberι_asFiber x'))

namespace Scheme.Hom
/-- A morphism with locally Noetherian fibres is Cohen–Macaulay at `x` if it is flat at `x` and the
local ring at `x` of the fibre over `f x` is Cohen–Macaulay. -/
@[stacks 045R "part (1)", ega "IV 6.8.1" "(ii)", sga "1 II 4.19"]
public abbrev IsCohenMacaulayAt {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y)) (x : X) : Prop :=
  letI := hf (f x)
  IsFlatAt f.toLRSHom.toShHom x ∧
    IsCohenMacaulayLocalRing ((f.fiber (f x)).presheaf.stalk (f.asFiber x))

/-- A morphism with locally Noetherian fibres is Cohen–Macaulay if it is so at every point of its
source. -/
@[stacks 045R "part (2)", ega "IV 6.8.1" "(ii), global"]
public abbrev IsCohenMacaulay {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y)) : Prop :=
  ∀ x : X, IsCohenMacaulayAt f hf x

end Scheme.Hom

end AlgebraicGeometry
