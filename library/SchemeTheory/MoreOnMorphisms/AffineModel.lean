/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/EtaleNeighbourhood/AffineModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.LimitsOfSchemes.Descending.ConstructibleImage
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import Preliminaries.CommutativeAlgebra.FinitePresentation.FiniteTypeSystem
public import Preliminaries.Tags.StacksAttribute

/-!
# Affine models of a morphism over a base of finite type over the integers

An *affine finite-type model* of a morphism `f : X ⟶ S` of affine schemes consists of a
morphism `f₀ : X₀ ⟶ S₀` of affine schemes, with `S₀` of finite type over `Spec ℤ` and `f₀` of
finite type, together with a cartesian square exhibiting `f` as a base change of `f₀`. A model
may also be asked to satisfy a prescribed property `P`, recorded in its `property` field.

Two results are proved. The first combines two models: if `f` carries a model for `P` and a
model for `Q`, and both properties are stable under base change, then it carries a single model
for `P ⊓ Q`. The second refines a model so that a fibrewise condition which holds at every point
of `S` holds at every point of the base of the model.

## References

* [Stacks Project, Tag 05F4](https://stacks.math.columbia.edu/tag/05F4)
* [Stacks Project, Tag 05FL](https://stacks.math.columbia.edu/tag/05FL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The spectrum of a ring of finite type over `ℤ` is locally of finite type over the terminal
scheme. -/
theorem finiteType_spec_terminal (R : Type u) [CommRing R]
    [Algebra.FiniteType ℤ R] :
    LocallyOfFiniteType (terminal.from (Spec (.of R) : Scheme.{u})) := by
  let zMap : ULift.{u} ℤ →+* R :=
    (algebraMap ℤ R).comp ULift.ringEquiv.toRingHom
  let g : Spec (.of R) ⟶ Spec (.of (ULift.{u} ℤ)) :=
    Spec.map (CommRingCat.ofHom zMap)
  have hzMap : zMap.FiniteType :=
    (RingHom.finiteType_algebraMap.mpr inferInstance).comp
      (RingHom.FiniteType.of_surjective _ ULift.down_surjective)
  have : LocallyOfFiniteType g :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr hzMap
  let e : Spec (.of (ULift.{u} ℤ)) ≅ ⊤_ Scheme.{u} :=
    specULiftZIsTerminal.uniqueUpToIso terminalIsTerminal
  simpa only [Subsingleton.elim (g ≫ e.hom)
    (terminal.from (Spec (.of R) : Scheme.{u}))] using
      (inferInstance : LocallyOfFiniteType (g ≫ e.hom))

end AlgebraicGeometry
