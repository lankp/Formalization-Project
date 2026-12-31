/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/
ConstructedDerivedAdjunctionRestrictScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.ConstructedDerivedAdjunction

/-!
# The adjunction between restriction of scalars and `R ℰom(f₊ 𝒪_Y, -)`

For a morphism `f : Y ⟶ X` of schemes, restriction of scalars `D(f₊ 𝒪_Y) ⥤ D(𝒪_X)` is left adjoint
to `R ℰom(f₊ 𝒪_Y, -) : D(𝒪_X) ⥤ D(f₊ 𝒪_Y)`.  The unit and the counit are those induced by the
adjunction of the underived functors.

## Main definitions

* `AlgebraicGeometry.derivedRestrictScalarsHomAdjunction`: this adjunction.

## References

* [Stacks Project, Tag 0BV0](https://stacks.math.columbia.edu/tag/0BV0)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.Functor

attribute [local instance] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- **The adjunction between restriction of scalars `D(f₊ 𝒪_Y) ⥤ D(𝒪_X)` and `R ℰom(f₊ 𝒪_Y, -)`**
derived from the adjunction of the underived functors.  See also [Stacks, Tag 0BV0]. -/
noncomputable def derivedRestrictScalarsHomAdjunction :
    derivedRestrictionOfScalars f ⊣ derivedHomSheaf f :=
  letI := restrictScalars_additive f
  letI := homSheaf_additive f
  letI := restrictionPreservesFiniteLimits f.toRingCatSheafHom
  letI := restrictScalars_preservesFiniteColimits f
  DCAG.DerivedFunctor.derivedAdjunction
    (RingedSpaceModuleAdjunction.restrictScalarsHomAdjunction f.toRingCatSheafHom)
    (derivedHomSheaf f) (derivedHomSheafUnit f) (exists_isKInjective_quasiIso X)

end AlgebraicGeometry
