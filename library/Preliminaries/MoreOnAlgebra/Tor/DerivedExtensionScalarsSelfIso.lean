/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedExtensionScalarsSelfIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Composition
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp

/-!
# Derived extension of scalars along an isomorphism of rings

Let `e : R ≃+* S` be an isomorphism of commutative rings. Extension of scalars along `e` is exact,
since it is restriction of scalars along `e⁻¹`. So every complex computes derived extension of
scalars along `e`, and derived extension and restriction of scalars along `e` are inverse to each
other.

## Main definitions

* `CochainComplex.DerivedExtensionScalars.totalDerivedExtendRestrictScalarsSelfIso`: extension and
  then restriction of scalars is the identity functor of `D(R)`.
* `CochainComplex.DerivedExtensionScalars.totalDerivedRestrictExtendScalarsSelfIso`: restriction and
  then extension of scalars is the identity functor of `D(S)`.

## Main results

* `CochainComplex.DerivedExtensionScalars.isIso_comparison_of_ringEquiv`: every complex computes
  derived extension of scalars along `e`.

## References

* [Stacks Project, Tag 06Y5](https://stacks.math.columbia.edu/tag/06Y5)
* [Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v wR wS

namespace CochainComplex.DerivedExtensionScalars

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Restriction and then extension of scalars along an isomorphism of rings is the identity functor.
-/
private def restrictExtendScalarsSelfIsoLarge (e : R ≃+* S) :
    ModuleCat.restrictScalars.{max u v} e.toRingHom ⋙
        ModuleCat.extendScalars.{u, u, max u v} e.toRingHom ≅
      𝟭 (ModuleCat.{max u v} S) :=
  Functor.isoWhiskerLeft _ (ModuleCat.extendScalarsIsoRestrictScalarsSymmLarge.{u, v} e) ≪≫
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).unitIso.symm

/-- Extension and then restriction of scalars along an isomorphism of rings is the identity functor.
-/
private def extendRestrictScalarsSelfIsoLarge (e : R ≃+* S) :
    ModuleCat.extendScalars.{u, u, max u v} e.toRingHom ⋙
        ModuleCat.restrictScalars.{max u v} e.toRingHom ≅
      𝟭 (ModuleCat.{max u v} R) :=
  Functor.isoWhiskerRight (ModuleCat.extendScalarsIsoRestrictScalarsSymmLarge.{u, v} e)
      (ModuleCat.restrictScalars.{max u v} e.toRingHom) ≪≫
    (ModuleCat.restrictScalarsComp'.{max u v} e.toRingHom e.symm.toRingHom
      (e.symm.toRingHom.comp e.toRingHom) rfl).symm ≪≫
    ModuleCat.restrictScalarsId'.{max u v} _ (by ext x; simp)

section Target

variable [HasDerivedCategory.{wS} (ModuleCat.{max u v} S)]

/-- Extension of scalars along an isomorphism of rings, followed by localization, inverts
quasi-isomorphisms. -/
private lemma isInvertedBy_extensionOfScalarsComplex (e : R ≃+* S) :
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ)).IsInvertedBy
      (extensionOfScalarsComplexGeneral.{u, v, u, wS} e.toRingHom) := by
  have : Limits.PreservesFiniteLimits
      (ModuleCat.extendScalars.{u, u, max u v} e.toRingHom) :=
    Limits.preservesFiniteLimits_of_natIso
      (ModuleCat.extendScalarsIsoRestrictScalarsSymmLarge.{u, v} e).symm
  have : Limits.PreservesFiniteColimits
      (ModuleCat.extendScalars.{u, u, max u v} e.toRingHom) :=
    Limits.preservesFiniteColimits_of_natIso
      (ModuleCat.extendScalarsIsoRestrictScalarsSymmLarge.{u, v} e).symm
  intro K L g hg
  have : QuasiIso g := hg
  have h : QuasiIso (((ModuleCat.extendScalars.{u, u, max u v} e.toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).map g) := inferInstance
  exact Localization.inverts DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} S) (ComplexShape.up ℤ)) _ h

/-- Restriction and then extension of scalars along `e`, followed by localization, is the
localization functor. -/
@[no_expose]
def restrictExtensionOfScalarsComplexIso (e : R ≃+* S) :
    (ModuleCat.restrictScalars.{max u v} e.toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙
        extensionOfScalarsComplexGeneral.{u, v, u, wS} e.toRingHom ≅
      DerivedCategory.Q (C := ModuleCat.{max u v} S) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso (restrictExtendScalarsSelfIsoLarge.{u, v} e)
          (ComplexShape.up ℤ) ≪≫
        Functor.mapHomologicalComplexIdIso (ModuleCat.{max u v} S) (ComplexShape.up ℤ))
      DerivedCategory.Q ≪≫
    Functor.leftUnitor _

end Target

section

variable [HasDerivedCategory.{wR} (ModuleCat.{max u v} R)]
  [HasDerivedCategory.{wS} (ModuleCat.{max u v} S)]

/-- For an isomorphism of rings, every complex computes derived extension of scalars. -/
theorem isIso_comparison_of_ringEquiv (e : R ≃+* S) :
    IsIso (totalDerivedExtensionScalars.{u, u, v} e.toRingHom).comparison :=
  Functor.isIso_of_isLeftDerivedFunctor_of_inverts _ _
    (isInvertedBy_extensionOfScalarsComplex.{u, v} e)

/-- Extension of scalars along `e`, followed by localization and derived restriction of scalars, is
the localization functor. -/
@[no_expose]
def extensionOfScalarsComplexRestrictIso (e : R ≃+* S) :
    extensionOfScalarsComplexGeneral.{u, v, u, wS} e.toRingHom ⋙
        (ModuleCat.restrictScalars.{max u v} e.toRingHom).mapDerivedCategory ≅
      DerivedCategory.Q (C := ModuleCat.{max u v} R) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft
      ((ModuleCat.extendScalars.{u, u, max u v} e.toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ))
      (ModuleCat.restrictScalars.{max u v} e.toRingHom).mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso (extendRestrictScalarsSelfIsoLarge.{u, v} e)
          (ComplexShape.up ℤ) ≪≫
        Functor.mapHomologicalComplexIdIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ))
      DerivedCategory.Q ≪≫
    Functor.leftUnitor _

/-- The comparison from the localization functor of `D(R)`, followed by derived extension and
restriction of scalars, to the localization functor. -/
private def extendRestrictCounit (e : R ≃+* S) :
    DerivedCategory.Q ⋙ ((totalDerivedExtensionScalars.{u, u, v} e.toRingHom).functor ⋙
        (ModuleCat.restrictScalars.{max u v} e.toRingHom).mapDerivedCategory) ≅
      DerivedCategory.Q (C := ModuleCat.{max u v} R) :=
  Functor.isoWhiskerRight
      (@asIso _ _ _ _ (totalDerivedExtensionScalars.{u, u, v} e.toRingHom).comparison
        (isIso_comparison_of_ringEquiv.{u, v} e))
      (ModuleCat.restrictScalars.{max u v} e.toRingHom).mapDerivedCategory ≪≫
    extensionOfScalarsComplexRestrictIso.{u, v} e

/-- The comparison from the localization functor of `D(S)`, followed by restriction and derived
extension of scalars, to the localization functor. -/
private def restrictExtendCounit (e : R ≃+* S) :
    DerivedCategory.Q ⋙ ((ModuleCat.restrictScalars.{max u v} e.toRingHom).mapDerivedCategory ⋙
        (totalDerivedExtensionScalars.{u, u, v} e.toRingHom).functor) ≅
      DerivedCategory.Q (C := ModuleCat.{max u v} S) :=
  Functor.isoWhiskerRight
      (ModuleCat.restrictScalars.{max u v} e.toRingHom).mapDerivedCategoryFactors
      (totalDerivedExtensionScalars.{u, u, v} e.toRingHom).functor ≪≫
    Functor.isoWhiskerLeft
      ((ModuleCat.restrictScalars.{max u v} e.toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ))
      (@asIso _ _ _ _ (totalDerivedExtensionScalars.{u, u, v} e.toRingHom).comparison
        (isIso_comparison_of_ringEquiv.{u, v} e)) ≪≫
    restrictExtensionOfScalarsComplexIso.{u, v} e

/-- Derived extension and then restriction of scalars along an isomorphism of rings is the identity
functor. -/
@[no_expose]
def totalDerivedExtendRestrictScalarsSelfIso (e : R ≃+* S) :
    (totalDerivedExtensionScalars.{u, u, v} e.toRingHom).functor ⋙
        (ModuleCat.restrictScalars.{max u v} e.toRingHom).mapDerivedCategory ≅
      𝟭 (DerivedCategory (ModuleCat.{max u v} R)) :=
  have := Functor.isLeftDerivedFunctor_of_inverts
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ)) _
    (extendRestrictCounit.{u, v} e)
  have := Functor.isLeftDerivedFunctor_of_inverts
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ))
    (𝟭 (DerivedCategory (ModuleCat.{max u v} R)))
    (Functor.rightUnitor (DerivedCategory.Q (C := ModuleCat.{max u v} R)))
  Functor.leftDerivedUnique _ _ (extendRestrictCounit.{u, v} e).hom
    (Functor.rightUnitor (DerivedCategory.Q (C := ModuleCat.{max u v} R))).hom
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ))

/-- Restriction and then derived extension of scalars along an isomorphism of rings is the identity
functor. -/
@[no_expose]
def totalDerivedRestrictExtendScalarsSelfIso (e : R ≃+* S) :
    (ModuleCat.restrictScalars.{max u v} e.toRingHom).mapDerivedCategory ⋙
        (totalDerivedExtensionScalars.{u, u, v} e.toRingHom).functor ≅
      𝟭 (DerivedCategory (ModuleCat.{max u v} S)) :=
  have := Functor.isLeftDerivedFunctor_of_inverts
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} S) (ComplexShape.up ℤ)) _
    (restrictExtendCounit.{u, v} e)
  have := Functor.isLeftDerivedFunctor_of_inverts
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} S) (ComplexShape.up ℤ))
    (𝟭 (DerivedCategory (ModuleCat.{max u v} S)))
    (Functor.rightUnitor (DerivedCategory.Q (C := ModuleCat.{max u v} S)))
  Functor.leftDerivedUnique _ _ (restrictExtendCounit.{u, v} e).hom
    (Functor.rightUnitor (DerivedCategory.Q (C := ModuleCat.{max u v} S))).hom
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} S) (ComplexShape.up ℤ))

end

end CochainComplex.DerivedExtensionScalars
