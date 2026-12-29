/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/RHom/ScalarTransportReconciliation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Localization.EquivalenceAdjunction
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.HomComplexChangeOfRings
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ModelRestrictScalars
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ProjectionFormula
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.HomComplexAdjunction
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ModelCriterion
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.Invertibility

/-!
# The two `ULift` conjugations of derived internal Hom are one conjugation

Derived internal Hom at a module universe independent of the ring's is obtained in two ways, by
conjugating the fixed-universe construction `DCAG.DerivedHom.derivedHomAdjunction` along a
restriction-of-scalars equivalence for the canonical isomorphism `ULift.{v} R ≃+* R`:

* `DCAG.DerivedHom.derivedScalarEquivalence R :
  D(ModuleCat (ULift.{v} R)) ≌ D(ModuleCat R)` is the derived form of
  `DCAG.DerivedHom.uliftModuleEquivalence`, which is
  `ModuleCat.restrictScalarsEquivalenceOfRingEquiv` of `ULift.ringEquiv.symm`. Transporting the
  tensor-Hom bundle along it gives `DCAG.DerivedHom.derivedHomAdjunctionOverRing`, the
  bundle of [stacks 0A63].
* `DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence R :
  D(ModuleCat R) ≌ D(ModuleCat (ULift.{v} R))` is built from `ULift.ringEquiv`. Conjugating the
  internal-Hom bifunctor along it gives `DCAG.DerivedHom.ScalarTransportedInternalHom.hom`, the
  bifunctor with which [stacks 0E1W] and [stacks 0E1X] are stated.

The two equivalences have interchanged functors and inverses definitionally, so the two
internal-Hom bifunctors are equal. Their adjunctions are also identified: the adjunction of the
first is the adjunction of the opposite of the second.

## Main results

* `DCAG.DerivedHom.ScalarTransportedInternalHom.derivedScalarEquivalence_toAdjunction_eq_symm`:
  the adjunction of the equivalence of [stacks 0A63] is the adjunction of the opposite of the
  equivalence of [stacks 0E1W]. Hence `derivedScalarEquivalence_counit_app` and
  `derivedScalarEquivalence_symm_counit_app`: the two counits of the one are the inverse unit and
  the counit of the other.
* `DCAG.DerivedHom.ScalarTransportedInternalHom.derivedScalarEquivalence_counit_app_Q` and
  `derivedScalarEquivalence_symm_counit_app_Q`: both counits at a localized complex, in terms of
  the components of `CategoryTheory.Functor.mapDerivedCategoryFactors` and the localization of
  the counit, resp. the inverse unit, of the equivalence of complexes.

## References

* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
* [Stacks Project, Tag 0E1X](https://stacks.math.columbia.edu/tag/0E1X)
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace DCAG.DerivedHom.ScalarTransportedInternalHom

open DCAG.DerivedHom

attribute [local instance] HasDerivedCategory.standard

variable (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{max u v} R)]

/-- `DCAG.DerivedHom.ScalarTransportedInternalHom.hom_eq` at an object. -/
theorem hom_obj (L M : DerivedCategory (ModuleCat.{max u v} R)) :
    (hom.{u, v, w} R).obj (Opposite.op L, M) =
      (derivedHomAdjunctionOverRing.{u, v, w} R).hom.obj (Opposite.op L, M) :=
  rfl

section Adjunctions

/-- The equivalence of complexes that both scalar equivalences localize: the one induced by
`DCAG.DerivedHom.uliftModuleEquivalence`, that is by restriction of scalars along
`ULift.ringEquiv.symm`. -/
noncomputable abbrev uliftComplexEquivalence :=
  (uliftModuleEquivalence.{u, max u v, v} R).mapHomologicalComplex (ComplexShape.up ℤ)

/-- `DCAG.DerivedHom.derivedScalarEquivalence` is the localization of the adjunction of
`DCAG.DerivedHom.ScalarTransportedInternalHom.uliftComplexEquivalence`, along the two
components of `CategoryTheory.Functor.mapDerivedCategoryFactors`. -/
theorem derivedScalarEquivalence_toAdjunction_eq :
    (derivedScalarEquivalence.{u, v, w} R).toAdjunction =
      _root_.DCAG.Localization.adjunctionOfSquares (uliftComplexEquivalence.{u, v} R)
        DerivedCategory.Q
        (HomologicalComplex.quasiIso (ModuleCat.{max u v} (ULift.{v} R)) (ComplexShape.up ℤ))
        DerivedCategory.Q
        (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ))
        (uliftModuleEquivalence.{u, max u v, v} R).functor.mapDerivedCategory
        (uliftModuleEquivalence.{u, max u v, v} R).inverse.mapDerivedCategory
        (uliftModuleEquivalence.{u, max u v, v} R).functor.mapDerivedCategoryFactors
        (uliftModuleEquivalence.{u, max u v, v} R).inverse.mapDerivedCategoryFactors :=
  _root_.DCAG.Localization.equivalence_toAdjunction _ _ _ _ _ _ _ _ _ _

/-- `DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence` is the localization of the
adjunction of the *opposite* of
`DCAG.DerivedHom.ScalarTransportedInternalHom.uliftComplexEquivalence`, along the two
components of `CategoryTheory.Functor.mapDerivedCategoryFactors` interchanged. -/
theorem scalarEquivalence_toAdjunction_eq :
    (scalarEquivalence.{u, v, w} R).toAdjunction =
      _root_.DCAG.Localization.adjunctionOfSquares (uliftComplexEquivalence.{u, v} R).symm
        DerivedCategory.Q
        (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ))
        DerivedCategory.Q
        (HomologicalComplex.quasiIso (ModuleCat.{max u v} (ULift.{v} R)) (ComplexShape.up ℤ))
        (uliftModuleEquivalence.{u, max u v, v} R).inverse.mapDerivedCategory
        (uliftModuleEquivalence.{u, max u v, v} R).functor.mapDerivedCategory
        (uliftModuleEquivalence.{u, max u v, v} R).inverse.mapDerivedCategoryFactors
        (uliftModuleEquivalence.{u, max u v, v} R).functor.mapDerivedCategoryFactors :=
  _root_.DCAG.Localization.equivalence_toAdjunction (uliftComplexEquivalence.{u, v} R).symm
    _ _ _ _ _ _ _ _ _

/-- The adjunction of `DCAG.DerivedHom.derivedScalarEquivalence`, the equivalence along
which the tensor-Hom bundle of [stacks 0A63] is conjugated, is the adjunction of the opposite of
`DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence`, the equivalence with which
[stacks 0E1W] is stated. -/
theorem derivedScalarEquivalence_toAdjunction_eq_symm :
    (derivedScalarEquivalence.{u, v, w} R).toAdjunction =
      (scalarEquivalence.{u, v, w} R).symm.toAdjunction := by
  have key := _root_.DCAG.Localization.adjunctionOfSquares_unit_comp_symm_counit
    (uliftComplexEquivalence.{u, v} R)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} (ULift.{v} R)) (ComplexShape.up ℤ))
    DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ))
    (uliftModuleEquivalence.{u, max u v, v} R).functor.mapDerivedCategory
    (uliftModuleEquivalence.{u, max u v, v} R).inverse.mapDerivedCategory
    (uliftModuleEquivalence.{u, max u v, v} R).functor.mapDerivedCategoryFactors
    (uliftModuleEquivalence.{u, max u v, v} R).inverse.mapDerivedCategoryFactors
  rw [← congrArg Adjunction.unit (derivedScalarEquivalence_toAdjunction_eq.{u, v, w} R),
    ← congrArg Adjunction.counit (scalarEquivalence_toAdjunction_eq.{u, v, w} R)] at key
  exact Adjunction.ext ((Iso.comp_hom_eq_id (scalarEquivalence.{u, v, w} R).counitIso).1 key)

/-- The counit of the scalar equivalence of [stacks 0A63] is the inverse unit of the scalar
equivalence of [stacks 0E1W]. -/
theorem derivedScalarEquivalence_counit_app (M : DerivedCategory (ModuleCat.{max u v} R)) :
    (derivedScalarEquivalence.{u, v, w} R).toAdjunction.counit.app M =
      (scalarEquivalence.{u, v, w} R).unitIso.inv.app M :=
  congrFun (congrArg NatTrans.app
    (congrArg Adjunction.counit
      (derivedScalarEquivalence_toAdjunction_eq_symm.{u, v, w} R))) M

/-- The unit isomorphism of [stacks 0A63]'s scalar equivalence is the inverse counit isomorphism
of [stacks 0E1W]'s. -/
theorem derivedScalarEquivalence_unitIso :
    (derivedScalarEquivalence.{u, v, w} R).unitIso =
      (scalarEquivalence.{u, v, w} R).counitIso.symm :=
  Iso.ext (congrArg Adjunction.unit
    (derivedScalarEquivalence_toAdjunction_eq_symm.{u, v, w} R))

/-- The counit of the opposite of the scalar equivalence of [stacks 0A63] is the counit of the
scalar equivalence of [stacks 0E1W]. -/
theorem derivedScalarEquivalence_symm_counit_app
    (Z : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))) :
    (derivedScalarEquivalence.{u, v, w} R).symm.toAdjunction.counit.app Z =
      (scalarEquivalence.{u, v, w} R).counitIso.hom.app Z :=
  congrFun (congrArg NatTrans.app
    (congrArg Iso.inv (derivedScalarEquivalence_unitIso.{u, v, w} R))) Z

/-- At a localized complex, the counit of the scalar equivalence of [stacks 0A63] is the
composite of the two components of `CategoryTheory.Functor.mapDerivedCategoryFactors` and the
localization of the counit of the equivalence of complexes. -/
theorem derivedScalarEquivalence_counit_app_Q
    (Y : CochainComplex (ModuleCat.{max u v} R) ℤ) :
    (derivedScalarEquivalence.{u, v, w} R).toAdjunction.counit.app
        (DerivedCategory.Q.obj Y) =
      (uliftModuleEquivalence.{u, max u v, v} R).functor.mapDerivedCategory.map
          ((uliftModuleEquivalence.{u, max u v,
            v} R).inverse.mapDerivedCategoryFactors.hom.app Y) ≫
        (uliftModuleEquivalence.{u, max u v, v} R).functor.mapDerivedCategoryFactors.hom.app
            ((uliftComplexEquivalence.{u, v} R).inverse.obj Y) ≫
          DerivedCategory.Q.map ((uliftComplexEquivalence.{u, v} R).counitIso.hom.app Y) := by
  rw [derivedScalarEquivalence_toAdjunction_eq.{u, v, w} R]
  exact _root_.DCAG.Localization.adjunctionOfSquares_counit_app _ _ _ _ _ _ _ _ _ Y

/-- At a localized complex, the counit of the opposite of the scalar equivalence of
[stacks 0A63] is the composite of the two components of
`CategoryTheory.Functor.mapDerivedCategoryFactors`, in the other order, and the localization of
the inverse unit of the equivalence of complexes. -/
theorem derivedScalarEquivalence_symm_counit_app_Q
    (X : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ) :
    (derivedScalarEquivalence.{u, v, w} R).symm.toAdjunction.counit.app
        (DerivedCategory.Q.obj X) =
      (uliftModuleEquivalence.{u, max u v, v} R).inverse.mapDerivedCategory.map
          ((uliftModuleEquivalence.{u, max u v,
            v} R).functor.mapDerivedCategoryFactors.hom.app X) ≫
        (uliftModuleEquivalence.{u, max u v, v} R).inverse.mapDerivedCategoryFactors.hom.app
            ((uliftComplexEquivalence.{u, v} R).functor.obj X) ≫
          DerivedCategory.Q.map ((uliftComplexEquivalence.{u, v} R).unitIso.inv.app X) := by
  rw [derivedScalarEquivalence_symm_counit_app.{u, v, w} R,
    show (scalarEquivalence.{u, v, w} R).counitIso.hom =
      (scalarEquivalence.{u, v, w} R).toAdjunction.counit from rfl,
    scalarEquivalence_toAdjunction_eq.{u, v, w} R]
  exact _root_.DCAG.Localization.adjunctionOfSquares_counit_app _ _ _ _ _ _ _ _ _ X

end Adjunctions

end DCAG.DerivedHom.ScalarTransportedInternalHom

end
