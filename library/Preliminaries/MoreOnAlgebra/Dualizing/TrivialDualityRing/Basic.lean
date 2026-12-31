/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/TrivialDualityRing/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.MoreOnAlgebra.HomComplex.Basic
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom
public import Preliminaries.MoreOnAlgebra.KInjective.ChangeOfRings

/-!
# Derived coextension of scalars as a derived functor

Let `f : A → B` be a homomorphism of commutative rings. The coextension of scalars `Hom_A(B, -)` has
a right derived functor `RHom(B, -) : D(A) ⥤ D(B)`. Its cohomology is `Ext_A(B, -)`.

## Main definitions

* `Dualizing.coextendScalarsToDerivedCategory`: the coextension of scalars of complexes, with values
  in the derived category.
* `Dualizing.coextendSingleUnit`: the map `Hom_A(B, M) → H^q(RHom(B, M[-q]))`.
* `Dualizing.HomologyExtComparison`: a natural isomorphism of the cohomology of `RHom(B, -)` with
  the groups `Ext_A(B, -)`, with its value on the unit.

## Main results

* `Dualizing.restrictScalars_mapDerivedCategory_isLeftAdjoint`: the restriction of scalars on
  derived categories is a left adjoint.

## Implementation notes

The derived functors are given by their universal properties, for all models of the derived
categories.

## References

* [Stacks Project, Tag 0A71](https://stacks.math.columbia.edu/tag/0A71)
-/

@[expose] public section

open CategoryTheory

universe u v wA wB

namespace Dualizing

noncomputable section

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{wA} (ModuleCat.{max v u} A)]
  [HasDerivedCategory.{wB} (ModuleCat.{max v u} B)]

/-- The coextension of scalars on the homotopy category, with values in the derived category. It is
an abbreviation, since it is a composite of functors of Mathlib. -/
abbrev coextendScalarsToDerivedCategory (f : A →+* B) :
    HomotopyCategory (ModuleCat.{max v u} A) (.up ℤ) ⥤
      DerivedCategory (ModuleCat.{max v u} B) :=
  (ModuleCat.coextendScalars.{u, u, max v u} f).mapHomotopyCategory (.up ℤ) ⋙
    DerivedCategory.Qh

/-- The coextension of scalars has a pointwise right derived functor. -/
instance coextendScalarsToDerivedCategory_hasPointwiseRightDerivedFunctor (f : A →+* B) :
    (coextendScalarsToDerivedCategory.{u, v, wB} f).HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{max v u} A) (.up ℤ)) := by
  have := ModuleCat.enoughInjectives A
  exact (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
      max v u, wB, max v u, max (u + 1) (v + 1), max (u + 1) (v + 1),
      max (u + 1) (v + 1)}
    (coextendScalarsToDerivedCategory.{u, v, wB} f) (fun K ↦ by
      obtain ⟨I, g, hg, hI⟩ := CochainComplex.exists_quasiIso_isKInjective K
      exact ⟨I, g, hI, hg⟩)).1

variable (f : A →+* B)
  (RF : DerivedCategory (ModuleCat.{max v u} A) ⥤
    DerivedCategory (ModuleCat.{max v u} B))
  (α : coextendScalarsToDerivedCategory f ⟶ DerivedCategory.Qh ⋙ RF)

/-- The map `Hom_A(B, M) → H^q(RHom(B, M[-q]))` given by the unit of the derived functor. -/
def coextendSingleUnit (M : ModuleCat.{max v u} A) (q : ℤ) :
    (ModuleCat.coextendScalars.{u, u, max v u} f).obj M ⟶
      (DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) q).obj
        (RF.obj ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) q).obj M)) := by
  let F := ModuleCat.coextendScalars.{u, u, max v u} f
  let S := (CochainComplex.singleFunctor (ModuleCat.{max v u} A) q).obj M
  let T := (HomotopyCategory.quotient _ _).obj S
  let e := (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) q).app M
  exact (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) q (F.obj M)).inv ≫
    (HomologicalComplex.homologyFunctor _ _ q).map e.inv ≫
    (DerivedCategory.homologyFunctorFactors _ q).inv.app _ ≫
    (DerivedCategory.homologyFunctor _ q).map
      ((DerivedCategory.quotientCompQhIso _).inv.app _ ≫
        DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors (.up ℤ)).inv.app S)) ≫
    (DerivedCategory.homologyFunctor _ q).map (α.app T) ≫
    (DerivedCategory.homologyFunctor _ q).map
      (RF.map ((DerivedCategory.quotientCompQhIso _).hom.app S))

/-- A natural isomorphism of `H^q(RHom(B, K))` with `Ext^q_A(B, K)` that takes the image of the
identity of `B` to the class of the given morphism. -/
structure HomologyExtComparison where
  /-- The isomorphism on an object and in a degree. -/
  linearEquiv (K : DerivedCategory (ModuleCat.{max v u} A)) (q : ℤ) :
    ((ModuleCat.restrictScalars f).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) q).obj (RF.obj K)) :
        Type (max v u)) ≃ₗ[A]
      DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
          ((ModuleCat.restrictScalars f).obj (ModuleCat.of B (ULift.{v} B)))) K q
  /-- The isomorphism is natural in the object. -/
  naturality {K L : DerivedCategory (ModuleCat.{max v u} A)} (g : K ⟶ L) (q : ℤ)
      (x : (DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) q).obj (RF.obj K)) :
    linearEquiv L q
        (((DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) q).map (RF.map g)) x) =
      linearEquiv K q x ≫ (shiftFunctor _ q).map g
  /-- The value on the image of the identity of `B` under a morphism from `B[-q]`. -/
  unit_app (K : DerivedCategory (ModuleCat.{max v u} A)) (q : ℤ)
      (g : (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) q).obj
        ((ModuleCat.restrictScalars f).obj (ModuleCat.of B (ULift.{v} B))) ⟶ K) :
    linearEquiv K q
        (((DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) q).map (RF.map g))
          ((coextendSingleUnit f RF α _ q)
            (((ModuleCat.restrictCoextendScalarsAdj.{v, u, u} f).unit.app
              (ModuleCat.of B (ULift.{v} B))) (ULift.up 1)))) =
      (((DerivedCategory.singleFunctors (ModuleCat.{max v u} A)).shiftIso q 0 q
        (by simp)).inv.app _) ≫ (shiftFunctor _ q).map g

/-- The restriction of scalars on derived categories is a left adjoint, for all models of the
derived categories. -/
theorem restrictScalars_mapDerivedCategory_isLeftAdjoint :
    (ModuleCat.restrictScalars.{max v u} f).mapDerivedCategory.IsLeftAdjoint :=
  let W := HomotopyCategory.quasiIso (ModuleCat.{max v u} A) (.up ℤ)
  let F := coextendScalarsToDerivedCategory.{u, v, wB} f
  (restrictScalarsDerivedAdjunction.{u, v} f (F.totalRightDerived DerivedCategory.Qh W)
    (F.totalRightDerivedUnit DerivedCategory.Qh W)).isLeftAdjoint

end

section

attribute [local instance] HasDerivedCategory.standard

variable {A B : Type u} [CommRing A] [CommRing B]

/-- The functor `derivedHom` is a right derived functor of the coextension of scalars. -/
instance derivedHom_isRightDerivedFunctor (f : A →+* B) :
    (derivedHom.{u, v} f).IsRightDerivedFunctor
      ((coextendScalarsToDerivedCategory f).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso (ModuleCat.{max v u} A) (.up ℤ)))
      (HomotopyCategory.quasiIso (ModuleCat.{max v u} A) (.up ℤ)) := by
  dsimp [derivedHom]
  infer_instance

end

end Dualizing
