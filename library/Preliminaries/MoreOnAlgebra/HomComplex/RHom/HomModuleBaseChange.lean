/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/RHom/HomModuleBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.ExtComparison
public import Preliminaries.MoreOnAlgebra.ExtendScalars.DerivedHomology
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsHomology

/-!
# Flat base change of the modules of morphisms of the derived category

For a flat `R`-algebra `A`, objects `K`, `M` of `D(R)` and a left derived functor `F` of extension
of scalars: `Hom(F K, F M) ≃ A ⊗ Hom(K, M)` as soon as the base change map of derived Hom is an
isomorphism.

## Main definitions

* `DCAG.DerivedHom.HomModuleBaseChange.homLinearEquivCohomologyDerivedHom`:
  `Hom(K, M) ≃ H⁰(RHom(K, M))`.
* `DCAG.DerivedHom.HomModuleBaseChange.homBaseChangeLinearEquiv`: the base change.

## Main results

* `DCAG.DerivedHom.HomModuleBaseChange.unit_app_Q_comp_map_comparison`: the unit of the derived
  adjunction is `x ↦ 1 ⊗ x` on complexes.

## References

* [Stacks Project, Tag 0A6A](https://stacks.math.columbia.edu/tag/0A6A)
* [Stacks Project, Tag 0E1X](https://stacks.math.columbia.edu/tag/0E1X)
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u

namespace DCAG.DerivedHom.HomModuleBaseChange

attribute [local instance] HasDerivedCategory.standard

/-- Composition with isomorphisms of the source and of the target: `Linear.homCongr` for an
isomorphism `X ≅ X'` of the sources. -/
def homCongrLinearEquiv (R : Type*) [Semiring R] {C : Type*} [Category* C] [Preadditive C]
    [Linear R C] {X X' Y Y' : C} (e : X ≅ X') (f : Y ≅ Y') : (X' ⟶ Y) ≃ₗ[R] (X ⟶ Y') :=
  Linear.homCongr R e.symm f

/-- Composition with an isomorphism of the source. -/
def precompLinearEquiv (R : Type*) [Semiring R] {C : Type*} [Category* C] [Preadditive C]
    [Linear R C] {X Y : C} (e : X ≅ Y) (Z : C) : (Y ⟶ Z) ≃ₗ[R] (X ⟶ Z) :=
  homCongrLinearEquiv R e (Iso.refl Z)

/-- The maps `K ⟶ M` in the derived category are the cohomology of `RHom(K, M)` in degree zero. -/
def homLinearEquivCohomologyDerivedHom (A : Type u) [CommRing A]
    (K M : DerivedCategory (ModuleCat.{u} A)) :
    (K ⟶ M) ≃ₗ[A]
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj
        ((ScalarTransportedInternalHom.hom.{u, u} A).obj
          (Opposite.op K, M)) : Type u) :=
  (ExtComparison.homZeroLinearEquivOverRing.{u, u} A K M).symm.trans
    (((precompLinearEquiv A (ExtComparison.unitIsoSingle.{u, u} A)
            ((ScalarTransportedInternalHom.hom.{u, u} A).obj
              (Opposite.op K, M))).symm.trans
          (DerivedCategory.homologyFromSingleLinearEquiv (ModuleCat.of A (ULift.{u} A))
            ((ScalarTransportedInternalHom.hom.{u, u} A).obj
              (Opposite.op K, M)) 0 A)).trans
      ((ExtComparison.evalUnitEquiv.{u, u} A _).trans
        ULift.moduleEquiv))

section BaseChange

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- The module `A ⊗ N` underlying the extension of scalars of `N`. -/
def extendScalarsObjTensorEquiv (N : ModuleCat.{u} R) :
    ((ModuleCat.extendScalars.{u, u, u} (algebraMap R A)).obj N : Type u) ≃ₗ[A] A ⊗[R] N :=
  let eA : (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A) ≃ₗ[R] A :=
    { AddEquiv.refl A with map_smul' r x := (Algebra.smul_def (R := R) (A := A) r x).symm }
  let t := TensorProduct.congr eA (.refl R N)
  { t.toAddEquiv with
    map_smul' a w := by
      induction w using TensorProduct.inductionOn with
      | tmul b n => rfl
      | add w w' hw hw' =>
        have h := smul_add (A := (ModuleCat.extendScalars.{u, u, u} (algebraMap R A)).obj N) a w w'
        exact (congrArg t h).trans <| (map_add t _ _).trans <|
          (congrArg₂ (· + ·) hw hw').trans <|
            (smul_add a _ _).symm.trans <| congrArg (a • ·) (map_add t _ _).symm }

/-- For a flat `R`-algebra `A` and a left derived functor `F` of extension of scalars, the maps
`F K ⟶ F M` are the base change of the maps `K ⟶ M`, if the base change map of `RHom(K, M)` is an
isomorphism. -/
def homBaseChangeLinearEquiv (hflat : Module.Flat R A)
    (F : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} A))
    (comparison : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{u, u, u} (algebraMap R A)).mapHomologicalComplex
        (.up ℤ) ⋙ DerivedCategory.Q)
    [F.IsLeftDerivedFunctor comparison
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ))]
    (K M : DerivedCategory (ModuleCat.{u} R))
    (hbc : IsIso (ExtensionOfScalars.derivedHomBaseChange.{u, u, u}
      (algebraMap R A) F comparison K M)) :
    (F.obj K ⟶ F.obj M) ≃ₗ[A] TensorProduct R A (K ⟶ M) := by
  have := hbc
  let D := CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{u, u, u}
    (algebraMap R A)
  let Y := (ScalarTransportedInternalHom.hom.{u, u} R).obj (Opposite.op K, M)
  let cmpD : DerivedCategory.Q ⋙ D.functor ⟶
      (ModuleCat.extendScalars.{u, u, u} (algebraMap R A)).mapHomologicalComplex
        (.up ℤ) ⋙ DerivedCategory.Q := D.comparison
  have : D.functor.IsLeftDerivedFunctor cmpD
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ)) := D.isLeftDerived
  let hFD : F ≅ D.functor :=
    Functor.leftDerivedUnique D.functor F comparison cmpD
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ))
  let bc : F.obj Y ≅ (ScalarTransportedInternalHom.hom.{u, u} A).obj
      (Opposite.op (F.obj K), F.obj M) :=
    asIso (ExtensionOfScalars.derivedHomBaseChange.{u, u, u}
      (algebraMap R A) F comparison K M)
  exact (homLinearEquivCohomologyDerivedHom A (F.obj K) (F.obj M)).trans
    ((((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).mapIso bc).symm.toLinearEquiv).trans
      ((((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).mapIso
            (hFD.app Y)).toLinearEquiv).trans
        (((CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsHomologyIso.{u, u, u}
              (algebraMap R A) (RingHom.flat_algebraMap_iff.mpr hflat) Y 0).toLinearEquiv).trans
          ((extendScalarsObjTensorEquiv _).trans
            (LinearEquiv.baseChange R A _ _
              (homLinearEquivCohomologyDerivedHom R K M).symm)))))

/-- On a complex the unit of the derived adjunction is the map `x ↦ 1 ⊗ x` of complexes. -/
theorem unit_app_Q_comp_map_comparison
    (F : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} A))
    (comparison : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{u, u, u} (algebraMap R A)).mapHomologicalComplex
        (.up ℤ) ⋙ DerivedCategory.Q)
    [F.IsLeftDerivedFunctor comparison
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ))]
    (C : CochainComplex (ModuleCat.{u} R) ℤ) :
    (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction.{u, u, u}
            (algebraMap R A) F comparison).unit.app (DerivedCategory.Q.obj C) ≫
        (ModuleCat.restrictScalars.{u, u, u} (algebraMap R A)).mapDerivedCategory.map
          (comparison.app C) =
      DerivedCategory.Q.map
          (((ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R A)).mapHomologicalComplex
            (.up ℤ)).unit.app C) ≫
        (ModuleCat.restrictScalars.{u, u, u} (algebraMap R A)).mapDerivedCategoryFactors.inv.app
          (((ModuleCat.extendScalars.{u, u, u} (algebraMap R A)).mapHomologicalComplex
            (.up ℤ)).obj C) :=
  CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction_unit_app _ F comparison C

end BaseChange

end DCAG.DerivedHom.HomModuleBaseChange
