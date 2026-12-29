/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/RHom/HomModuleBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.ExtendScalars.DerivedHomology
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.HomComplexChangeOfRings
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ModelRestrictScalars
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ProjectionFormula
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.HomComplexAdjunction
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ModelCriterion
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.Invertibility
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.ExtComparison

/-!
# Base change of the Hom modules of the derived category

Let `f : R → A` be a flat homomorphism of commutative rings and let `K`, `M` be objects of the
unbounded derived category `D(R)` of `R`-modules. Derived extension of scalars carries them to
objects of `D(A)`, and the derived-Hom base-change map
`RHom_R(K, M) ⊗ᴸ_R A ⟶ RHom_A(K ⊗ᴸ_R A, M ⊗ᴸ_R A)` of [stacks 0E1X] compares the two derived
Hom objects. When that map is invertible — the content of [stacks 0A6A] — the Hom modules
themselves base change: `Hom_{D(A)}(K ⊗ᴸ_R A, M ⊗ᴸ_R A)` is `A ⊗_R Hom_{D(R)}(K, M)`. Here
derived extension of scalars is any total left derived functor of termwise extension of scalars.

## Main definitions

* `DCAG.DerivedHom.HomModuleBaseChange.homLinearEquivCohomologyDerivedHom`: the
  `A`-linear identification of `Hom_{D(A)}(K, M)` with `H⁰(RHom_A(K, M))`.
* `DCAG.DerivedHom.HomModuleBaseChange.extendScalarsObjTensorEquiv`: the underlying module
  of an extension of scalars is the ordinary tensor product.
* `DCAG.DerivedHom.HomModuleBaseChange.homBaseChangeLinearEquiv`: the `A`-linear
  equivalence `Hom_{D(A)}(K ⊗ᴸ_R A, M ⊗ᴸ_R A) ≃ A ⊗_R Hom_{D(R)}(K, M)` attached to an
  invertible derived-Hom base-change map and a flat ring map.
* `DCAG.DerivedHom.HomModuleBaseChange.homCongrLinearEquiv`: transport of a module of
  morphisms along isomorphisms of its source and target.

## Main results

* `DCAG.DerivedHom.HomModuleBaseChange.unit_app_Q_comp_map_comparison` and
  `DCAG.DerivedHom.HomModuleBaseChange.unit_app_Q_eq`: the unit of the adjunction of
  [stacks 0GMT] at the image of a cochain complex is the termwise unit `c ↦ 1 ⊗ c`, read through
  that comparison.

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

/-- Precomposition with an isomorphism, as an isomorphism of the modules of morphisms into a
fixed object of a linear category. -/
public def precompLinearEquiv (R : Type*) [Semiring R] {C : Type*} [Category C] [Preadditive C]
    [Linear R C] {X Y : C} (e : X ≅ Y) (Z : C) : (Y ⟶ Z) ≃ₗ[R] (X ⟶ Z) where
  toFun g := e.hom ≫ g
  map_add' g h := Preadditive.comp_add _ _ _ e.hom g h
  map_smul' r g := by simp [Linear.comp_smul]
  invFun g := e.inv ≫ g
  left_inv g := by simp
  right_inv g := by simp

/-- Postcomposition with an isomorphism, as an isomorphism of the modules of morphisms out of a
fixed object of a linear category. -/
public def postcompLinearEquiv (R : Type*) [Semiring R] {C : Type*} [Category C] [Preadditive C]
    [Linear R C] (X : C) {Y Z : C} (e : Y ≅ Z) : (X ⟶ Y) ≃ₗ[R] (X ⟶ Z) where
  toFun g := g ≫ e.hom
  map_add' g h := Preadditive.add_comp _ _ _ g h e.hom
  map_smul' r g := by simp [Linear.smul_comp]
  invFun g := g ≫ e.inv
  left_inv g := by simp
  right_inv g := by simp

/-- Transport of morphisms along isomorphisms of the source and of the target, as an isomorphism
of the modules of morphisms of a linear category. -/
public def homCongrLinearEquiv (R : Type*) [Semiring R] {C : Type*} [Category C] [Preadditive C]
    [Linear R C] {X X' Y Y' : C} (e : X ≅ X') (f : Y ≅ Y') : (X' ⟶ Y) ≃ₗ[R] (X ⟶ Y') :=
  (precompLinearEquiv R e Y).trans (postcompLinearEquiv R X f)

/-- **Morphisms in the derived category are the degree-zero cohomology of derived Hom.** For
objects `K` and `M` of `D(A)` the `A`-module `Hom_{D(A)}(K, M)` is `H⁰(RHom_A(K, M))`. -/
public def homLinearEquivCohomologyDerivedHom (A : Type u) [CommRing A]
    (K M : DerivedCategory (ModuleCat.{u} A)) :
    (K ⟶ M) ≃ₗ[A]
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj
        ((DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{u, u} A).obj
          (Opposite.op K, M)) : Type u) :=
  (DCAG.DerivedHom.ExtComparison.homZeroLinearEquivOverRing.{u, u} A K M).symm.trans
    (((precompLinearEquiv A (DCAG.DerivedHom.ExtComparison.unitIsoSingle.{u, u} A)
            ((DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{u, u} A).obj
              (Opposite.op K, M))).symm.trans
          (DerivedCategory.homologyFromSingleLinearEquiv (ModuleCat.of A (ULift.{u} A))
            ((DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{u, u} A).obj
              (Opposite.op K, M)) 0 A)).trans
      ((DCAG.DerivedHom.ExtComparison.evalUnitEquiv.{u, u} A _).trans
        ULift.moduleEquiv))

section BaseChange

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- The underlying `A`-module of an extension of scalars along `algebraMap R A` is the ordinary
tensor product `A ⊗_R N`. -/
public def extendScalarsObjTensorEquiv (N : ModuleCat.{u} R) :
    ((ModuleCat.extendScalars.{u, u, u} (algebraMap R A)).obj N : Type u) ≃ₗ[A]
      TensorProduct R A N := by
  letI : Module A (TensorProduct R
      ((ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A) : Type u)
      (N : Type u)) :=
    inferInstanceAs (Module A
      ((ModuleCat.extendScalars.{u, u, u} (algebraMap R A)).obj N : Type u))
  let eA : ((ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A) : Type u) ≃ₗ[R]
      A :=
    { AddEquiv.refl A with
      map_smul' := fun r x ↦ (Algebra.smul_def (R := R) (A := A) r x).symm }
  let t := TensorProduct.congr eA (LinearEquiv.refl R (N : Type u))
  have key : ∀ (a : A) (w : TensorProduct R
      ((ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A) : Type u)
      (N : Type u)), t (a • w) = a • t w := by
    intro a w
    induction w using TensorProduct.inductionOn with
    | tmul b n => rfl
    | add w w' hw hw' => rw [smul_add, map_add, map_add, smul_add, hw, hw']
  exact { t.toAddEquiv with map_smul' := key }

/-- **The derived-Hom base-change map, read on Hom modules.** Let `A` be a flat `R`-algebra, let
`F` be a total left derived functor of termwise extension of scalars, and let `K`, `M` be
objects of `D(R)` for which the derived-Hom base-change map of [stacks 0E1X] is invertible.
Then the `A`-module of morphisms
`F K ⟶ F M` in `D(A)` is the base change of the `R`-module of morphisms `K ⟶ M` in `D(R)`. -/
public def homBaseChangeLinearEquiv (hflat : Module.Flat R A)
    (F : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} A))
    (comparison : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{u, u, u} (algebraMap R A)).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [F.IsLeftDerivedFunctor comparison
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))]
    (K M : DerivedCategory (ModuleCat.{u} R))
    (hbc : IsIso (DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange.{u, u, u}
      (algebraMap R A) F comparison K M)) :
    (F.obj K ⟶ F.obj M) ≃ₗ[A] TensorProduct R A (K ⟶ M) := by
  haveI := hbc
  let D := CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{u, u, u}
    (algebraMap R A)
  let Y := (DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{u, u} R).obj (Opposite.op K, M)
  let cmpD : DerivedCategory.Q ⋙ D.functor ⟶
      (ModuleCat.extendScalars.{u, u, u} (algebraMap R A)).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q := D.comparison
  haveI : D.functor.IsLeftDerivedFunctor cmpD
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) := D.isLeftDerived
  let hFD : F ≅ D.functor :=
    Functor.leftDerivedUnique D.functor F comparison cmpD
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
  let bc : F.obj Y ≅ (DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{u, u} A).obj
      (Opposite.op (F.obj K), F.obj M) :=
    asIso (DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange.{u, u, u}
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

/-- **The unit of the derived change-of-rings adjunction is the termwise unit.** On the image of
a cochain complex `C`, the unit of the adjunction of [stacks 0GMT], followed by restriction of
scalars applied to the comparison with the termwise extension, is the termwise unit
`c ↦ 1 ⊗ c`. -/
public theorem unit_app_Q_comp_map_comparison
    (F : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} A))
    (comparison : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{u, u, u} (algebraMap R A)).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [F.IsLeftDerivedFunctor comparison
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))]
    (C : CochainComplex (ModuleCat.{u} R) ℤ) :
    (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction.{u, u, u}
            (algebraMap R A) F comparison).unit.app (DerivedCategory.Q.obj C) ≫
        (ModuleCat.restrictScalars.{u, u, u} (algebraMap R A)).mapDerivedCategory.map
          (comparison.app C) =
      DerivedCategory.Q.map
          (((ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R A)).mapHomologicalComplex
            (ComplexShape.up ℤ)).unit.app C) ≫
        (ModuleCat.restrictScalars.{u, u, u} (algebraMap R A)).mapDerivedCategoryFactors.inv.app
          (((ModuleCat.extendScalars.{u, u, u} (algebraMap R A)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj C) := by
  have : (ModuleCat.restrictScalars.{u, u, u} (algebraMap R A)).mapDerivedCategory.IsRightAdjoint :=
    (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction.{u, u, u}
      (algebraMap R A) F comparison).isRightAdjoint
  exact Adjunction.derivedη_fac_app
    ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R A)).mapHomologicalComplex
      (ComplexShape.up ℤ))
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) comparison
    (ModuleCat.restrictScalars.{u, u, u} (algebraMap R A)).mapDerivedCategoryFactors.inv C

end BaseChange

end DCAG.DerivedHom.HomModuleBaseChange

end
