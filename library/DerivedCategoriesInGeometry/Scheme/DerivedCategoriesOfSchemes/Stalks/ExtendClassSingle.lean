/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductWithGenerator
public import Preliminaries.CohomologyOfSheaves.DerivedCategory.ExactFunctorSingleHomology

/-!
# Derived extension of scalars of a module in degree zero

Let `f : R → A` be a homomorphism of commutative rings and `N` an `R`-module.  The derived
extension of scalars of `N`, placed in degree zero, maps to `A ⊗_R N`, placed in degree zero.  This
file shows that this map sends the class `n ⊗ 1` to the class of `1 ⊗ n`.

## Main definitions

* `RingTheory.TorProducts.singleClass`: the class in `H⁰(N[0])` of an element of `N`.
* `RingTheory.TorProducts.extensionToSingle`: the map `N[0] ⊗ᴸ_R A ⟶ (A ⊗_R N)[0]`.

## Main results

* `RingTheory.TorProducts.map_extensionToSingle_extendClass`: the value on the class `n ⊗ 1`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 06XS.

## Tags

derived tensor product, extension of scalars
-/

@[expose] public noncomputable section

open CategoryTheory DerivedCategory TensorProduct CochainComplex.DerivedExtensionScalars
open RingTheory.TorIndependence (totalDerivedExtensionScalarsAdjunction)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace RingTheory.TorProducts

/-- The class in `H⁰(N[0])` of an element of a module `N`. -/
def singleClass {R : Type u} [CommRing R] (N : ModuleCat.{u} R) :
    N ≃ₗ[R] (homologyFunctor (ModuleCat.{u} R) 0).obj ((singleFunctor (ModuleCat.{u} R) 0).obj N) :=
  ((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) 0).app N).symm.toLinearEquiv

/-- The class of an element is natural in the module. -/
theorem map_singleClass {R : Type u} [CommRing R] {N N' : ModuleCat.{u} R} (g : N ⟶ N') (n : N) :
    (homologyFunctor (ModuleCat.{u} R) 0).map ((singleFunctor (ModuleCat.{u} R) 0).map g)
      (singleClass N n) = singleClass N' (g n) :=
  congr($((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) 0).inv.naturality g) n).symm

/-- The class of an element of the value of an exact functor `F` between module categories at `M`:
the cohomology of `F(M[0])` is `F(H⁰(M[0]))`. -/
theorem map_mapDerivedCategorySingleFunctor_inv_singleClass {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {R : Type u} [CommRing R] (F : C ⥤ ModuleCat.{u} R) [F.Additive]
    [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F] (M : C) (m : F.obj M) :
    (homologyFunctor (ModuleCat.{u} R) 0).map ((F.mapDerivedCategorySingleFunctor 0).inv.app M)
        (singleClass (F.obj M) m) =
      (F.mapDerivedCategoryHomologyFunctorIso 0).inv.app _
        (F.map ((singleFunctorCompHomologyFunctorIso C 0).inv.app M) m) := by
  have h := DCAG.ExactFunctorSingleHomology.homologyMap_mapDerivedCategorySingleFunctor F 0 M
  rw [F.mapDerivedCategoryHomologyIso_eq_mapDerivedCategoryHomologyFunctorIso] at h
  have h' : (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) 0).inv.app (F.obj M) ≫
      (homologyFunctor (ModuleCat.{u} R) 0).map
        ((F.mapDerivedCategorySingleFunctor 0).inv.app M) =
      F.map ((singleFunctorCompHomologyFunctorIso C 0).inv.app M) ≫
        (F.mapDerivedCategoryHomologyFunctorIso 0).inv.app _ := by
    let a := (homologyFunctor (ModuleCat.{u} R) 0).mapIso
      ((F.mapDerivedCategorySingleFunctor 0).app M)
    let b := (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) 0).app (F.obj M)
    let c := (F.mapDerivedCategoryHomologyFunctorIso 0).app ((singleFunctor C 0).obj M)
    let d := F.mapIso ((singleFunctorCompHomologyFunctorIso C 0).app M)
    exact congrArg Iso.inv (Iso.ext h : a ≪≫ b = c ≪≫ d)
  exact congr($h' m)

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)

/-- The map from the derived extension of scalars of a module `N` to `A ⊗_R N`, both placed in
degree zero. -/
def extensionToSingle (N : ModuleCat.{u} R) :
    (totalDerivedExtensionScalars.{u, u, u} f).functor.obj
        ((singleFunctor (ModuleCat.{u} R) 0).obj N) ⟶
      (singleFunctor (ModuleCat.{u} A) 0).obj ((ModuleCat.extendScalars.{u, u, u} f).obj N) :=
  (totalDerivedExtensionScalars.{u, u, u} f).comparison.app
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N) ≫
    Q.map ((HomologicalComplex.singleMapHomologicalComplex (ModuleCat.extendScalars.{u, u, u} f)
      (ComplexShape.up ℤ) 0).hom.app N)

/-- The unit of extension and restriction of scalars of a complex in one degree. -/
theorem unit_comp_singleMapHomologicalComplex [(ModuleCat.extendScalars.{u, u, u} f).Additive]
    (N : ModuleCat.{u} R) :
    (Adjunction.mapHomologicalComplex (F := ModuleCat.extendScalars.{u, u, u} f)
        (G := ModuleCat.restrictScalars.{u, u, u} f)
        (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f) (ComplexShape.up ℤ)).unit.app
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N) ≫
      ((ModuleCat.restrictScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex (ModuleCat.extendScalars.{u, u, u} f)
          (ComplexShape.up ℤ) 0).hom.app N) =
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map
        ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).unit.app N) ≫
      (HomologicalComplex.singleMapHomologicalComplex (ModuleCat.restrictScalars.{u, u, u} f)
        (ComplexShape.up ℤ) 0).inv.app _ := by
  refine HomologicalComplex.from_single_hom_ext ?_
  have h := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).unit.naturality
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).hom
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    HomologicalComplex.single_map_f_self, Functor.map_comp, Category.assoc]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _))

/-- The map `N[0] ⊗ᴸ_R A ⟶ (A ⊗_R N)[0]` is adjoint to the map `N → A ⊗_R N`. -/
theorem homEquiv_extensionToSingle (N : ModuleCat.{u} R) :
    (totalDerivedExtensionScalarsAdjunction f).homEquiv _ _ (extensionToSingle f N) =
      (singleFunctor (ModuleCat.{u} R) 0).map
          ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).unit.app N) ≫
        ((ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategorySingleFunctor 0).inv.app _ := by
  have := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).left_adjoint_additive
  let r := ModuleCat.restrictScalars.{u, u, u} f
  let X := (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj N
  let s := (HomologicalComplex.singleMapHomologicalComplex (ModuleCat.extendScalars.{u, u, u} f)
    (ComplexShape.up ℤ) 0).hom.app N
  let α : Q ⋙ (totalDerivedExtensionScalars.{u, u, u} f).functor ⟶
      (ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q :=
    (totalDerivedExtensionScalars.{u, u, u} f).comparison
  have : (totalDerivedExtensionScalars.{u, u, u} f).functor.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) :=
    (totalDerivedExtensionScalars.{u, u, u} f).isLeftDerived
  have h₁ := derivedExtensionScalarsAdjunction_unit_app.{u, u, u} f
    (totalDerivedExtensionScalars.{u, u, u} f).functor α X
  have h₂ := r.mapDerivedCategoryFactors.inv.naturality s
  have h₃ := congrArg (Q (C := ModuleCat.{u} R)).map (unit_comp_singleMapHomologicalComplex f N)
  rw [Functor.map_comp, Functor.map_comp] at h₃
  have h₄ : ((r.mapDerivedCategorySingleFunctor 0).inv.app
      ((ModuleCat.extendScalars.{u, u, u} f).obj N)) = Q.map
        ((HomologicalComplex.singleMapHomologicalComplex r (ComplexShape.up ℤ) 0).inv.app _) ≫
          r.mapDerivedCategoryFactors.inv.app _ := by
    simp [Functor.mapDerivedCategorySingleFunctor, singleFunctorIsoCompQ]
  rw [Adjunction.homEquiv_unit, h₄]
  refine (congrArg (_ ≫ ·) (r.mapDerivedCategory.map_comp (α.app X) (Q.map s))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂.symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans (Category.assoc _ _ _))

/-- The map `N[0] ⊗ᴸ_R A ⟶ (A ⊗_R N)[0]` sends the class `n ⊗ 1` to the class of `1 ⊗ n`. -/
theorem map_extensionToSingle_extendClass (N : ModuleCat.{u} R) (n : N) :
    (homologyFunctor (ModuleCat.{u} A) 0).map (extensionToSingle f N)
        (extendClass f _ 0 (singleClass N n)) =
      singleClass ((ModuleCat.extendScalars.{u, u, u} f).obj N)
        ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).unit.app N n) := by
  let r := ModuleCat.restrictScalars.{u, u, u} f
  let EN := (ModuleCat.extendScalars.{u, u, u} f).obj N
  let η := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).unit.app N
  rw [map_extendClass, homEquiv_extensionToSingle, Functor.map_comp]
  have h₁ := congr((homologyFunctor (ModuleCat.{u} R) 0).map
    ((r.mapDerivedCategorySingleFunctor 0).inv.app EN) $(map_singleClass η n))
  have h₂ := map_mapDerivedCategorySingleFunctor_inv_singleClass r EN (η n)
  exact (congrArg _ (h₁.trans h₂)).trans
    congr($((r.mapDerivedCategoryHomologyFunctorIso 0).inv_hom_id_app _) _)

end RingTheory.TorProducts
