/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductWithGenerator.Defs
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductWithGenerator
import Mathlib.CategoryTheory.Adjunction.Mates
import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomologyNaturality

/-!
# Classes in a composite of derived extensions of scalars

Let `f : R → A` and `g : A → B` be homomorphisms of commutative rings.  Derived extension of scalars
along `g ∘ f` is the composite of those along `f` and `g`, by an isomorphism that sends the class
`x ⊗ 1` to `(x ⊗ 1) ⊗ 1`.

## Main definitions

* `RingTheory.TorProducts.derivedExtensionScalarsCompIso`: this isomorphism.

## Main results

* `RingTheory.TorProducts.homologyMap_derivedExtensionScalarsCompIso_extendClass`: its value on
  `x ⊗ 1`.

## Tags

derived category, extension of scalars, cohomology
-/

public section

open CategoryTheory DerivedCategory CochainComplex.DerivedTensor
  CochainComplex.DerivedExtensionScalars
open RingTheory.TorIndependence (totalDerivedExtensionScalarsAdjunction)
open DCAG.TorAmplitudeTriangle (DerivedCat)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace RingTheory.TorProducts

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]

/-- The composite of the restrictions of scalars of the derived categories. -/
private noncomputable def restrictScalarsCompHom {f : R →+* A} {g : A →+* B} {h : R →+* B}
    (hh : h = g.comp f) :
    (ModuleCat.restrictScalars.{u, u, u} g).mapDerivedCategory ⋙
      (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategory ⟶
        (ModuleCat.restrictScalars.{u, u, u} h).mapDerivedCategory :=
  (Functor.mapDerivedCategoryCompIso _ _).hom ≫
    (ModuleCat.restrictScalarsComp'.{u} f g h hh).inv.mapDerivedCategory

private theorem homologyMap_restrictScalarsCompHom {f : R →+* A} {g : A →+* B} {h : R →+* B}
    (hh : h = g.comp f) (Z : DerivedCat B) (n : ℤ)
    (z : (homologyFunctor (ModuleCat.{u} R) n).obj
      (((ModuleCat.restrictScalars.{u, u, u} g).mapDerivedCategory ⋙
        (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategory).obj Z)) :
    ((ModuleCat.restrictScalars.{u, u, u} h).mapDerivedCategoryHomologyFunctorIso n).hom.app Z
        ((homologyFunctor (ModuleCat.{u} R) n).map ((restrictScalarsCompHom hh).app Z) z) =
      ((ModuleCat.restrictScalars.{u, u, u} g).mapDerivedCategoryHomologyFunctorIso n).hom.app Z
        (((ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategoryHomologyFunctorIso n).hom.app _
          z) := by
  let rf := ModuleCat.restrictScalars.{u, u, u} f
  let rg := ModuleCat.restrictScalars.{u, u, u} g
  let H := homologyFunctor (ModuleCat.{u} R) n
  have h₁ := NatTrans.homologyMap_mapDerivedCategory_app
    (ModuleCat.restrictScalarsComp'.{u} f g h hh).inv n Z
  have h₂ := Functor.homologyMap_mapDerivedCategoryCompIso_hom_app rg rf n Z
  let r := (ModuleCat.restrictScalars.{u, u, u} h).mapDerivedCategoryHomologyFunctorIso n
  refine (congr(r.hom.app Z $(congr($(H.map_comp _ _) z)))).trans ?_
  refine (congr($h₁ (H.map ((Functor.mapDerivedCategoryCompIso rg rf).hom.app Z) z))).trans ?_
  exact congr((ModuleCat.restrictScalarsComp'.{u} f g h hh).inv.app _ ($h₂ z))

private theorem isIso_restrictScalarsCompHom {f : R →+* A} {g : A →+* B} {h : R →+* B}
    (hh : h = g.comp f) : IsIso (restrictScalarsCompHom hh) := by
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun Z ↦ (DerivedCategory.isIso_iff _ _).mpr fun n ↦ ?_
  let r := (ModuleCat.restrictScalars.{u, u, u} h).mapDerivedCategoryHomologyFunctorIso n
  let rf := (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategoryHomologyFunctorIso n
  let rg := (ModuleCat.restrictScalars.{u, u, u} g).mapDerivedCategoryHomologyFunctorIso n
  have hb {F G : ModuleCat.{u} R} (φ : F ≅ G) : Function.Bijective φ.hom :=
    ConcreteCategory.bijective_of_isIso _
  refine (ConcreteCategory.isIso_iff_bijective _).mpr
    ((Function.Bijective.of_comp_iff' (hb (r.app Z)) _).mp ?_)
  have h₁ : (r.hom.app Z ∘ (homologyFunctor (ModuleCat.{u} R) n).map
      ((restrictScalarsCompHom hh).app Z)) = rg.hom.app Z ∘ rf.hom.app _ :=
    funext (homologyMap_restrictScalarsCompHom hh Z n)
  exact h₁ ▸ (ConcreteCategory.bijective_of_isIso (rg.hom.app Z)).comp (hb (rf.app _))

/-- Derived extension of scalars along `h = g ∘ f` is the composite of those along `f` and `g`. -/
noncomputable def derivedExtensionScalarsCompIso {f : R →+* A} {g : A →+* B} {h : R →+* B}
    (hh : h = g.comp f) :
    (totalDerivedExtensionScalars.{u, u, u} h).functor ≅
      (totalDerivedExtensionScalars.{u, u, u} f).functor ⋙
        (totalDerivedExtensionScalars.{u, u, u} g).functor :=
  have := isIso_restrictScalarsCompHom hh
  (conjugateIsoEquiv ((totalDerivedExtensionScalarsAdjunction f).comp
    (totalDerivedExtensionScalarsAdjunction g)) (totalDerivedExtensionScalarsAdjunction h)).symm
      (asIso (restrictScalarsCompHom hh))

/-- The isomorphism sends `x ⊗ 1` to `(x ⊗ 1) ⊗ 1`. -/
theorem homologyMap_derivedExtensionScalarsCompIso_extendClass {f : R →+* A} {g : A →+* B}
    {h : R →+* B} (hh : h = g.comp f) (X : DerivedCat R) (n : ℤ)
    (x : (homologyFunctor (ModuleCat.{u} R) n).obj X) :
    (homologyFunctor (ModuleCat.{u} B) n).map ((derivedExtensionScalarsCompIso hh).hom.app X)
      (extendClass h X n x) = extendClass g _ n (extendClass f X n x) := by
  let adj := (totalDerivedExtensionScalarsAdjunction f).comp
    (totalDerivedExtensionScalarsAdjunction g)
  let adj' := totalDerivedExtensionScalarsAdjunction h
  have hι : adj'.homEquiv _ _ ((derivedExtensionScalarsCompIso hh).hom.app X) =
      adj.unit.app X ≫ (restrictScalarsCompHom hh).app _ := by
    rw [Adjunction.homEquiv_unit]
    exact (unit_conjugateEquiv_symm adj adj' _ X).symm
  let H := homologyFunctor (ModuleCat.{u} R) n
  let rf := (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategoryHomologyFunctorIso n
  let rg := (ModuleCat.restrictScalars.{u, u, u} g).mapDerivedCategoryHomologyFunctorIso n
  let r := (ModuleCat.restrictScalars.{u, u, u} h).mapDerivedCategoryHomologyFunctorIso n
  rw [map_extendClass, hι]
  refine (congr(r.hom.app _ $(congr($(H.map_comp _ _) x)))).trans ?_
  refine (homologyMap_restrictScalarsCompHom hh _ n _).trans ?_
  let adjg := totalDerivedExtensionScalarsAdjunction g
  let X' := (totalDerivedExtensionScalars.{u, u, u} f).functor.obj X
  have h₁ : H.map (adj.unit.app X) =
      H.map ((totalDerivedExtensionScalarsAdjunction f).unit.app X) ≫ H.map
        ((ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategory.map (adjg.unit.app X')) := by
    rw [← Functor.map_comp]
    simp [adj, adjg, X']
  refine (congr(rg.hom.app _ (rf.hom.app _ ($h₁ x)))).trans ?_
  exact congr(rg.hom.app _ ($(rf.hom.naturality (adjg.unit.app X')) _))

end RingTheory.TorProducts
