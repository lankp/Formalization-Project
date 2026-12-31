/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Tor.Products

import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.CechFormula.Flatness
import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowNaturalTransformations
import Preliminaries.DerivedCategories.DerivedCategory.Ext.BoundedBelowSplitting
import Preliminaries.MoreOnAlgebra.KunnethTopDegree
import SchemeTheory.Varieties.Varieties.KunnethDegreeZeroNaturality

/-!
# Products with flat modules on the cohomology of a derived tensor product

Let `R` be a commutative ring and `A`, `B` objects of `D(R)`.  The product of
[Stacks, Tag 068G] is a map `Hⁿ(A) ⊗ H⁰(B) → Hⁿ(A ⊗ᴸ B)`.

## Main results

* `RingTheory.TorProducts.cohomologyTensorProduct_naturality_right`: it is natural in `B`.
* `RingTheory.TorProducts.surjective_cohomologyTensorProduct_single_of_flat`: it is surjective if
  `B` is a flat module in degree zero.
* `RingTheory.TorProducts.exists_hom_single_apply_eq`: if `B` has no cohomology in positive degrees,
  then a homomorphism from `H⁰(B)` to a module `F` comes from a morphism from `B` to `F` in degree
  zero.

## References

* [Stacks Project, Tag 068G](https://stacks.math.columbia.edu/tag/068G)
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  MonoidalCategory TensorProduct DerivedCategory CochainComplex.DerivedTensor
  RingTheory.TorIndependence
open DCAG.TorAmplitudeTriangle (DerivedCat)

universe u

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

namespace RingTheory.TorProducts

variable {R : Type u} [CommRing R]

/-- The product is natural in the second factor. -/
theorem cohomologyTensorProduct_naturality_right (A : DerivedCat R) {B B' : DerivedCat R}
    (q : B ⟶ B') (n : ℤ) (t : ((homologyFunctor (ModuleCat R) n).obj A ⊗
      (homologyFunctor (ModuleCat R) 0).obj B : ModuleCat.{u} R)) :
    (homologyFunctor (ModuleCat R) (n + 0)).map
        (((canonicalDerivedTensorProductFunctor R).obj A).map q)
      ((cohomologyTensorProduct A B n 0).map t) =
    (cohomologyTensorProduct A B' n 0).map
      (((homologyFunctor (ModuleCat R) 0).map q).hom.lTensor _ t) := by
  have hnat := cohomologyTensorProduct_naturality (𝟙 A) q n 0
  have hid : ((canonicalDerivedTensorProductFunctor R).map (𝟙 A)).app B = 𝟙 _ :=
    NatTrans.congr_app ((canonicalDerivedTensorProductFunctor R).map_id A) B
  have hid' : (homologyFunctor (ModuleCat R) n).map (𝟙 A) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
  rw [hid, Category.id_comp, hid'] at hnat
  exact (congrArg (fun φ ↦ φ.hom t) hnat).symm

/-- An object without cohomology in positive degrees maps to a module in degree zero, by an
isomorphism in cohomology in degree zero. -/
private theorem exists_hom_single_isIso_homologyMap (B : DerivedCat R) [B.IsLE 0] :
    ∃ (N : ModuleCat.{u} R) (f : B ⟶ (singleFunctor (ModuleCat R) 0).obj N),
      IsIso ((homologyFunctor (ModuleCat R) 0).map f) := by
  have : ((TStructure.t.truncGE 0).obj B).IsLE 0 :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncGE 0).obj B) 0)
  obtain ⟨N, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE ((TStructure.t.truncGE 0).obj B) 0
  have : IsIso ((homologyFunctor (ModuleCat R) 0).map ((TStructure.t.truncGEπ 0).app B)) :=
    isIso_homologyMap_mor₂_of_isLE₁ _ (TStructure.t.triangleLTGE_distinguished 0 B) 0 (-1)
      (TStructure.t.isLE_truncLT_obj B 0 (-1) (by lia)) (by lia)
  refine ⟨N, (TStructure.t.truncGEπ 0).app B ≫ e.hom, ?_⟩
  rw [Functor.map_comp]
  infer_instance

/-- If `F` is flat and `Hⁿ(A) = 0`, then `Hⁿ(A ⊗ᴸ F) = 0`. -/
theorem isZero_homology_derivedTensor_single_of_flat (A : DerivedCat R) (F : ModuleCat.{u} R)
    [Module.Flat R F] (n : ℤ) (hA : IsZero ((homologyFunctor (ModuleCat R) n).obj A)) :
    IsZero ((homologyFunctor (ModuleCat R) n).obj
      (((canonicalDerivedTensorProductFunctor R).obj A).obj
        ((singleFunctor (ModuleCat R) 0).obj F))) := by
  refine IsZero.of_iso ?_ ((homologyFunctor (ModuleCat R) n).mapIso
    (derivedTensorProductCommIso A _) ≪≫
      DCAG.LocalCohomology.CechFormula.flatTensorHomologyIso.{u, u}
      (canonicalDerivedTensorProduct R).toGeneral F A n)
  exact Functor.map_isZero (tensorLeft F) hA

/-- For a flat module `F` in degree zero, the product `Hⁿ(A) ⊗ F → Hⁿ(A ⊗ᴸ F)` is surjective. -/
theorem surjective_cohomologyTensorProduct_single_of_flat (A : DerivedCat R) (F : ModuleCat.{u} R)
    [Module.Flat R F] (n : ℤ) :
    Function.Surjective (cohomologyTensorProduct A
      ((singleFunctor (ModuleCat R) 0).obj F) n 0).map := by
  let S := (singleFunctor (ModuleCat R) 0).obj F
  let T := (canonicalDerivedTensorProductFunctor R).flip.obj S
  let Δ := (TStructure.t.triangleLEGT n).obj A
  have hΔ : T.mapTriangle.obj Δ ∈ distTriang _ :=
    T.map_distinguished _ (TStructure.t.triangleLEGT_distinguished n A)
  have : IsIso (cohomologyTensorProduct ((TStructure.t.truncLE n).obj A) S n 0).map :=
    CochainComplex.Kunneth.isIso_cohomologyTensorProduct_map_top _ _ _ _
  have h0 : IsZero ((homologyFunctor (ModuleCat R) (n + 0)).obj
      (T.obj ((TStructure.t.truncGT n).obj A))) :=
    isZero_homology_derivedTensor_single_of_flat _ F _ (isZero_of_isGE _ (n + 1) _ (by lia))
  have : Epi ((homologyFunctor (ModuleCat R) (n + 0)).map
      (T.map ((TStructure.t.truncLEι n).app A))) :=
    (HomologySequence.epi_homologyMap_mor₁_iff _ hΔ (n + 0)).mpr (h0.eq_of_tgt _ _)
  intro x
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp this x
  obtain ⟨s, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp
    ‹IsIso (cohomologyTensorProduct ((TStructure.t.truncLE n).obj A) S n 0).map›).2 y
  refine ⟨((homologyFunctor (ModuleCat R) n).map ((TStructure.t.truncLEι n).app A) ⊗ₘ
    (homologyFunctor (ModuleCat R) 0).map (𝟙 S)) s, ?_⟩
  have hnat := cohomologyTensorProduct_naturality ((TStructure.t.truncLEι n).app A) (𝟙 S) n 0
  have hid : ((canonicalDerivedTensorProductFunctor R).obj A).map (𝟙 S) = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  exact congrArg (fun φ ↦ φ.hom s) (hnat.trans (congrArg (fun φ ↦ _ ≫
    (homologyFunctor (ModuleCat R) (n + 0)).map φ)
      ((congrArg (_ ≫ ·) hid).trans (Category.comp_id _))))

/-- Let `B` have no cohomology in positive degrees.  Every linear map `H⁰(B) → F` is induced by a
morphism from `B` to `F` in degree zero. -/
theorem exists_hom_single_apply_eq (B : DerivedCat R) [B.IsLE 0] (F : ModuleCat.{u} R)
    (φ : (homologyFunctor (ModuleCat R) 0).obj B ⟶ F) :
    ∃ q : B ⟶ (singleFunctor (ModuleCat R) 0).obj F, (homologyFunctor (ModuleCat R) 0).map q ≫
      ((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) 0).app F).hom = φ := by
  obtain ⟨N, f, hf⟩ := exists_hom_single_isIso_homologyMap B
  let σ := singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) 0
  let g : N ⟶ F := σ.inv.app N ≫ inv ((homologyFunctor (ModuleCat R) 0).map f) ≫ φ
  refine ⟨f ≫ (singleFunctor (ModuleCat R) 0).map g, ?_⟩
  have h : (homologyFunctor (ModuleCat R) 0).map ((singleFunctor (ModuleCat R) 0).map g) ≫
      σ.hom.app F = σ.hom.app N ≫ g := σ.hom.naturality g
  rw [Functor.map_comp, Category.assoc]
  refine (congrArg _ h).trans ?_
  have h' : σ.hom.app N ≫ σ.inv.app N = 𝟙 _ := σ.hom_inv_id_app N
  simp only [g]
  rw [reassoc_of% h', IsIso.hom_inv_id_assoc]

end RingTheory.TorProducts
