/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.TopDegreeBaseChange.TopSingleProjection
public import Preliminaries.HomologicalAlgebra.ProjectiveResolution.Augmentation
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.HypersurfaceTriangle

/-!
# The augmentation $\mathcal T_{R/A} \to R$

Let `A → R` be a surjection of commutative `k`-algebras, given as an extension
`P : Algebra.Extension k R`.  The object $\mathcal T_{R/A}$ is computed by the two-sided bar
resolution of `A` tensored with `R ⊗[k] R`.  This file identifies the morphism
$\mathcal T_{R/A} \to R$ of `D(R ⊗[k] R)` that induces the isomorphism $H^0(\mathcal T_{R/A})
\cong R$ with the augmentation of that complex.

## Main definitions

* `DCAG.CompleteIntersection.barAugmentationComplex`: the augmentation of the tensored bar
  complex, as a morphism of complexes to `R` in degree zero.

## Main results

* `DCAG.CompleteIntersection.hypersurfaceTriangle_mor₂`: the second morphism of the
  triangle of a hypersurface is the augmentation.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3, Lemma 4.5.
-/

@[expose] public section

open CategoryTheory Pretriangulated

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open ModuleCat DerivedCategory

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)
  [Module.Projective k P.Ring]

/-- The augmentation of the two-sided bar resolution of `A` tensored with `R ⊗[k] R`, as a morphism
of complexes to the diagonal bimodule `R` in degree zero. -/
def barAugmentationComplex :
    ((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (diagonalBarResolution k P.Ring).cochainComplex ⟶
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (diagonalModule k R) :=
  (diagonalBarResolution k P.Ring).mapAugmentation (extendScalars.{u, u, u} (extensionTensorMap P))
    (extendScalarsDiagonalModuleHom P)

/-- In degree zero, `barAugmentationComplex` is the extension of scalars of the augmentation of the
bar resolution of `A`, followed by the morphism to `R`. -/
lemma barAugmentationComplex_f_zero : (barAugmentationComplex P).f 0 =
    (extendScalars.{u, u, u} (extensionTensorMap P)).map
        (((diagonalBarResolution k P.Ring).cochainComplexXIso 0 0).hom ≫
          (diagonalBarResolution k P.Ring).π.f 0) ≫
      extendScalarsDiagonalModuleHom P ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (diagonalModule k R)).inv :=
  (diagonalBarResolution k P.Ring).mapAugmentation_f_zero _ _

/-- The augmentation $\mathcal T_{R/A} \to R$ in `D(R ⊗[k] R)`. -/
def diagonalBaseChangeAugmentation : diagonalBaseChange P ⟶ diagonal k R :=
  (diagonalBaseChangeIsoBarComplex P).hom ≫ Q.map (barAugmentationComplex P)

/-- The augmentation $\mathcal T_{R/A} \to R$ is the augmentation of the bar complex computing
$\mathcal T_{R/A}$. -/
lemma diagonalBaseChangeAugmentation_eq : diagonalBaseChangeAugmentation P =
    (diagonalBaseChangeIsoBarComplex P).hom ≫ Q.map (barAugmentationComplex P) :=
  rfl

/-- The diagram chase in the proof of `homologyFunctor_map_diagonalBaseChangeAugmentation`. -/
private lemma homology_augmentation_diagram {𝒟 : Type*} [Category* 𝒟] {A B B' C C' D E G T : 𝒟}
    (a : A ⟶ B) (q : B ⟶ B') (f : B' ⟶ C') (s : C' ⟶ T) (f' : B ⟶ C) (h : C ⟶ C') (i : C ⟶ D)
    (x : D ⟶ E) (z : E ⟶ G) (e : G ⟶ T) (w₁ : q ≫ f = f' ≫ h) (w₂ : h ≫ s = i ≫ x ≫ z ≫ e) :
    (a ≫ q) ≫ f ≫ s = (a ≫ f' ≫ i ≫ x) ≫ z ≫ e := by
  simp only [Category.assoc, reassoc_of% w₁, w₂]

/-- The augmentation $\mathcal T_{R/A} \to R$ induces the isomorphism
$H^0(\mathcal T_{R/A}) \cong R$. -/
lemma homologyFunctor_map_diagonalBaseChangeAugmentation :
    (homologyFunctor _ 0).map (diagonalBaseChangeAugmentation P) ≫
        (singleFunctorCompHomologyFunctorIso _ 0).hom.app (diagonalModule k R) =
      (diagonalBaseChangeHomologyZeroIso P).hom := by
  have h₁ := homologyFunctorFactors_hom_naturality (barAugmentationComplex P) 0
  have h₂ := (diagonalBarResolution k P.Ring).homologyMap_mapAugmentation
    (extendScalars.{u, u, u} (extensionTensorMap P)) (extendScalarsDiagonalModuleHom P)
  rw [diagonalBaseChangeHomologyZeroIso_hom, diagonalBaseChangeHomologyIsoBarComplex_hom,
    DCAG.TopSingleProjection.singleFunctorCompHomologyFunctorIso_hom_app]
  exact (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans
    (homology_augmentation_diagram _ _ _ _ _ _ _ _ _ _ h₁ h₂)

variable [Module.Projective k R] [(diagonalBaseChange P).IsGE (-1)] (ν : P.Cotangent ≃ₗ[R] R)

/-- The second morphism $\mathcal T_{R/A} \to R$ of the triangle of a hypersurface is the
augmentation of the tensored bar complex. -/
lemma hypersurfaceTriangle_mor₂ :
    (hypersurfaceTriangle P ν).mor₂ = diagonalBaseChangeAugmentation P := by
  let m : diagonalBaseChange P ⟶ (singleFunctor _ 0).obj (diagonalModule k R) :=
    (hypersurfaceTriangle P ν).mor₂
  have h : (homologyFunctor _ 0).map m ≫
      (singleFunctorCompHomologyFunctorIso _ 0).hom.app (diagonalModule k R) =
        (diagonalBaseChangeHomologyZeroIso P).hom :=
    homologyFunctor_map_hypersurfaceTriangle_mor₂ P ν
  let a : diagonalBaseChange P ⟶ (singleFunctor _ 0).obj (diagonalModule k R) :=
    diagonalBaseChangeAugmentation P
  have e : m = a := hom_ext_of_homologyFunctor_map 0 ((cancel_mono _).1
    (h.trans (homologyFunctor_map_diagonalBaseChangeAugmentation P).symm))
  exact e

end DCAG.CompleteIntersection
