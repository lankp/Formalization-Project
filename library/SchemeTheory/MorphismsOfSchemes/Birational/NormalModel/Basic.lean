/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Preliminaries.CommutativeAlgebra.Blowup.Affine
public import Preliminaries.CommutativeAlgebra.Support.Finite
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.SheavesOfModules.StalkTensor
public import SchemeTheory.ChowHomologyAndChernClasses.DominantMorphisms
public import SchemeTheory.ChowHomologyAndChernClasses.GenericFibre
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PullbackStalk
public import SchemeTheory.ChowHomologyAndChernClasses.SchemeTheoreticImage
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.EffectiveCartier.Codimension
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.Divisors.ReesAlgebra.AffineCharts
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.Birational.Dominant
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericResidueField
public import SchemeTheory.MorphismsOfSchemes.Birational.IntegralSchemes
public import SchemeTheory.MorphismsOfSchemes.Birational.NormalModel.Defs
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Equidimensional
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.Varieties.Defs.Fibre
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Morphisms of normal models

A morphism of models of a scheme `X` is proper.  If `X` is integral, then it is birational, and it
is the only one between the two models.  A normal integral scheme is a model of itself.

## Main definitions

* `AlgebraicGeometry.NormalModel.self`: a normal integral scheme as a model of itself.

## Main results

* `AlgebraicGeometry.NormalModel.isBirational_scheme`: a morphism of models is birational.
* `AlgebraicGeometry.NormalModel.subsingleton_hom`: there is at most one morphism between two
  models.
* `AlgebraicGeometry.NormalModel.IsBirationalTransform.symm`: being a birational transform is a
  symmetric relation.
* `AlgebraicGeometry.NormalModel.localSubring_injective`: over a separated integral scheme, a point
  of a model is determined by its local ring in the function field.
* `AlgebraicGeometry.NormalModel.IsBirationalTransform.unique'`: a prime divisor has at most one
  birational transform on another model.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definitions 10.3
  and 10.7, Remark 10.4 (1) and Lemma 10.9 (1).

## Tags

normal model, birational morphism, birational transform
-/

@[expose] public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry.NormalModel

variable {X : Scheme.{u}}

/-- The structure morphism of a model is birational. -/
theorem isBirational (V : NormalModel X) : IsBirational V.ρ := V.property.2.2.2

@[reassoc]
theorem Hom.scheme_ρ {V' V : NormalModel X} (ψ : V' ⟶ V) : Hom.scheme ψ ≫ V.ρ = V'.ρ :=
  Over.w ψ.hom

/-- **Remark 10.4 (1)** (`subsec:klt-models-conventions-unique`), the second claim: a morphism of
models is proper.

Source statement: "Such a morphism is proper because $V^\prime$ is proper and $V$ is separated over
$X$." -/
@[paper Lan26m "subsec:klt-models-conventions-unique" "(proper)"]
instance instIsProperScheme {V' V : NormalModel X} (ψ : V' ⟶ V) : IsProper (Hom.scheme ψ) := by
  have : IsProper (Hom.scheme ψ ≫ V.ρ) := by
    rw [Hom.scheme_ρ]
    infer_instance
  exact .of_comp _ V.ρ

@[simp]
theorem coe_center (V : NormalModel X) (y : V.scheme) : (V.center y : Set X) = closure {V.ρ y} :=
  rfl

variable (X) in
theorem isNormalModel_id [IsNormal X] [IsIntegral X] : isNormalModel X (Over.mk (𝟙 X)) :=
  ⟨‹_›, ‹_›, inferInstanceAs (IsProper (𝟙 X)), DCAG.Chow.isBirational_id X⟩

variable (X) in
/-- `X` is a model of itself if it is normal and integral. -/
def self [IsNormal X] [IsIntegral X] : NormalModel X := ⟨Over.mk (𝟙 X), isNormalModel_id X⟩

section Integral

variable [IsIntegral X]

/-- **Remark 10.4 (1)** (`subsec:klt-models-conventions-unique`), the third claim: a morphism of
models is birational.

Source statement: "By [Lemma 8.4 (3)], it is birational." -/
@[paper Lan26m "subsec:klt-models-conventions-unique" "(birational)"]
theorem isBirational_scheme {V' V : NormalModel X} (ψ : V' ⟶ V) : IsBirational (Hom.scheme ψ) :=
  isBirational_of_comp_of_isIntegral _ V.ρ (by rw [Hom.scheme_ρ]; exact V'.isBirational)
    V.isBirational

/-- A morphism of models is dominant. -/
instance {V' V : NormalModel X} (ψ : V' ⟶ V) : IsDominant (Hom.scheme ψ) :=
  (isBirational_scheme ψ).isDominant

/-- **Remark 10.4 (1)** (`subsec:klt-models-conventions-unique`): there is at most one morphism
between two models.

Source statement: "There exists at most one morphism between two models." -/
@[paper Lan26m "subsec:klt-models-conventions-unique"]
theorem subsingleton_hom (V' V : NormalModel X) : Subsingleton (V' ⟶ V) := by
  refine ⟨fun ψ φ ↦ ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)⟩
  let ξ := genericPoint V.scheme
  have : IsIso (V.ρ.stalkMap ξ) := V.isBirational.2 ξ (by simp [ξ, genericPoints_eq_singleton])
  have : Mono (V.scheme.fromSpecStalk ξ ≫ V.ρ) := by
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk]
    infer_instance
  have key (χ : V' ⟶ V) : ∃ g, V'.scheme.fromSpecStalk (genericPoint V'.scheme) ≫ Hom.scheme χ =
      g ≫ V.scheme.fromSpecStalk ξ := by
    have e : Hom.scheme χ (genericPoint V'.scheme) = ξ :=
      ((tfae_isDominant_of_isIntegral (Hom.scheme χ)).out 1 2).1
        (isBirational_scheme χ).isDominant
    rw [← e]
    exact ⟨_, (Scheme.SpecMap_stalkMap_fromSpecStalk _).symm⟩
  obtain ⟨g, hg⟩ := key ψ
  obtain ⟨g', hg'⟩ := key φ
  have h : Hom.scheme ψ ≫ V.ρ = Hom.scheme φ ≫ V.ρ := by rw [Hom.scheme_ρ, Hom.scheme_ρ]
  have : IsDominant (V'.scheme.fromSpecStalk (genericPoint V'.scheme)) :=
    ⟨dense_iff_closure_eq.2 (Set.univ_subset_iff.1 ((genericPoint_spec V'.scheme).symm.subset.trans
      (closure_mono (Set.singleton_subset_iff.2 ⟨_, V'.scheme.fromSpecStalk_closedPoint⟩))))⟩
  have hgg : g = g' := by
    rw [← cancel_mono (V.scheme.fromSpecStalk ξ ≫ V.ρ), ← reassoc_of% hg, h, reassoc_of% hg']
  exact ext_of_isDominant_of_isSeparated V.ρ h (V'.scheme.fromSpecStalk (genericPoint V'.scheme))
    (hg.trans (hgg ▸ hg'.symm))

/-- Being a birational transform is a symmetric relation. -/
theorem IsBirationalTransform.symm {V V' : NormalModel X} {y : V.scheme} {y' : V'.scheme}
    (h : IsBirationalTransform y y') : IsBirationalTransform y' y :=
  ⟨h.coheight_eq_one', h.coheight_eq_one, h.localSubring_eq.symm⟩

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (1), the first claim: two points of a model with
the same local ring in the function field of `X` are equal.

Source statement: "Two prime divisors of $V$ with the same local ring in $K$ are equal."

The points need not have codimension one, and `X` is any separated integral scheme. -/
@[paper Lan26m "lem:klt-models-transforms-unique" "(local rings)"]
theorem localSubring_injective [X.IsSeparated] (V : NormalModel X) :
    Function.Injective V.localSubring :=
  Scheme.Hom.localSubring_injective V.isBirational

/-- A prime divisor is the birational transform of at most one prime divisor of `V`. -/
theorem IsBirationalTransform.unique [X.IsSeparated] {V V' : NormalModel X} {y z : V.scheme}
    {y' : V'.scheme} (hy : IsBirationalTransform y y') (hz : IsBirationalTransform z y') : y = z :=
  V.localSubring_injective (hy.localSubring_eq.trans hz.localSubring_eq.symm)

/-- A prime divisor has at most one birational transform on `V'`. -/
theorem IsBirationalTransform.unique' [X.IsSeparated] {V V' : NormalModel X} {y : V.scheme}
    {y' z' : V'.scheme} (hy : IsBirationalTransform y y') (hz : IsBirationalTransform y z') :
    y' = z' :=
  hy.symm.unique hz.symm

end Integral

end AlgebraicGeometry.NormalModel
