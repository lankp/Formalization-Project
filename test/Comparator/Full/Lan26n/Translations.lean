/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import TriangulatedCategories.Defs
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OverField.DualizingComplex.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OverField.DualizingComplex.GorensteinLocus.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GenericStalkComparison.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GenericStalkComparison.InducedStalkEquiv.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GraphStalk.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GraphStalk.Equiv.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.KernelFibres.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.PointLocus.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.SwapKernel.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TransformOfPoint.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TranslationFamily.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TranslationTransform.Defs
import SchemeTheory.Schemes.GraphSection.Defs
import Preliminaries.Categories.Monoidal.Cartesian.Translation.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.KernelBifunctors.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedStructureSheaf.Defs
import SchemeTheory.Varieties.FunctionField.AffineChart.Defs
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LocallyConstantShift.Defs
import SchemeTheory.Schemes.Modules.GenericSheaf.Defs
import SchemeTheory.Schemes.Modules.GenericSheaf.Subsheaf.Defs
import SchemeTheory.Schemes.Modules.StalkImage.Defs
import SchemeTheory.GroupoidSchemes.ProductOfPoints.Defs
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.StalkProduct.Defs
import SchemeTheory.Varieties.BirationalForms.Defs
import SchemeTheory.Varieties.BirationalForms.Pushforward.Defs
import SchemeTheory.Varieties.CanonicalForms.Defs
import SchemeTheory.Varieties.FormGerm.Defs
import SchemeTheory.Varieties.RegularForms.Defs
import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.EvalOne.Defs
import Preliminaries.CommutativeAlgebra.Kaehler.IntegralForms.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeAdjointKernel.Defs
import SchemeTheory.ToricSchemes.BaseChange.Defs
import SchemeTheory.ToricSchemes.Fans.Defs
import SchemeTheory.ToricSchemes.EquivariantTransfer.Defs
import SchemeTheory.ToricSchemes.FieldDescent.Defs
import SchemeTheory.ToricSchemes.RayGenerator.Defs
import SchemeTheory.ToricSchemes.StableOpen.Defs
import SchemeTheory.ToricSchemes.StableOpen.ModObj.Defs
import SchemeTheory.ToricSchemes.StableOpen.Smul.Defs
import SchemeTheory.ToricSchemes.TorusForm.Character.Defs
import SchemeTheory.ToricSchemes.TorusForm.Defs
import SchemeTheory.ToricSchemes.Variety.Defs
import SchemeTheory.AlgebraicAndFormalGeometry.DerivedCompletionRinged.Basic
import SchemeTheory.PropertiesOfSchemes.RestrictStalkDepth
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.EquivariantLocus
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.ToricPartner
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TranslationFamily
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TranslationTransform
import SchemeTheory.GroupoidSchemes.SmoothGroupVariety
import SchemeTheory.ToricSchemes.StableOpen

/-!
# The comparator for [Lan26n]: translations and stable open subschemes

The statements of `preprints/Full/Lan26n.lean` on translations and stable open subschemes, proved
from the tagged theorems. This is a part of the solution module
`Comparator.Full.Lan26n`.

## References

* [Lan26n] P. Lank, *Arithmetic toricness is a Fourier–Mukai invariant*.
-/

namespace Lan26n

universe u

section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
    DCAG.Toric

section

variable {k : Type u} [Field k] {T Z : Over (Spec (.of k))} [GrpObj T] [ModObj T Z]

/-- **Definition 5.11 (stable)**, by `Toric.isStable_iff_le`. -/
theorem definition_5_11_stable {W : Z.left.Opens} :
    IsStable T W ↔ (snd T Z).left ⁻¹ᵁ W ≤ (ModObj.smul (M := T) (X := Z)).left ⁻¹ᵁ W :=
  DCAG.Toric.isStable_iff_le

/-- **Definition 5.11 (equivariant)**, by `Toric.IsStable.isModHom_iff`. -/
theorem definition_5_11_equivariant {Y : Over (Spec (.of k))} [ModObj T Y] {W : Z.left.Opens}
    (h : IsStable T W) (g : overOpen W ⟶ Y) :
    (letI := h.modObj; IsModHom T g) ↔ h.smul ≫ g = T ◁ g ≫ ModObj.smul (M := T) (X := Y) :=
  DCAG.Toric.IsStable.isModHom_iff h g

end

end

section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
    DCAG.CategoricalPreliminaries AlgebraicGeometry.Scheme.Modules DCAG.FieldKernels
attribute [local instance 100000] HasDerivedCategory.standard
open DCAG.FieldKernels.IsPartnerKernel

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k)) {G : Over (Spec (.of k))} [GrpObj G] [ModObj G (Over.mk f₁)]
variable [AlgebraicGeometry.IsNoetherian Y₁]
  [AlgebraicGeometry.IsNoetherian Y₂]
variable {f₁ f₂} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE

/-- **Notation 5.12 (equivalence)**, by
    `FieldKernels.IsPartnerKernel.isEquivalenceOn_translationTransform`. -/
theorem not_group_equivalence (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    IsEquivalenceOn (boundedCoherentDerived Y₂) (boundedCoherentDerived Y₂)
      (translationTransform f₁ f₂ E l) :=
  DCAG.FieldKernels.IsPartnerKernel.isEquivalenceOn_translationTransform hE l

theorem not_group_unit :
    Nonempty ((boundedCoherentDerived Y₂).ι ⋙
        translationTransform f₁ f₂ E (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G) ≅
      (boundedCoherentDerived Y₂).ι) :=
  DCAG.FieldKernels.IsPartnerKernel.nonempty_translationTransform_one_iso G hE

/-- **Notation 5.12 (products)**, by
    `FieldKernels.IsPartnerKernel.nonempty_translationTransform_mul_iso`. -/
theorem not_group_products (l l' : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    Nonempty ((boundedCoherentDerived Y₂).ι ⋙ translationTransform f₁ f₂ E (l * l') ≅
      (boundedCoherentDerived Y₂).ι ⋙ translationTransform f₁ f₂ E l' ⋙
        translationTransform f₁ f₂ E l) :=
  DCAG.FieldKernels.IsPartnerKernel.nonempty_translationTransform_mul_iso hE l l'

end

end

section

open CategoryTheory MonoidalCategory AlgebraicGeometry

/-- **Notation 5.12 (the group)**, by `AlgebraicGeometry.isVariety_of_smooth_of_grpObj`. -/
theorem not_group_group {k : Type u} [Field k] (G : Over (Spec (.of k))) [GrpObj G]
    [Smooth G.hom] [QuasiCompact G.hom] [ConnectedSpace G.left] : IsVariety k G.hom :=
  AlgebraicGeometry.isVariety_of_smooth_of_grpObj G

end

section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
    AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Over DCAG.CompleteIntersection
    DCAG.FieldKernels
attribute [local instance 100000] HasDerivedCategory.standard

section

variable {k : Type u} [Field k]
variable {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k)) [IsProper f₁] [IsProper f₂]
  (E : DerivedCategory (pullback f₁ f₂).Modules)
  [IsNoetherian Y₁] [IsNoetherian Y₂] [IsNoetherian (pullback f₁ f₂)]
  (G : Over (Spec (.of k))) [GrpObj G] [ModObj G (Over.mk f₁)]

/-- **Lemma 5.13**, by `FieldKernels.exists_iso_translationTransform_skyscraperObj`. -/
theorem lem_family_of_kernels [IsAlgClosed k] [Smooth G.hom]
    [QuasiCompact G.hom] (hE : IsPartnerKernel f₁ f₂ E) :
    ∃ A : DerivedCategory (pullback (G ⊗ Over.mk f₂).hom f₂).Modules,
      boundedCoherentDerived _ A ∧
      ∀ (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk f₂),
        Nonempty ((Scheme.Modules.derivedPullback (pointInclusion (lift l y) f₂)).obj A ≅
          (translationTransform f₁ f₂ E l).obj (skyscraperObj Y₂ (imagePoint y))) :=
  DCAG.FieldKernels.exists_iso_translationTransform_skyscraperObj f₁ f₂ E G hE

end

end

section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
    AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Over DCAG.Toric
    DCAG.CompleteIntersection DCAG.FieldKernels
attribute [local instance 100000] HasDerivedCategory.standard

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules}
  {G : Over (Spec (.of k))} [GrpObj G] [ModObj G (Over.mk f₁)]
variable [AlgebraicGeometry.IsNoetherian Y₁] [AlgebraicGeometry.IsNoetherian Y₂]

theorem prop_action [IsAlgClosed k] [Smooth G.hom] [QuasiCompact G.hom]
    [ConnectedSpace G.left] [IsReduced Y₂] (hE : IsPartnerKernel f₁ f₂ E) :
    ∃ _ : ModObj G (Over.mk f₂),
      (∀ (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk f₂),
        Nonempty ((translationTransform f₁ f₂ E l).obj (skyscraperObj Y₂ (imagePoint y)) ≅
          skyscraperObj Y₂ (imagePoint (y ≫ ModObj.translate (Over.mk f₂) l)))) ∧
      ∃ (h₁ : IsStable (Z := Over.mk f₁) G hE.pointLocusFst)
        (h₂ : IsStable (Z := Over.mk f₂) G hE.pointLocusSnd),
        letI := h₁.modObj
        letI := h₂.modObj
        ∀ φ : overOpen (Z := Over.mk f₁) hE.pointLocusFst ⟶
            overOpen (Z := Over.mk f₂) hE.pointLocusSnd,
          (∀ y, ∃ m : ℤ, Nonempty ((fourierMukai f₁ f₂ E).obj
              (skyscraperObj Y₁ (imagePoint (y ≫ overOpenι (Z := Over.mk f₁) _))) ≅
            (skyscraperObj Y₂ (imagePoint (y ≫ φ ≫ overOpenι (Z := Over.mk f₂) _)))⟦m⟧)) →
          IsModHom G φ :=
  DCAG.FieldKernels.exists_modObj_forall_iso f₁ f₂ E G hE

end

section

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
variable {T : Over (Spec (.of k))} [GrpObj T] [IsSplitTorus k T] [ModObj T (Over.mk f₁)]
  (i : T ⟶ Over.mk f₁) [IsToricVariety i]

/-- **Theorem 5.15**, by `FieldKernels.exists_isToricVariety`. -/
theorem thm_toric_precise :
    ∃ (φ : overOpen (Z := Over.mk f₁) hE.pointLocusFst ≅
        overOpen (Z := Over.mk f₂) hE.pointLocusSnd)
      (_ : ModObj T (Over.mk f₂))
      (h₁ : IsStable (Z := Over.mk f₁) T hE.pointLocusFst)
      (h₂ : IsStable (Z := Over.mk f₂) T hE.pointLocusSnd)
      (hT : Set.range i.left ⊆ (hE.pointLocusFst : Set Y₁)),
      IsToricVariety (liftOverOpen i hE.pointLocusFst hT ≫ φ.hom ≫
        overOpenι (Z := Over.mk f₂) hE.pointLocusSnd) ∧
      Dense (hE.pointLocusFst : Set Y₁) ∧ Dense (hE.pointLocusSnd : Set Y₂) ∧
      (letI := h₁.modObj; letI := h₂.modObj; IsModHom T φ.hom) ∧
      ∀ y : hE.pointLocusFst.toScheme, IsClosed ({y} : Set hE.pointLocusFst.toScheme) →
        ∃ m : ℤ, Nonempty ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ (hE.pointLocusFst.ι y)) ≅
          (skyscraperObj Y₂ (hE.pointLocusSnd.ι (φ.hom.left y)))⟦m⟧) :=
  DCAG.FieldKernels.exists_isToricVariety hE i

end

end

end Lan26n
