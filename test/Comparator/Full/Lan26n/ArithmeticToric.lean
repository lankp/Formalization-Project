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
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.ArithmeticToricPartner
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.BaseChange
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.Basic
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GraphDescent
import SchemeTheory.ToricSchemes.FieldDescent

/-!
# The comparator for [Lan26n]: arithmetic toric varieties

The statements of `preprints/Full/Lan26n.lean` on arithmetic toric varieties, proved from the tagged
theorems. This is a part of the solution module `Comparator.Full.Lan26n`.

## References

* [Lan26n] P. Lank, *Arithmetic toricness is a Fourier–Mukai invariant*.
-/

namespace Lan26n

universe u

section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Functor
    DCAG.Toric

section

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]

/-- **Remark 5.17 (covering)**, by `Toric.singleton_fieldExtensionProj_mem_fpqcPrecoverage`. -/
theorem rem_base_change_covering (X : Over (Spec (.of k))) :
    Presieve.singleton (fieldExtensionProj K X) ∈ Scheme.fpqcPrecoverage X.left :=
  DCAG.Toric.singleton_fieldExtensionProj_mem_fpqcPrecoverage K X

/-- **Remark 5.17 (morphisms)**, by `Toric.instFaithfulFieldExtension`. -/
theorem rem_base_change_morphisms :
    (fieldExtension (k := k) K).Faithful :=
  DCAG.Toric.instFaithfulFieldExtension K

/-- **Remark 5.17 (isomorphisms)**, by `Toric.isIso_of_isIso_fieldExtension_map`. -/
theorem rem_base_change_isomorphisms {X Y : Over (Spec (.of k))} (f : X ⟶ Y)
    [h : IsIso ((fieldExtension K).map f)] : IsIso f :=
  DCAG.Toric.isIso_of_isIso_fieldExtension_map K f

end

end

section

open CategoryTheory Limits AlgebraicGeometry DCAG.FieldKernels

section

variable {k : Type u} [Field k] (k' : Type u) [Field k'] [Algebra k k'] {Z Y : Scheme.{u}}
  (a : Z ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k))

/-- **Remark 5.17 (fiber products)**, by `FieldKernels.isPullback_productBaseChangeProj`. -/
theorem rem_base_change_fiber_products :
    IsPullback (productBaseChangeProj k' a b)
      (pullback.fst _ _ ≫ pullback.snd a (fieldExtensionMap k k')) (pullback.fst a b ≫ a)
      (fieldExtensionMap k k') :=
  DCAG.FieldKernels.isPullback_productBaseChangeProj k' a b

end

end

section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
    AlgebraicGeometry.Space
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000]
  DCAG.SheafOfModules.Small.isGrothendieckAbelian_sheafOfModules
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] (k' : Type u) [Field k'] [Algebra k k']

/-- **Lemma 5.18**, by `FieldKernels.isPartnerKernel_baseChange`. -/
theorem lem_closure {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
    (f₂ : Y₂ ⟶ Spec (.of k)) [IsProper f₁] [IsProper f₂]
    (E : DerivedCategory (pullback f₁ f₂).Modules) (hE : IsPartnerKernel f₁ f₂ E) :
    IsProper (pullback.snd f₁ (fieldExtensionMap k k')) ∧
      IsProper (pullback.snd f₂ (fieldExtensionMap k k')) ∧
      IsPartnerKernel (pullback.snd f₁ (fieldExtensionMap k k'))
        (pullback.snd f₂ (fieldExtensionMap k k'))
        ((Scheme.Modules.derivedPullback (productBaseChangeProj k' f₁ f₂)).obj E) :=
  DCAG.FieldKernels.isPartnerKernel_baseChange k' f₁ f₂ E hE

end

end

section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DCAG.Toric
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] (k' : Type u) [Field k'] [Algebra k k'] {Z Y : Scheme.{u}}

/-- **Lemma 5.19**, by `FieldKernels.exists_iso_pushforward_graph_of_baseChange`. -/
theorem lem_descent_graph (a : Z ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k))
    [QuasiCompact b] [IsSeparated b] (E : DerivedCategory (pullback a b).Modules)
    (hE : boundedCoherentDerived _ E)
    (g' : pullback a (fieldExtensionMap k k') ⟶ pullback b (fieldExtensionMap k k'))
    (w' : g' ≫ pullback.snd b (fieldExtensionMap k k') = pullback.snd a (fieldExtensionMap k k'))
    (L' : (pullback a (fieldExtensionMap k k')).Modules)
    (hL' : DCAG.SheafOfModules.IsInvertible
      (pullback a (fieldExtensionMap k k')).presheaf
      (pullback a (fieldExtensionMap k k')).ringCatSheaf.property L') (m : ℤ)
    (e : Nonempty ((Scheme.Modules.derivedPullback (productBaseChangeProj k' a b)).obj E ≅
      (derivedPushforwardModules (pullback.lift (𝟙 _) g' (by rw [Category.id_comp, w']))).obj
        ((inDegreeZero L')⟦m⟧))) :
    ∃ (g : Z ⟶ Y) (w : g ≫ b = a) (L : Z.Modules),
      ((fieldExtension k').map (Over.homMk g w : Over.mk a ⟶ Over.mk b)).left = g' ∧
      DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property L ∧
      Nonempty (E ≅ (derivedPushforwardModules
        (pullback.lift (f := a) (g := b) (𝟙 Z) g (by rw [Category.id_comp, w]))).obj
          ((inDegreeZero L)⟦m⟧)) :=
  DCAG.FieldKernels.exists_iso_pushforward_graph_of_baseChange k' a b E hE g' w' L' hL' m e

end

end

section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
    AlgebraicGeometry.Scheme.Modules DCAG.Toric DCAG.CompleteIntersection
    DCAG.FieldKernels
attribute [local instance 100000] HasDerivedCategory.standard

section

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]
  {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)} {f₂ : Y₂ ⟶ Spec (.of k)}
  [IsProper f₁] [IsProper f₂] {E : DerivedCategory (pullback f₁ f₂).Modules}

/-- **Theorem 5.20 (1), first claim**, by `FieldKernels.isArithmeticToric_of_isPartnerKernel`. -/
theorem thm_arithmetic_toric_precise1_first_claim (hE : IsPartnerKernel f₁ f₂ E)
    (h : IsArithmeticToric K (Over.mk f₁)) : IsArithmeticToric K (Over.mk f₂) :=
  DCAG.FieldKernels.isArithmeticToric_of_isPartnerKernel K hE h

/-- **Theorem 5.20 (1), last claim**, by `FieldKernels.exists_isToricVariety_fieldExtension`. -/
theorem thm_arithmetic_toric_precise1_last_claim (hE : IsPartnerKernel f₁ f₂ E)
    {T' : Over (Spec (.of K))} [GrpObj T'] [IsSplitTorus K T']
    [a₁ : ModObj T' ((fieldExtension K).obj (Over.mk f₁))]
    (i : T' ⟶ (fieldExtension K).obj (Over.mk f₁)) [hi : IsToricVariety i] :
    ∃ (_ : ModObj T' ((fieldExtension K).obj (Over.mk f₂)))
      (j : T' ⟶ (fieldExtension K).obj (Over.mk f₂)), IsToricVariety j :=
  DCAG.FieldKernels.exists_isToricVariety_fieldExtension K hE i

/-- **Theorem 5.20 (2) and (3)**, by `FieldKernels.exists_iso_of_isArithmeticToric`. -/
theorem thm_arithmetic_toric_precise_two_and_three (hE : IsPartnerKernel f₁ f₂ E)
    (h : IsArithmeticToric K (Over.mk f₁)) :
    Dense (hE.pointLocusFst : Set Y₁) ∧ Dense (hE.pointLocusSnd : Set Y₂) ∧
    ∃ (φ : overOpen (Z := Over.mk f₁) hE.pointLocusFst ≅
        overOpen (Z := Over.mk f₂) hE.pointLocusSnd)
      (L : hE.pointLocusFst.toScheme.Modules)
      (_ : DCAG.SheafOfModules.IsInvertible hE.pointLocusFst.toScheme.presheaf
        hE.pointLocusFst.toScheme.ringCatSheaf.2 L) (m : ℤ),
      Nonempty ((Scheme.Modules.derivedPullback (baseChangeInclusion f₁ f₂ hE.pointLocusFst.ι)).obj
        E ≅
        (Scheme.Modules.derivedPushforward
          (pullback.lift (f := hE.pointLocusFst.ι ≫ f₁) (g := f₂) (𝟙 _)
          (φ.hom ≫ overOpenι (Z := Over.mk f₂) hE.pointLocusSnd).left
            ((Category.id_comp _).trans
              (Over.w (φ.hom ≫ overOpenι (Z := Over.mk f₂) hE.pointLocusSnd)).symm))).obj
          (((DerivedCategory.singleFunctor _ 0).obj L)⟦m⟧)) ∧
      (∃ φ' : overOpen (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ hE.pointLocusFst) ≅
          overOpen (fieldExtensionProj K (Over.mk f₂) ⁻¹ᵁ hE.pointLocusSnd),
        IsBaseChangeOf K φ.hom φ'.hom ∧
        ∀ (T' : Over (Spec (.of K))) [GrpObj T'] [IsSplitTorus K T']
          [ModObj T' ((fieldExtension K).obj (Over.mk f₁))]
          (i : T' ⟶ (fieldExtension K).obj (Over.mk f₁)) [IsToricVariety i],
          ∃ (_ : ModObj T' ((fieldExtension K).obj (Over.mk f₂)))
            (j : T' ⟶ (fieldExtension K).obj (Over.mk f₂))
            (h₁ : IsStable T' (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ hE.pointLocusFst))
            (h₂ : IsStable T' (fieldExtensionProj K (Over.mk f₂) ⁻¹ᵁ hE.pointLocusSnd)),
            IsToricVariety j ∧
              letI := h₁.modObj; letI := h₂.modObj; IsModHom T' φ'.hom) ∧
      ∀ (T : Over (Spec (.of k))) [GrpObj T] [IsTorus K T] [ModObj T (Over.mk f₁)],
        IsArithmeticToricVariety K T (Over.mk f₁) →
        ∃ (_ : ModObj T (Over.mk f₂))
          (h₁ : IsStable (Z := Over.mk f₁) T hE.pointLocusFst)
          (h₂ : IsStable (Z := Over.mk f₂) T hE.pointLocusSnd),
          IsArithmeticToricVariety K T (Over.mk f₂) ∧
            letI := h₁.modObj; letI := h₂.modObj; IsModHom T φ.hom :=
  DCAG.FieldKernels.exists_iso_of_isArithmeticToric K hE h

/-- **Theorem 1.1**, by `CompleteIntersection.AreFourierMukaiPartners.isArithmeticToric_iff`. -/
theorem thm_main
    (h : AreFourierMukaiPartners f₁ f₂) :
    (IsArithmeticToric K (Over.mk f₁) ↔ IsArithmeticToric K (Over.mk f₂)) ∧
      (IsAlgClosed k → (IsToric (Over.mk f₁) ↔ IsToric (Over.mk f₂))) :=
  DCAG.CompleteIntersection.AreFourierMukaiPartners.isArithmeticToric_iff K h

end

end

end Lan26n
