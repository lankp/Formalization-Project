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
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.FamilyOfPoints
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TransformOfPoint
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LocallyConstantShift

/-!
# The comparator for [Lan26n]: the transforms of points

The statements of `preprints/Full/Lan26n.lean` on the transforms of points, proved from the tagged
theorems. This is a part of the solution module `Comparator.Full.Lan26n`.

## References

* [Lan26n] P. Lank, *Arithmetic toricness is a Fourier–Mukai invariant*.
-/

namespace Lan26n

universe u

section

open AlgebraicGeometry CategoryTheory Limits DCAG DCAG.FieldKernels
attribute [local instance 100000] HasDerivedCategory.standard

section

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (a : X ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k))
  [LocallyOfFiniteType a]

/-- **Lemma 3.4 (first claim)**, by `FieldKernels.isFinite_baseChangeInclusion_snd`. -/
theorem lem_transform_of_point_first_claim {z : X} (hz : IsClosed ({z} : Set X)) :
    IsFinite (baseChangeInclusion a b (X.fromSpecResidueField z) ≫ pullback.snd a b) :=
  DCAG.FieldKernels.isFinite_baseChangeInclusion_snd a b hz

omit [LocallyOfFiniteType a] in
/-- **Lemma 3.4 (second claim)**, by `FieldKernels.integralTransformSkyscraperIso`. -/
theorem lem_transform_of_point_second_claim {z : X} (hz : IsClosed ({z} : Set X))
    (E : DerivedCategory (pullback a b).Modules) :
    Nonempty ((fourierMukai a b E).obj (CompleteIntersection.skyscraperObj X z) ≅
      (Scheme.Modules.derivedPushforward (baseChangeInclusion a b (X.fromSpecResidueField z) ≫
        pullback.snd a b)).obj
        ((Scheme.Modules.derivedPullback (baseChangeInclusion a b (X.fromSpecResidueField z))).obj
          E)) :=
  ⟨DCAG.FieldKernels.integralTransformSkyscraperIso a b hz E⟩

/-- **Lemma 3.4 (last claim)**, by `FieldKernels.isIso_baseChangeInclusion_snd`. -/
theorem lem_transform_of_point_last_claim [IsAlgClosed k] {z : X} (hz : IsClosed ({z} : Set X)) :
    IsIso (baseChangeInclusion a b (X.fromSpecResidueField z) ≫ pullback.snd a b) :=
  DCAG.FieldKernels.isIso_baseChangeInclusion_snd a b hz

end

end

section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
attribute [local instance 100000] HasDerivedCategory.standard

section

variable {Z : Scheme.{u}} (L : Z.Modules) (s : LocallyConstant Z ℤ)

/-- **Notation 3.5 (restriction to a level set)**, by
    `AlgebraicGeometry.Scheme.Modules.nonempty_derivedPullback_locallyConstantShift_iso`. -/
theorem notation_3_5_restriction_to_level_set (i : ℤ) :
    Nonempty ((Scheme.Modules.derivedPullback (levelSet s i).ι).obj (locallyConstantShift L s) ≅
      ((DerivedCategory.singleFunctor _ 0).obj ((restrictFunctor (levelSet s i).ι).obj L))⟦i⟧) :=
  AlgebraicGeometry.Scheme.Modules.nonempty_derivedPullback_locallyConstantShift_iso L s i

/-- **Notation 3.5 (constant function)**, by
    `AlgebraicGeometry.Scheme.Modules.nonempty_locallyConstantShift_iso_of_forall_eq`. -/
theorem notation_3_5_constant_function {i : ℤ} (h : ∀ z, s z = i) :
    Nonempty (locallyConstantShift L s ≅ ((DerivedCategory.singleFunctor _ 0).obj L)⟦i⟧) :=
  AlgebraicGeometry.Scheme.Modules.nonempty_locallyConstantShift_iso_of_forall_eq L s h

end

end

section

open AlgebraicGeometry CategoryTheory Limits
open DCAG.CompleteIntersection (skyscraperObj)
open DCAG.FieldKernels
attribute [local instance 100000] HasDerivedCategory.standard

section

variable {k : Type u} [Field k] [IsAlgClosed k] {Z Y : Scheme.{u}} (a : Z ⟶ Spec (.of k))
  (b : Y ⟶ Spec (.of k)) [LocallyOfFiniteType a]

/-- **Lemma 3.6**, by `FieldKernels.exists_iso_pushforward_graph`. -/
theorem lem_family [QuasiCompact a] [IsProper b]
    {E : DerivedCategory (pullback a b).Modules} (hE : boundedCoherentDerived _ E)
    (y : {z : Z // IsClosed ({z} : Set Z)} → Y) (hy : ∀ z, IsClosed ({y z} : Set Y))
    (m : {z : Z // IsClosed ({z} : Set Z)} → ℤ)
    (h : ∀ z, Nonempty ((Scheme.Modules.derivedPullback (fibreInclusion a b z.2)).obj E ≅
      (skyscraperObj Y (y z))⟦m z⟧)) :
    ∃ (g : Z ⟶ Y) (w : g ≫ b = a) (L : Z.Modules) (s : LocallyConstant Z ℤ),
      DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property L ∧
      (∀ z, g z.1 = y z ∧ s z.1 = m z) ∧
      Nonempty (E ≅ (Scheme.Modules.derivedPushforward
        (pullback.lift (f := a) (g := b) (𝟙 Z) g (by simp [w]))).obj
        (Scheme.Modules.locallyConstantShift L s)) :=
  DCAG.FieldKernels.exists_iso_pushforward_graph a b hE y hy m h

end

end

end Lan26n
