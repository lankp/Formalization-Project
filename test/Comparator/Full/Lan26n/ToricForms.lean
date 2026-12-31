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
import SchemeTheory.ToricSchemes.CanonicalForms
import SchemeTheory.ToricSchemes.Fan
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.PartnerLocus
import SchemeTheory.ToricSchemes.PseudoRational
import SchemeTheory.ToricSchemes.Ray
import SchemeTheory.ToricSchemes.RayGenerator
import SchemeTheory.ToricSchemes.RegularForms

/-!
# The comparator for [Lan26n]: forms on toric varieties

The statements of `preprints/Full/Lan26n.lean` on forms on toric varieties, proved from the tagged
theorems. This is a part of the solution module `Comparator.Full.Lan26n`.

## References

* [Lan26n] P. Lank, *Arithmetic toricness is a Fourier–Mukai invariant*.
-/

namespace Lan26n

universe u

section

open Module PointedCone
open scoped TensorProduct
open DCAG.Toric

section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {M : Type*} [AddCommGroup M]
  {σ F : PointedCone K (K ⊗[ℤ] Dual ℤ M)}

/-- **Definition 5.3 (ray generators)**, by `Toric.IsRationalCone.existsUnique_isRayGenerator`. -/
theorem definition_5_3_generator_of_ray (hσ : IsRationalCone σ) (hF : F.IsFaceOf σ)
    (h : finrank K (Submodule.span K (F : Set (K ⊗[ℤ] Dual ℤ M))) = 1) :
    ∃! w : Dual ℤ M, IsRayGenerator σ w ∧ hull K {(1 : K) ⊗ₜ[ℤ] w} = F :=
  DCAG.Toric.IsRationalCone.existsUnique_isRayGenerator hσ hF h

end

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped TensorProduct
open DCAG.Toric

section

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {Z : Over (Spec (.of k))}

/-- **Notation 5.4**, by `Toric.exists_isFan`. -/
theorem notation_5_4_fan_of_toric_variety [IsAlgClosed k] [Module.Free ℤ M] [Module.Finite ℤ M]
    {T : Over (Spec (.of k))} [GrpObj T] [ModObj T Z] (e : splitTorus k M ≅ T) [IsMonHom e.hom]
    (i : T ⟶ Z) [IsToricVariety i] :
    ∃ (Δ : Set (PointedCone ℝ (ℝ ⊗[ℤ] Module.Dual ℤ M))) (U : Δ → Z.left.Opens), IsFan Δ ∧
      (∀ σ, IsAffineOpen (U σ) ∧ IsStable T (U σ) ∧ i.left.opensRange ≤ U σ) ∧
      (∀ z, ∃ σ, z ∈ U σ) ∧
      (∀ σ τ ρ : Δ, ρ.1 = σ.1 ⊓ τ.1 → U ρ = U σ ⊓ U τ) ∧
      ∀ σ : Δ, ∃ j : Spec (.of (monoidSubalgebra k (dualMonoid σ.1))) ⟶ Z.left,
        ∃ _ : IsOpenImmersion j, j.opensRange = U σ ∧
        Spec.map (CommRingCat.ofHom (monoidSubalgebra k (dualMonoid σ.1)).val.toRingHom) ≫ j =
          e.hom.left ≫ i.left :=
  DCAG.Toric.exists_isFan e i

end

end

section

open Module PointedCone
open scoped TensorProduct
open DCAG.Toric

section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {M : Type*} [AddCommGroup M]
variable {σ : PointedCone K (K ⊗[ℤ] Dual ℤ M)}
variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- **Lemma 5.5**, by `Toric.IsRationalCone.nonempty_positiveCharacters`. -/
theorem lem_dual_cones_first_claim [Archimedean K] (hσ : IsRationalCone σ) :
    (positiveCharacters σ).Nonempty :=
  DCAG.Toric.IsRationalCone.nonempty_positiveCharacters hσ

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- **Lemma 5.5**, by `Toric.IsRationalCone.exists_add_nsmul_mem_dualMonoid`. -/
theorem lem_dual_cones_second_claim (hσ : IsRationalCone σ) {u : M}
    (hu : u ∈ positiveCharacters σ) (u' : M) : ∃ b : ℕ, u' + b • u ∈ dualMonoid σ :=
  DCAG.Toric.IsRationalCone.exists_add_nsmul_mem_dualMonoid hσ hu u'

/-- **Lemma 5.5**, by `Toric.IsRationalCone.closure_dualMonoid`. -/
theorem lem_dual_cones_last_claim [Archimedean K] (hσ : IsRationalCone σ) :
    AddSubgroup.closure (dualMonoid σ : Set M) = ⊤ :=
  DCAG.Toric.IsRationalCone.closure_dualMonoid hσ

end

end

section

open Module AddMonoidAlgebra KaehlerDifferential
open scoped TensorProduct
open DCAG.Toric

section

variable {k K : Type u} [Field k] [Field K] {M : Type u} [AddCommGroup M] [Algebra k[M] K]
  [Algebra k K] [IsScalarTower k k[M] K] [IsFractionRing k[M] K] {d : ℕ}
  [Module.Free ℤ M] [Module.Finite ℤ M] {F : Type*} [Field F] [LinearOrder F]
  [IsStrictOrderedRing F] {σ : PointedCone F (F ⊗[ℤ] Dual ℤ M)}

omit [IsScalarTower k k[M] K] [IsFractionRing k[M] K] in
/-- **Lemma 5.6**, by `Toric.IsRationalCone.character_smul_torusForm_mem_integralForms`. -/
theorem lem_toric_dvr (hσ : IsRationalCone σ)
    (b : Basis (Fin d) ℤ M) (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra k R] [Algebra R K] [IsScalarTower k R K] [IsFractionRing R K]
    (hR : ∀ v ∈ dualMonoid σ, (character k K v : K) ∈ Set.range (algebraMap R K)) {u : M}
    (hu : u ∈ positiveCharacters σ) :
    (character k K u : K) • torusForm k K b ∈ integralForms k R K d :=
  DCAG.Toric.IsRationalCone.character_smul_torusForm_mem_integralForms hσ b R hR hu

end

end

section

open Module AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct KaehlerDifferential
open DCAG.Toric
attribute [local instance 10000] AddMonoidAlgebra.instNontrivial EuclideanDomain.toNontrivial

section

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {Z : Scheme.{u}} [IsIntegral Z] (f : Z ⟶ Spec (.of k))
  (i : Spec (.of (AddMonoidAlgebra k M)) ⟶ Z) [IsOpenImmersion i]
  (hi : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
  {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Archimedean F]
  {σ : PointedCone F (F ⊗[ℤ] Dual ℤ M)} (hσ : IsRationalCone σ)
  (j : Spec (.of (monoidSubalgebra k (dualMonoid σ))) ⟶ Z) [IsOpenImmersion j]
  (hj : Spec.map (CommRingCat.ofHom (monoidSubalgebra k (dualMonoid σ)).val.toRingHom) ≫ j = i)
  {d : ℕ} (b : Basis (Fin d) ℤ M)
include hi hσ hj

/-- **Lemma 5.7**, by `Toric.genericSection_mem_canonicalForms_iff_mem_span`. -/
theorem lem_toric_differentials_sections :
    letI : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
    letI : Algebra (AddMonoidAlgebra k M) Z.functionField := i.toFunctionField.toAlgebra
    ∀ ω : ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      Scheme.genericSection Z _ j.opensRange ω ∈
          (Scheme.canonicalForms k f d).obj (op j.opensRange) ↔
        ω ∈ Submodule.span k ((fun u ↦ (character k Z.functionField u : Z.functionField) •
          torusForm k Z.functionField b) '' positiveCharacters σ) :=
  DCAG.Toric.genericSection_mem_canonicalForms_iff_mem_span f i hi hσ j hj b

/-- **Lemma 5.7**, by `Toric.exists_genericSection_mem_canonicalForms_iff_mem_span`. -/
theorem lem_toric_differentials_stalks [IsLocallyNoetherian Z] {z : Z}
    (hz : z ∈ j.opensRange) :
    letI : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
    letI : Algebra (AddMonoidAlgebra k M) Z.functionField := i.toFunctionField.toAlgebra
    ∀ ω : ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      (∃ W : Z.Opens, z ∈ W ∧
        Scheme.genericSection Z _ W ω ∈ (Scheme.canonicalForms k f d).obj (op W)) ↔
      ω ∈ Submodule.span (Z.presheaf.stalk z)
        ((fun u ↦ (character k Z.functionField u : Z.functionField) •
          torusForm k Z.functionField b) '' positiveCharacters σ) :=
  DCAG.Toric.exists_genericSection_mem_canonicalForms_iff_mem_span f i hi hσ j hj b hz

end

end

section

open Module AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct KaehlerDifferential
open DCAG.Toric

section

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {Z Z' : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] (f : Z ⟶ Spec (.of k))
  {i : Spec (.of (AddMonoidAlgebra k M)) ⟶ Z} [IsOpenImmersion i]
  (hi : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
  {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Archimedean F]
  {σ : PointedCone F (F ⊗[ℤ] Dual ℤ M)} (hσ : IsRationalCone σ)
  (j : Spec (.of (monoidSubalgebra k (dualMonoid σ))) ⟶ Z) [IsOpenImmersion j]
  (hj : Spec.map (CommRingCat.ofHom (monoidSubalgebra k (dualMonoid σ)).val.toRingHom) ≫ j = i)
  (d : ℕ) (hd : finrank ℤ M = d)
  [IsIntegral Z'] [IsNormal Z'] [IsLocallyNoetherian Z'] (g : Z' ⟶ Z) [IsDominant g]

/-- **Lemma 5.8**, by `Toric.hasPseudoRationalSingularities_of_isToricVariety`. -/
theorem lem_toric_pseudo_rational {k : Type u} [Field k] [IsAlgClosed k]
    {T Z : Over (Spec (.of k))} [GrpObj T] [IsSplitTorus k T] [ModObj T Z] (i : T ⟶ Z)
    [IsToricVariety i] {d : ℕ} (hd : topologicalKrullDim Z.left = d) :
    Scheme.HasPseudoRationalSingularities k Z.hom d :=
  DCAG.Toric.hasPseudoRationalSingularities_of_isToricVariety i hd

end

end

section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DCAG.FieldKernels
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.Toric

section

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules}

/-- **Proposition 5.9**, by `Toric.opensRange_le_pointLocusFst`. -/
theorem prop_torus (hE : IsPartnerKernel f₁ f₂ E) {T : Over (Spec (.of k))}
    [GrpObj T] [IsSplitTorus k T] [ModObj T (Over.mk f₁)] (i : T ⟶ Over.mk f₁)
    [h : IsToricVariety i] : i.left.opensRange ≤ hE.pointLocusFst :=
  DCAG.Toric.opensRange_le_pointLocusFst hE i

end

end

end Lan26n
