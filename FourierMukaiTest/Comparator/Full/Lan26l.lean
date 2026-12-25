/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CompleteIntersection.Criterion
import FourierMukai.CompleteIntersection.DerivedInvariance
import FourierMukai.CompleteIntersection.Syntomic
import FourierMukai.ForStacks.AlgebraicGeometry.DerivedCohomologyGrowth
import FourierMukai.ForStacks.RingTheory.LocalCompleteIntersection.FiniteAcyclicClosure

/-!
# The solution of the third-tier comparator for [Lan26l]

Each statement of `Preprints/Full/Lan26l.lean`, proved by one application of the library's tagged
theorem: the solution module of `comparator/Full/Lan26l.json`.
-/

namespace Lan26l

section

open CategoryTheory AlgebraicGeometry Filter Asymptotics
open FourierMukai.CompleteIntersection

universe u

attribute [local instance 10000] HasDerivedCategory.standard
-- AxiomMath has several proofs of these properties of sheaves of modules; one is chosen here, so
-- that the statements are the same terms in the challenge and in its solution, whatever they import
attribute [local instance 10000] Stacks.SheafOfModules.coefficientSheafification
  Stacks.SheafOfModules.coefficientLocallyBijective
  AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.hasMapBifunctor_sheafTensor
-- The solution imports more than the challenge.  Without this line Lean takes these two instances
-- in the statements, and the challenge does not import them.
attribute [-instance] StacksDraft.DerivedModel.shiftFunctor_additive_standard
  Stacks.SheafOfModules.PullbackIsoTensor.abelianModules

variable (k : Type u) [Field k]

variable {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k)) (f₂ : Y₂ ⟶ Spec (.of k)) [IsProper f₁]
  [IsProper f₂]

/-- **Theorem 1.2**, by
`FourierMukai.CompleteIntersection.isLocalCompleteIntersection_iff_of_isEquivalence`. -/
theorem thm_lci (Φ : BoundedCoherentDerived Y₁ ⥤ BoundedCoherentDerived Y₂) [Φ.CommShift ℤ]
    [Φ.IsTriangulated] [Φ.IsEquivalence]
    (hΦ : letI := modulesLinearOverField k f₁
      letI := modulesLinearOverField k f₂
      Φ.Linear k) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₁
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₂
    Y₁.IsLocalCompleteIntersection ↔ Y₂.IsLocalCompleteIntersection :=
  isLocalCompleteIntersection_iff_of_isEquivalence k f₁ f₂ Φ hΦ

/-- **Proposition 1.3**, by
`FourierMukai.CompleteIntersection.isLocalCompleteIntersection_tfae`. -/
theorem prop_criterion {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f
    letI := modulesLinearOverField k f
    List.TFAE [X.IsLocalCompleteIntersection,
      ∀ E : DerivedCategory X.Modules, boundedCoherentDerived X E → HasPolynomialExtGrowth k E E,
      ∀ x : X, IsClosed {x} →
        HasPolynomialExtGrowth k (FourierMukai.CompleteIntersection.skyscraperObj X x)
          (FourierMukai.CompleteIntersection.skyscraperObj X x)] :=
  isLocalCompleteIntersection_tfae k f

/-- **Corollary 1.4**, by
`FourierMukai.CompleteIntersection.isLocalCompleteIntersection_of_fullyFaithful`. -/
theorem cor_lci_visitor (Φ : BoundedCoherentDerived Y₁ ⥤ BoundedCoherentDerived Y₂)
    [Φ.CommShift ℤ] [Φ.IsTriangulated] [Φ.Full] [Φ.Faithful]
    (hΦ : letI := modulesLinearOverField k f₁
      letI := modulesLinearOverField k f₂
      Φ.Linear k)
    (h : haveI := LocallyOfFiniteType.isLocallyNoetherian f₂
      Y₂.IsLocalCompleteIntersection) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₁
    Y₁.IsLocalCompleteIntersection :=
  isLocalCompleteIntersection_of_fullyFaithful k f₁ f₂ Φ hΦ h

/-- **Corollary 1.5**, by
`FourierMukai.CompleteIntersection.syntomic_iff_of_areFourierMukaiPartners`. -/
theorem cor_syntomic {S Y₁ Y₂ : Scheme.{u}} [IsNoetherian S] (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S)
    [IsProper f₁] [Flat f₁] [IsProper f₂] [Flat f₂]
    (h : FourierMukai.CompleteIntersection.AreFourierMukaiPartners f₁ f₂) :
    Syntomic f₁ ↔ Syntomic f₂ :=
  syntomic_iff_of_areFourierMukaiPartners f₁ f₂ h

/-- **Lemma 2.1**, by
`LocalCompleteIntersection.isCompleteIntersectionRing_iff_hasPolynomialGrowth_bettiNumber`. -/
theorem lem_gulliksen (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    LocalCompleteIntersection.IsCompleteIntersectionRing R ↔
      HasPolynomialGrowth (IsLocalRing.bettiNumber R (IsLocalRing.ResidueField R)) :=
  LocalCompleteIntersection.isCompleteIntersectionRing_iff_hasPolynomialGrowth_bettiNumber R

/-- **Lemma 3.1**, the isomorphism, by
`FourierMukai.CompleteIntersection.homSkyscraperObjLinearEquiv`. -/
theorem lem_skyscraper_isomorphism {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] (x : X) (hx : IsClosed ({x} : Set X)) (n : ℤ) :
    letI := modulesLinearOverField k f
    letI := Module.compHom
      ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
          (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))) ⟶
        ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
          (ModuleCat.of (X.presheaf.stalk x)
            (IsLocalRing.ResidueField (X.presheaf.stalk x))))⟦n⟧)
      (Scheme.stalkStructureMap k f x)
    Nonempty ((FourierMukai.CompleteIntersection.skyscraperObj X x ⟶
        (FourierMukai.CompleteIntersection.skyscraperObj X x)⟦n⟧) ≃ₗ[k]
      ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
          (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))) ⟶
        ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
          (ModuleCat.of (X.presheaf.stalk x)
            (IsLocalRing.ResidueField (X.presheaf.stalk x))))⟦n⟧)) :=
  ⟨homSkyscraperObjLinearEquiv k f x hx n⟩

/-- **Lemma 3.1**, the dimension, by
`FourierMukai.CompleteIntersection.finite_and_finrank_hom_skyscraperObj`. -/
theorem lem_skyscraper_dimension {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] (x : X) (hx : IsClosed ({x} : Set X)) (n : ℕ) :
    letI := modulesLinearOverField k f
    letI := Scheme.residueFieldAlgebraOfStalkStructureMap k f x
    Module.Finite k (FourierMukai.CompleteIntersection.skyscraperObj X x ⟶
        (FourierMukai.CompleteIntersection.skyscraperObj X x)⟦(n : ℤ)⟧) ∧
      Module.finrank k (FourierMukai.CompleteIntersection.skyscraperObj X x ⟶
          (FourierMukai.CompleteIntersection.skyscraperObj X x)⟦(n : ℤ)⟧) =
        Module.finrank k (X.residueField x) *
          IsLocalRing.bettiNumber (X.presheaf.stalk x)
            (IsLocalRing.ResidueField (X.presheaf.stalk x)) n :=
  finite_and_finrank_hom_skyscraperObj k f x hx n

/-- **Lemma 5.2**, the first claim, by
`FourierMukai.CompleteIntersection.isCoherent_hochschildSheaf`,
`isIso_unit_app_derivedSheafExt_derivedPushforwardStructureSheaf` and
`derivedPushforwardHochschildSheafIso` of the same namespace. -/
theorem lem_global_hoch_coherent_module {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] :
    (FourierMukai.CompleteIntersection.hochschildSheaf f).IsCoherent ∧
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction (Limits.pullback.diagonal f)).unit.app
      (Stacks.SheafOfModules.derivedSheafExt (Limits.pullback f f).sheaf
        (FourierMukai.CompleteIntersection.derivedPushforwardStructureSheaf
          (Limits.pullback.diagonal f))
        (FourierMukai.CompleteIntersection.derivedPushforwardStructureSheaf
          (Limits.pullback.diagonal f)) 2)) ∧
    Nonempty ((derivedPushforwardModules (Limits.pullback.diagonal f)).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj
          (FourierMukai.CompleteIntersection.hochschildSheaf f)) ≅
      (DerivedCategory.singleFunctor (Limits.pullback f f).Modules 0).obj
        (Stacks.SheafOfModules.derivedSheafExt (Limits.pullback f f).sheaf
          (FourierMukai.CompleteIntersection.derivedPushforwardStructureSheaf
            (Limits.pullback.diagonal f))
          (FourierMukai.CompleteIntersection.derivedPushforwardStructureSheaf
            (Limits.pullback.diagonal f)) 2)) :=
  have := LocallyOfFiniteType.isLocallyNoetherian (Limits.pullback.fst f f ≫ f)
  ⟨isCoherent_hochschildSheaf f,
    isIso_unit_app_derivedSheafExt_derivedPushforwardStructureSheaf (Limits.pullback.diagonal f) 2,
    ⟨derivedPushforwardHochschildSheafIso f⟩⟩

/-- **Lemma 5.4**, by
`AlgebraicGeometry.isBigO_finrank_derivedCohomologyOverField_tensorPow`. -/
theorem lem_proper_field_estimates_cohomology {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (d : ℕ)
    (E : DerivedCategory X.Modules) (hE : boundedCoherentDerived X E)
    (hd : topologicalKrullDim (Scheme.Modules.derivedSupp E) ≤ (d : WithBot ℕ∞)) (i : ℤ) :
    (fun m : ℕ ↦ (Module.finrank k ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).obj
      ((derivedGlobalSectionsOver f).obj
        (((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj E).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj
            (Stacks.Ample.tensorPowModule X L m))))) : ℝ)) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ d :=
  isBigO_finrank_derivedCohomologyOverField_tensorPow k f L d E hE hd i

/-- **Theorem 5.5**, by
`FourierMukai.CompleteIntersection.hasPolynomialExtGrowth_of_isCompleteIntersectionRing_stalk`. -/
theorem thm_global_growth {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (E F : DerivedCategory X.Modules) (hE : boundedCoherentDerived X E)
    (hF : boundedCoherentDerived X F)
    (h : haveI := LocallyOfFiniteType.isLocallyNoetherian f
      ∀ x ∈ Scheme.Modules.derivedSupp E, IsClosed {x} →
      LocalCompleteIntersection.IsCompleteIntersectionRing (X.presheaf.stalk x)) :
    letI := modulesLinearOverField k f
    HasPolynomialExtGrowth k E F :=
  hasPolynomialExtGrowth_of_isCompleteIntersectionRing_stalk k f E F hE hF h

/-- **Remark 6.1**, the first sentence, by
`FourierMukai.CompleteIntersection.exists_linear_equivalence_fourierMukaiOn`. -/
theorem rmk_general_equivalence {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
    (f₂ : Y₂ ⟶ Spec (.of k)) (h : FourierMukai.CompleteIntersection.AreFourierMukaiPartners f₁ f₂) :
    ∃ E : DerivedCategory (Limits.pullback f₁ f₂).Modules, boundedCoherentDerived _ E ∧
      ∃ hE : ∀ M : BoundedCoherentDerived Y₁,
        boundedCoherentDerived Y₂ ((fourierMukai f₁ f₂ E).obj M.obj),
        (fourierMukaiOn f₁ f₂ E _ _ hE).IsTriangulated ∧
          (fourierMukaiOn f₁ f₂ E _ _ hE).IsEquivalence ∧
          (letI := modulesLinearOverField k f₁
           letI := modulesLinearOverField k f₂
           (fourierMukaiOn f₁ f₂ E _ _ hE).Linear k) :=
  exists_linear_equivalence_fourierMukaiOn k f₁ f₂ h

/-- **Remark 6.1**, by
`FourierMukai.CompleteIntersection.isLocalCompleteIntersection_iff_of_areFourierMukaiPartners`. -/
theorem rmk_general (h : FourierMukai.CompleteIntersection.AreFourierMukaiPartners f₁ f₂) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₁
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₂
    Y₁.IsLocalCompleteIntersection ↔ Y₂.IsLocalCompleteIntersection :=
  isLocalCompleteIntersection_iff_of_areFourierMukaiPartners k f₁ f₂ h

end

end Lan26l
