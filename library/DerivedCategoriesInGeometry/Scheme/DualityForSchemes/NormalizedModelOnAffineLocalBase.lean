/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/NormalizedModelOnAffineLocalBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineChart
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekChartModels
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekStructureSheafCharts
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Complexes.TensorInvertible
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.IsDualizingComplexModels
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.DerivedTensorUnconditional
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.GorensteinFibres
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.Localization.FlatRestriction
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.MoreOnAlgebra.Category.Monoidal.InternalHom
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ExactEquivalence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MonoHomologyProjection
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.Devissage.DerivedHomCoproductsLargeUniverse
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.ExtComparison
public import Preliminaries.MoreOnAlgebra.Dualizing.DualizingDerivedHom
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedComposition
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedHomTriangle
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedTensorHom
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeIsomorphism
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.HomComplexChangeOfRings
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ModelRestrictScalars
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ScalarTransport
public import Preliminaries.MoreOnAlgebra.HomComplex.TensorHomComparison
public import Preliminaries.MoreOnAlgebra.Homology.ExtIso
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.MoreOnMorphisms.GenericFibre.FibreOfOpenRestriction

/-!
# Normalized dualizing complexes on affine schemes with local ring of global sections

Let `S` be an affine locally Noetherian scheme such that `A = Γ(S, 𝒪_S)` is local and has a
dualizing complex.  Then `A` has a normalized dualizing complex, and there is a complex of
`𝒪_S`-modules with quasi-coherent cohomology which it gives on `S`.

## Main definitions

* `DCAG.Duality.topTildeComplex`: the complex on `S` given by a complex over `Γ(S, 𝒪_S)`.

## Main results

* `DCAG.Duality.exists_isNormalizedDualizingComplex_isTildeModelOnAnyModel_top`: the statement for
  `S`.
* `DCAG.Duality.exists_isNormalizedDualizingComplex_isTildeModelOnAnyModel_spec`: the statement for
  `Spec A`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe w w' u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Duality

variable {S : Scheme.{u}} [IsAffine S] [HasDerivedCategory.{w} S.Modules]

/-- The complex of sheaves on the affine scheme `S` given by a complex over `Γ(S, 𝒪_S)`. -/
def topTildeComplex (ω : DerivedCategory (ModuleCat.{u} Γ(S, ⊤))) : DerivedCategory S.Modules :=
  ((tilde.functor Γ(S, ⊤) ⋙
      Scheme.Modules.restrictFunctor (isAffineOpen_top S).isoSpec.hom) ⋙
    Scheme.Modules.restrictFunctor (Scheme.topIso S).inv).mapDerivedCategory.obj ω

/-- A complex `ω` over `Γ(S, 𝒪_S)` gives `topTildeComplex ω` on the open `⊤`. -/
theorem isTildeModelOnAnyModel_topTildeComplex
    (ω : DerivedCategory (ModuleCat.{u} Γ(S, ⊤))) :
    IsTildeModelOnAnyModel (topTildeComplex ω) ⊤ (isAffineOpen_top S) ω := by
  let := HasDerivedCategory.standard (⊤ : S.Opens).toScheme.Modules
  have h : (⊤ : S.Opens).ι ≫ (Scheme.topIso S).inv = 𝟙 _ := (Scheme.topIso S).hom_inv_id
  have e : ((tilde.functor Γ(S, ⊤) ⋙
        Scheme.Modules.restrictFunctor (isAffineOpen_top S).isoSpec.hom) ⋙
        Scheme.Modules.restrictFunctor (Scheme.topIso S).inv) ⋙
        Scheme.Modules.restrictFunctor (⊤ : S.Opens).ι ≅
      tilde.functor Γ(S, ⊤) ⋙
        Scheme.Modules.restrictFunctor (isAffineOpen_top S).isoSpec.hom :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        ((Scheme.Modules.restrictFunctorComp (⊤ : S.Opens).ι (Scheme.topIso S).inv).symm ≪≫
          Scheme.Modules.restrictFunctorCongr h ≪≫ Scheme.Modules.restrictFunctorId) ≪≫
      Functor.rightUnitor _
  exact ⟨(Dualizing.mapDerivedCategoryCompNatIso _ _ _ e).app ω⟩

/-- Let `S` be affine and locally Noetherian with `Γ(S, 𝒪_S)` local, and let `ω₀` be a dualizing
complex over `Γ(S, 𝒪_S)`.  Then there are a normalized dualizing complex `ω` over `Γ(S, 𝒪_S)` and a
complex on `S` with quasi-coherent cohomology which `ω` gives on `⊤`. -/
theorem exists_isNormalizedDualizingComplex_isTildeModelOnAnyModel_top [IsLocallyNoetherian S]
    [IsNoetherianRing Γ(S, ⊤)] [IsLocalRing Γ(S, ⊤)]
    (ω₀ : DerivedCategory (ModuleCat.{u} Γ(S, ⊤)))
    (hω₀ : Dualizing.IsDualizingComplex ω₀) :
    ∃ (ωS : quasiCoherentDerivedCategory S) (ω : DerivedCategory (ModuleCat.{u} Γ(S, ⊤))),
      Dualizing.IsNormalizedDualizingComplex.{u, u} ω ∧
      IsTildeModelOnAnyModel ωS.obj ⊤ (isAffineOpen_top S) ω := by
  obtain ⟨m, hm⟩ := Dualizing.exists_isNormalizedDualizingComplex_shift.{u, u} ω₀ hω₀
  refine ⟨⟨topTildeComplex (ω₀⟦-m⟧), fun i ↦ ?_⟩, ω₀⟦-m⟧, hm,
    isTildeModelOnAnyModel_topTildeComplex _⟩
  exact isQuasicoherent_homology_of_hasDualizingModelOn_cover (fun _ : Unit ↦ (⊤ : S.Opens))
    (fun _ ↦ isAffineOpen_top S) (by simp)
    (fun _ ↦ hasDualizingModelOn_of_isTildeModelOnAnyModel hm.1
      (isTildeModelOnAnyModel_topTildeComplex _)) i

/-- Let `A` be a Noetherian local ring with a dualizing complex.  Then there are a normalized
dualizing complex `ω` over `Γ(Spec A, 𝒪)` and a complex on `Spec A` with quasi-coherent cohomology
which `ω` gives on `⊤`. -/
theorem exists_isNormalizedDualizingComplex_isTildeModelOnAnyModel_spec (A : Type u) [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A]
    [HasDerivedCategory.{w} (Spec (CommRingCat.of A)).Modules]
    [hA : HasDerivedCategory.{w'} (ModuleCat.{u} A)]
    (hdual : ∃ K : DerivedCategory (ModuleCat.{u} A), Dualizing.IsDualizingComplex K) :
    letI : IsNoetherianRing Γ(Spec (CommRingCat.of A), ⊤) :=
      IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
    letI : IsLocalRing Γ(Spec (CommRingCat.of A), ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv.isLocalRing
    ∃ (ωS : quasiCoherentDerivedCategory (Spec (CommRingCat.of A)))
      (ω : DerivedCategory (ModuleCat.{u} Γ(Spec (CommRingCat.of A), ⊤))),
      Dualizing.IsNormalizedDualizingComplex.{u, u} ω ∧
      IsTildeModelOnAnyModel ωS.obj ⊤ (isAffineOpen_top (Spec (CommRingCat.of A))) ω := by
  obtain ⟨K, hK⟩ := (Dualizing.exists_isDualizingComplex_iff_of_models hA
    (HasDerivedCategory.standard (ModuleCat.{u} A))).mp hdual
  let : IsNoetherianRing Γ(Spec (CommRingCat.of A), ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  let e : A ≃+* Γ(Spec (CommRingCat.of A), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv
  let : IsLocalRing Γ(Spec (CommRingCat.of A), ⊤) := e.isLocalRing
  let : PreservesFiniteLimits
      (ModuleCat.extendScalars.{u, u, u} (e : A →+* Γ(Spec (CommRingCat.of A), ⊤))) :=
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat'.{u, u} _
      (RingHom.Flat.of_bijective e.bijective)
  exact exists_isNormalizedDualizingComplex_isTildeModelOnAnyModel_top _
    (Dualizing.isDualizingComplex_of_ringEquiv e K hK)

end DCAG.Duality

end
