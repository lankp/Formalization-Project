/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentCohomologyUniformVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.CohomologyOverBaseUniverseLift
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageUniformBound
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperModuleCohomologyFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AlternatingCech.DiagonalComplementQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import Preliminaries.CohomologyOnSites.Cech.InjectivePresheafVanishing
public import Preliminaries.ModulesOnSites.Topologies.CoherentSectionUniverseLift
public import Preliminaries.ModulesOnSites.Stacks.Quasicoherent.SectionUniverseLiftDescent
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence

/-!
# A bound for the degree of the cohomology of quasi-coherent modules

## References

* [Stacks Project, Tag 073G](https://stacks.math.columbia.edu/tag/073G)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite DCAG.Cohomology.SiteModules

attribute [local instance] instPreservesFiniteLimitsModuleCatRestrictScalars
  instPreservesFiniteColimitsModuleCatRestrictScalars

universe u w

namespace AlgebraicGeometry.Space

variable (A : Type u) [CommRing A] (B : BigFppfSite.{u}) (hA : B.Contains (Spec (.of A)))

/-- Let `g : X ⟶ V` be quasi-compact and quasi-separated, `V` affine and `𝓕` quasi-coherent. If
`R^q g_* 𝓕 = 0`, then the `q`-th right derived functor of `𝓕 ↦ (g_* 𝓕)(V)` is zero at `𝓕`. -/
private theorem isZero_rightDerived_modulePushforward_comp_evaluation
    {V : BigFppfOver B (Spec (.of A)) hA}
    (hV : IsAffine ((BigFppfOver.toScheme B (Spec (.of A)) hA).obj V))
    {X : AlgebraicSpaces B (Spec (.of A)) hA} (g : X ⟶ schemeSpace V)
    (hgqc : IsQuasiCompact B (Spec (.of A)) hA g.hom)
    (hgqs : IsQuasiSeparated B (Spec (.of A)) hA g.hom)
    (F : Modules.{u, u} B (Spec (.of A)) hA X.1 X.2) (hF : F.IsQuasicoherentOnSite) (q : ℕ)
    (h : have := hasInjectiveResolutions_modules B (Spec (.of A)) hA X.1 X.2
      IsZero (((modulePushforward B (Spec (.of A)) hA g).rightDerived q).obj F)) :
    have := hasInjectiveResolutions_modules B (Spec (.of A)) hA X.1 X.2
    IsZero (((modulePushforward B (Spec (.of A)) hA g ⋙ SheafOfModules.evaluation.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B (Spec (.of A)) hA
        (schemeSpace V).1 (schemeSpace V).2).O)
      (op (idEtaleChart B (Spec (.of A)) hA V))).rightDerived q).obj F) := by
  have := hasInjectiveResolutions_modules B (Spec (.of A)) hA X.1 X.2
  have := enoughInjectives_modules B (Spec (.of A)) hA (schemeSpace V).1 (schemeSpace V).2
  refine IsZero.of_iso ((SheafOfModules.evaluation.{u} _ _).map_isZero h)
    (evaluationRightDerivedIso B (Spec (.of A)) hA
      (isTerminalIdEtaleChart B (Spec (.of A)) hA V) g F (fun p n hn ↦ ?_) q)
  have : F.IsQuasicoherentOnSite := hF
  exact isZero_rightDerived_evaluation_of_isAffineChart B (Spec (.of A)) hA _ _ _
    (isQuasicoherentOnSite_rightDerived_modulePushforward' B (Spec (.of A)) hA g hgqc hgqs F p)
    (idEtaleChart B (Spec (.of A)) hA V) hV n hn

/-- Let `g : X ⟶ V` be a morphism to a scheme. If the `q`-th right derived functor of
`𝓕 ↦ (g_* 𝓕)(V)` is zero at `𝓕`, then `Hᑫ(X, 𝓕) = 0`. -/
private theorem isZero_rightDerived_globalSections_of_isZero_modulePushforward_comp_evaluation
    {V : BigFppfOver B (Spec (.of A)) hA}
    {X : AlgebraicSpaces B (Spec (.of A)) hA} (g : X ⟶ schemeSpace V)
    (F : Modules.{u, u} B (Spec (.of A)) hA X.1 X.2) (q : ℕ)
    (h : have := hasInjectiveResolutions_modules B (Spec (.of A)) hA X.1 X.2
      IsZero (((modulePushforward B (Spec (.of A)) hA g ⋙ SheafOfModules.evaluation.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B (Spec (.of A)) hA
          (schemeSpace V).1 (schemeSpace V).2).O)
        (op (idEtaleChart B (Spec (.of A)) hA V))).rightDerived q).obj F)) :
    have := hasInjectiveResolutions_modules B (Spec (.of A)) hA X.1 X.2
    IsZero (((globalSectionsFunctor.{u + 1, u, u, u}
      (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B (Spec (.of A)) hA X.1 X.2).O)).rightDerived q).obj F) := by
  have := hasInjectiveResolutions_modules B (Spec (.of A)) hA X.1 X.2
  let g' : X ⟶ ⟨yoneda.obj V, isAlgebraicSpace_yoneda B (Spec (.of A)) hA V⟩ := g
  have := modulePushforward_additive B (Spec (.of A)) hA g'
  let O := DCAG.SheafOfModules.Tensor.ringSheaf
    (smallEtaleRingedSite B (Spec (.of A)) hA (yoneda.obj V)
      (isAlgebraicSpace_yoneda B (Spec (.of A)) hA V)).O
  have : (SheafOfModules.evaluation.{u} O
    (op (idEtaleChart B (Spec (.of A)) hA V))).Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  have : (ModuleCat.restrictScalars.{u + 1} (baseRingHom A B hA X.1 X.2)).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  let E := ModuleCat.restrictScalars.{u} (idEtaleChartBaseRingHom V) ⋙
    ModuleCat.uliftFunctor.{u + 1} A
  have : E.PreservesHomology := Functor.preservesHomologyOfExact _
  let Q := modulePushforward B (Spec (.of A)) hA g' ⋙
    SheafOfModules.evaluation.{u} O (op (idEtaleChart B (Spec (.of A)) hA V))
  let Γ := globalSectionsFunctor.{u + 1, u, u, u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B (Spec (.of A)) hA X.1 X.2).O)
  have e₁ := (Functor.rightDerivedCompIso Γ
    (ModuleCat.restrictScalars.{u + 1} (baseRingHom A B hA X.1 X.2)) q).app F
  have e₂ := (Functor.rightDerivedIsoOfNatIso
    (F := Γ ⋙ ModuleCat.restrictScalars.{u + 1} (baseRingHom A B hA X.1 X.2)) (G := Q ⋙ E)
    (globalSectionsOverBaseIso V g') q).app F
  have h₃ : IsZero (((Q ⋙ E).rightDerived q).obj F) :=
    (E.map_isZero h).of_iso ((Functor.rightDerivedCompIso Q E q).app F)
  have h₁ := (h₃.of_iso e₂).of_iso e₁.symm
  rw [ModuleCat.isZero_iff_subsingleton] at h₁ ⊢
  exact h₁

variable (X : (BigFppfOver B (Spec (.of A)) hA)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B (Spec (.of A)) hA X)

/-- For a quasi-compact and quasi-separated algebraic space over an affine scheme there is an `N`
such that `Hᑫ(X, 𝓕) = 0` for all quasi-coherent `𝓕` and all `q ≥ N`. -/
theorem exists_forall_isZero_rightDerived_globalSections_of_qcqs
    (hqc : IsQuasiCompactSpace B (Spec (.of A)) hA X)
    (hqs : IsAbsolutelyQuasiSeparated B (Spec (.of A)) hA X) :
    have := hasInjectiveResolutions_modules B (Spec (.of A)) hA X hX
    ∃ N : ℕ, ∀ F : Modules.{u, u} B (Spec (.of A)) hA X hX, F.IsQuasicoherentOnSite →
      ∀ q, N ≤ q → IsZero (((globalSectionsFunctor.{u + 1, u, u, u}
        (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B (Spec (.of A)) hA X hX).O)).rightDerived q).obj F) := by
  intro
  let V : BigFppfOver B (Spec (.of A)) hA := Over.mk (𝟙 (B.obj hA))
  let Y : AlgebraicSpaces B (Spec (.of A)) hA :=
    ⟨yoneda.obj V, isAlgebraicSpace_yoneda B (Spec (.of A)) hA V⟩
  let X' : AlgebraicSpaces B (Spec (.of A)) hA := ⟨X, hX⟩
  let g : X' ⟶ Y := ObjectProperty.homMk ((isTerminalYonedaTerminalObj B (Spec (.of A)) hA).from X)
  have hV : IsAffine ((BigFppfOver.toScheme B (Spec (.of A)) hA).obj V) := by
    change IsAffine (Spec (.of A))
    infer_instance
  have hgqc : IsQuasiCompact B (Spec (.of A)) hA g.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B (Spec (.of A)) hA Y.2
      (isAbsolutelyQuasiSeparated_yoneda_obj B (Spec (.of A)) hA V
        (by change QuasiSeparatedSpace (Spec (.of A)); infer_instance)) hqc g.hom
  have hgqs : IsQuasiSeparated B (Spec (.of A)) hA g.hom :=
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B (Spec (.of A)) hA hX hqs g.hom
  obtain ⟨N, hN⟩ := exists_forall_isZero_rightDerived_modulePushforward_of_qcqs B (Spec (.of A)) hA
    g hgqc hgqs (isQuasiCompactSpace_yoneda_of_isAffine B (Spec (.of A)) hA V hV)
  refine ⟨N, fun F hF q hq ↦ ?_⟩
  exact isZero_rightDerived_globalSections_of_isZero_modulePushforward_comp_evaluation A B hA g F q
    (isZero_rightDerived_modulePushforward_comp_evaluation A B hA hV g hgqc hgqs F hF q
      (hN Y X' (𝟙 Y) (𝟙 X') g IsPullback.of_id_fst F hF q hq))

end AlgebraicGeometry.Space
