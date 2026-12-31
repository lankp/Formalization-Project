/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FormalFunctionsGeometricStalkLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyIdealQuotientBaseChange
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GrothendieckExistence.HomBijection.CohomologyAdicUniformBoundsSpace
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GrothendieckExistence.HomBijection.FormalFunctionsAdicLimit
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageGeometricStalkCohomology
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperHigherDirectImageCoherent
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.ProperPullbackSquare

/-!
# The theorem on formal functions at a geometric point

Let `f : X ⟶ Y` be a proper morphism to a locally Noetherian algebraic space, `F` a coherent module
on `X` and `ȳ` a geometric point of `Y`. With `X_n = Spec (𝒪_{Y, ȳ} / 𝔪 ⁿ) ×_Y X` and the inverse
image `F_n` of `F` on `X_n`, the completion of `(R ᵖ f_* F)_ȳ` is the limit of the `H ᵖ (X_n, F_n)`.
By flat base change the stalk is the cohomology of `F` on `Spec 𝒪_{Y, ȳ} ×_Y X`, which reduces the
theorem to an affine base.

## References

* [Stacks Project, Tag 08B1](https://stacks.math.columbia.edu/tag/08B1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits IsLocalRing
open DCAG.AdicTowerComparison DCAG.IntertwinedFiltration

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace DCAG.AdicTowerComparison

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]

/-- The property `CompletionIsoLimitOfQuotients` passes along an isomorphism of modules `N ≅ M`. -/
theorem CompletionIsoLimitOfQuotients.of_linearEquiv {I : Ideal A} {N : Type*} [AddCommGroup N]
    [Module A N] {Q : ℕ → Type*} [∀ n, AddCommGroup (Q n)] [∀ n, Module A (Q n)]
    {U : ∀ m n : ℕ, m ≤ n → Q n →ₗ[A] Q m} {ρ : ∀ n, N →ₗ[A] Q n}
    (h : CompletionIsoLimitOfQuotients I N Q U ρ) (Φ : N ≃ₗ[A] M) :
    CompletionIsoLimitOfQuotients I M Q U (fun n ↦ ρ n ∘ₗ Φ.symm.toLinearMap) := by
  obtain ⟨e, he⟩ := h
  refine ⟨((AdicCompletion.congr I Φ.symm).restrictScalars A).trans e, fun n x ↦ ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, AdicCompletion.congr_apply,
    AdicCompletion.map_of, he]
  rfl

/-- The property `CompletionIsoLimitOfQuotients` passes along isomorphisms of modules `N ≅ M` and
`Q n ≅ P n`, with the transported transition maps. -/
theorem CompletionIsoLimitOfQuotients.of_linearEquiv_of_towerEquiv {I : Ideal A} {N : Type*}
    [AddCommGroup N] [Module A N] {Q : ℕ → Type*} [∀ n, AddCommGroup (Q n)] [∀ n, Module A (Q n)]
    {P : ℕ → Type*} [∀ n, AddCommGroup (P n)] [∀ n, Module A (P n)]
    {U : ∀ m n : ℕ, m ≤ n → Q n →ₗ[A] Q m} {ρ : ∀ n, N →ₗ[A] Q n}
    (h : CompletionIsoLimitOfQuotients I N Q U ρ) (Φ : N ≃ₗ[A] M) (e : ∀ n, Q n ≃ₗ[A] P n) :
    CompletionIsoLimitOfQuotients I M P
      (fun m n h ↦ (e m).toLinearMap ∘ₗ U m n h ∘ₗ (e n).symm.toLinearMap)
      (fun n ↦ (e n).toLinearMap ∘ₗ ρ n ∘ₗ Φ.symm.toLinearMap) :=
  (h.of_linearEquiv Φ).of_towerIso e (fun m n h x ↦ by simp) (fun n x ↦ rfl)

end DCAG.AdicTowerComparison

namespace AlgebraicGeometry.Space

attribute [local instance] hasInjectiveResolutions_modules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  (f : X ⟶ Y) (y : GeometricPoint B S hS Y.1)
  (hY : HasEtaleLocalProperty B S hS Y.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))

/-! ### The ring of functions on `Spec 𝒪_{Y, ȳ}` -/

/-- The ring of functions on `Spec 𝒪_{Y, ȳ}` is local. -/
instance isLocalRing_etaleLocalRingSpecFunctions :
    IsLocalRing Γ((BigFppfOver.toScheme B S hS).obj (etaleLocalRingSpecObject (y := y) hY), ⊤) :=
  have := isLocalRing_etaleLocalRing B S hS Y.1 Y.2 y
  have : Nontrivial Γ((BigFppfOver.toScheme B S hS).obj
      (etaleLocalRingSpecObject (y := y) hY), ⊤) :=
    (etaleLocalRingSpecFunctionsEquiv y hY).toEquiv.nontrivial
  IsLocalRing.of_surjective' (etaleLocalRingSpecFunctionsEquiv y hY).symm.toRingHom
    (etaleLocalRingSpecFunctionsEquiv y hY).symm.surjective

/-- The ring of functions on `Spec 𝒪_{Y, ȳ}` is Noetherian if `Y` is locally Noetherian. -/
theorem isNoetherianRing_etaleLocalRingSpecFunctions :
    IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj
      (etaleLocalRingSpecObject (y := y) hY), ⊤) :=
  have := isNoetherianRing_etaleLocalRing_of_isLocallyNoetherian B S hS Y.1 Y.2 hY y
  isNoetherianRing_of_ringEquiv _ (etaleLocalRingSpecFunctionsEquiv y hY).symm

/-! ### The base change `X' = Spec 𝒪_{Y, ȳ} ×_Y X` -/

/-- The projection `Spec 𝒪_{Y, ȳ} ×_Y X ⟶ Spec 𝒪_{Y, ȳ}`. -/
abbrev geometricBaseChangeFst :
    geometricBaseChange f y hY ⟶ schemeSpace (etaleLocalRingSpecObject (y := y) hY) :=
  pullback.fst (schemeSpaceMap (etaleLocalRingSpecToChart (y := y) hY))
    (geometricChartProjection f y)

variable {f}

/-- If `f` is proper, then so is `U₀ ×_Y X ⟶ U₀`, for the affine neighbourhood `U₀` of `ȳ`. -/
theorem isProper_geometricChartProjection (hf : IsProper B S hS f.hom) :
    IsProper B S hS (geometricChartProjection f y).hom :=
  isProper_of_isPullback B S hS
    (chartBaseChangeSpace B S hS f (affineEtaleNeighborhood Y y).chart).2
    X.2 (isAlgebraicSpace_yoneda B S hS _) Y.2
    (isPullback_chartBaseChangeProjection B S hS f (affineEtaleNeighborhood Y y).chart).flip hf

/-- If `f` is proper, then so is `Spec 𝒪_{Y, ȳ} ×_Y X ⟶ Spec 𝒪_{Y, ȳ}`. -/
theorem isProper_geometricBaseChangeFst (hf : IsProper B S hS f.hom) :
    IsProper B S hS (geometricBaseChangeFst f y hY).hom :=
  isProper_of_isPullback B S hS (geometricBaseChange f y hY).2
    (chartBaseChangeSpace B S hS f (affineEtaleNeighborhood Y y).chart).2
    (isAlgebraicSpace_yoneda B S hS _) (isAlgebraicSpace_yoneda B S hS _)
    (AlgebraicSpaces.isPullback_hom _ _ _ (IsPullback.of_hasPullback
      (schemeSpaceMap (etaleLocalRingSpecToChart (y := y) hY)) (geometricChartProjection f y))).flip
    (isProper_geometricChartProjection y hf)

/-- An algebraic space locally of finite type over a locally Noetherian scheme is locally
Noetherian. -/
private theorem fact_hasEtaleLocalProperty_isLocallyNoetherian {Z : AlgebraicSpaces B S hS}
    {W : BigFppfOver B S hS} [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj W)]
    (g : Z ⟶ schemeSpace W) (hg : IsLocallyOfFiniteType B S hS g.hom) :
    Fact (HasEtaleLocalProperty B S hS Z.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T)) :=
  ⟨isLocallyNoetherian_of_isLocallyOfFiniteType B S hS Z.2 (isAlgebraicSpace_yoneda B S hS W)
    g.hom hg (hasEtaleLocalProperty_of_representable B S hS _ _ _ (Iso.refl _) inferInstance)⟩

/-- The inverse image of a coherent module on `Spec 𝒪_{Y, ȳ} ×_Y X` is coherent. -/
theorem isCoherent_geometricBaseChangeModule (hf : IsProper B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : IsCoherent B S hS X.1 X.2 F) :
    IsCoherent B S hS _ _ (geometricBaseChangeModule f y hY F) := by
  let V := (affineEtaleNeighborhood Y y).chart
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS Y.1).obj V)) := isLocallyNoetherian_chart B S hS hY V
  have := fact_hasEtaleLocalProperty_isLocallyNoetherian
    (W := (SmallEtale.toOver B S hS Y.1).obj V) (chartBaseChangeProjection B S hS f V)
    (isProper_geometricChartProjection y hf).2.1.1
  have hG : IsCoherent B S hS _ _ ((chartBaseChangeModulePullback B S hS f V).obj F) :=
    isCoherent_of_iso B S hS _
      ((modulePullbackIsoEtaleModulePullback B S hS (chartBaseChangeInclusion B S hS f V)
        (isEtale_chartBaseChangeInclusion B S hS f V)).app F)
      (isCoherent_modulePullback B S hS (chartBaseChangeInclusion B S hS f V) F hF)
  have := isNoetherianRing_etaleLocalRingModel (y := y) hY
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj
      (etaleLocalRingSpecObject (y := y) hY)) :=
    inferInstanceAs (IsLocallyNoetherian (Spec _))
  have := fact_hasEtaleLocalProperty_isLocallyNoetherian (geometricBaseChangeFst f y hY)
    (isProper_geometricBaseChangeFst y hY hf).2.1.1
  exact isCoherent_modulePullback B S hS _ _ hG

/-- The inverse image of a quasi-coherent module on `Spec 𝒪_{Y, ȳ} ×_Y X` is quasi-coherent. -/
theorem isQuasicoherentOnSite_geometricBaseChangeModule (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) :
    (geometricBaseChangeModule f y hY F).IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS _ _
    (isQuasicoherentOnSite_etaleModulePullback B S hS
      (chartBaseChangeInclusion B S hS f (affineEtaleNeighborhood Y y).chart)
      (isEtale_chartBaseChangeInclusion B S hS f (affineEtaleNeighborhood Y y).chart) F hF)

/-! ### The infinitesimal neighbourhoods `X_n` -/

variable (f)

/-- The infinitesimal neighbourhood `X_n = Spec (𝒪_{Y, ȳ} / 𝔪 ⁿ) ×_Y X` of the geometric fibre. -/
abbrev geometricInfinitesimalNeighbourhood (n : ℕ) : AlgebraicSpaces B S hS :=
  idealQuotientBaseChange B S hS (maximalIdeal Γ((BigFppfOver.toScheme B S hS).obj
    (etaleLocalRingSpecObject (y := y) hY), ⊤) ^ n) (geometricBaseChangeFst f y hY)

/-- The inverse image `F_n` of `F` on `X_n`. -/
abbrev geometricInfinitesimalNeighbourhoodModule (F : Modules.{u, u} B S hS X.1 X.2) (n : ℕ) :
    Modules.{u, u} B S hS (geometricInfinitesimalNeighbourhood f y hY n).1
      (geometricInfinitesimalNeighbourhood f y hY n).2 :=
  idealQuotientBaseChangeModule B S hS _ (geometricBaseChangeFst f y hY)
    (geometricBaseChangeModule f y hY F)

/-- The space `X_n` is the fibre product of `Spec (𝒪_{Y, ȳ} / 𝔪 ⁿ)` and `X` over `Y`. -/
theorem isPullback_geometricInfinitesimalNeighbourhood (n : ℕ) :
    IsPullback
      (pullback.snd (schemeSpaceMap (idealQuotientSpecMap B S hS
          (maximalIdeal Γ((BigFppfOver.toScheme B S hS).obj
            (etaleLocalRingSpecObject (y := y) hY), ⊤) ^ n))) (geometricBaseChangeFst f y hY) ≫
        pullback.snd (schemeSpaceMap (etaleLocalRingSpecToChart (y := y) hY))
          (geometricChartProjection f y) ≫
        chartBaseChangeInclusion B S hS f (affineEtaleNeighborhood Y y).chart)
      (pullback.fst (schemeSpaceMap (idealQuotientSpecMap B S hS
          (maximalIdeal Γ((BigFppfOver.toScheme B S hS).obj
            (etaleLocalRingSpecObject (y := y) hY), ⊤) ^ n))) (geometricBaseChangeFst f y hY))
      f
      (schemeSpaceMap (idealQuotientSpecMap B S hS (maximalIdeal Γ((BigFppfOver.toScheme
          B S hS).obj (etaleLocalRingSpecObject (y := y) hY), ⊤) ^ n)) ≫
        schemeSpaceMap (etaleLocalRingSpecToChart (y := y) hY) ≫
        chartToSpace B S hS Y (affineEtaleNeighborhood Y y).chart) :=
  (IsPullback.of_hasPullback _ _).flip.paste_horiz ((IsPullback.of_hasPullback _ _).flip.paste_horiz
    (isPullback_chartBaseChangeInclusion B S hS f (affineEtaleNeighborhood Y y).chart))

/-- The cohomology `H ᵖ (X_n, F_n)` as a module over the functions on `Spec 𝒪_{Y, ȳ}`. -/
abbrev geometricInfinitesimalNeighbourhoodCohomology (F : Modules.{u, u} B S hS X.1 X.2) (p n : ℕ) :
    ModuleCat.{u + 1} Γ((BigFppfOver.toScheme B S hS).obj
      (etaleLocalRingSpecObject (y := y) hY), ⊤) :=
  cohomologyRes (idealQuotientBaseChangeRingHom B S hS _ (geometricBaseChangeFst f y hY)) p
    (geometricInfinitesimalNeighbourhoodModule f y hY F n)

/-- With `X' = Spec 𝒪_{Y, ȳ} ×_Y X` and the inverse image `F'` of `F`, the isomorphism
`H ᵖ (X', F' / 𝔪 ⁿ F') ≅ H ᵖ (X_n, F_n)`. -/
def geometricInfinitesimalNeighbourhoodCohomologyEquiv (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) (p n : ℕ) :
    cohomologyIdealQuotient
        (baseFunctionsToGlobalSections B S hS (geometricBaseChangeFst f y hY))
        (geometricBaseChangeModule f y hY F) (maximalIdeal _) p n ≃ₗ[Γ((BigFppfOver.toScheme
          B S hS).obj (etaleLocalRingSpecObject (y := y) hY), ⊤)]
      geometricInfinitesimalNeighbourhoodCohomology f y hY F p n :=
  cohomologyIdealQuotientBaseChangeEquiv B S hS _ (geometricBaseChangeFst f y hY)
    (geometricBaseChangeModule f y hY F) (isQuasicoherentOnSite_geometricBaseChangeModule y hY F hF)
    p

/-- The map `H ᵖ (X_n, F_n) ⟶ H ᵖ (X_m, F_m)` for `m ≤ n`. -/
def geometricInfinitesimalNeighbourhoodTransition (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) (p : ℕ) (m n : ℕ) (h : m ≤ n) :
    geometricInfinitesimalNeighbourhoodCohomology f y hY F p n →ₗ[Γ((BigFppfOver.toScheme
      B S hS).obj (etaleLocalRingSpecObject (y := y) hY), ⊤)]
      geometricInfinitesimalNeighbourhoodCohomology f y hY F p m :=
  (geometricInfinitesimalNeighbourhoodCohomologyEquiv f y hY F hF p m).toLinearMap ∘ₗ
    cohomologyIdealQuotientTr _ _ _ p h ∘ₗ
    (geometricInfinitesimalNeighbourhoodCohomologyEquiv f y hY F hF p n).symm.toLinearMap

/-- The map `(R ᵖ f_* F)_ȳ ⟶ H ᵖ (X_n, F_n)`. -/
def geometricInfinitesimalNeighbourhoodProj (hf : IsProper B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) (p n : ℕ) :
    (ModuleCat.restrictScalars (etaleLocalRingSpecFunctionsEquiv y hY).toRingHom).obj
      (geometricModuleStalk B S hS Y y (moduleHigherPushforward B S hS f F p)) →ₗ[Γ(
      (BigFppfOver.toScheme B S hS).obj (etaleLocalRingSpecObject (y := y) hY), ⊤)]
      geometricInfinitesimalNeighbourhoodCohomology f y hY F p n :=
  haveI := hF
  (geometricInfinitesimalNeighbourhoodCohomologyEquiv f y hY F hF p n).toLinearMap ∘ₗ
    cohomologyIdealQuotientProj _ _ _ p n ∘ₗ
    (geometricStalkCohomologyLinearEquiv y hY hf.2.1.2 (isQuasiSeparated_of_isSeparated B S hS hf.1)
      F p).symm.toLinearMap

/-- Let `f : X ⟶ Y` be proper, `Y` locally Noetherian and `F` coherent. Then the maps
`(R ᵖ f_* F)_ȳ ⟶ H ᵖ (X_n, F_n)` induce an isomorphism of the completion of `(R ᵖ f_* F)_ȳ` with
`lim_n H ᵖ (X_n, F_n)`. -/
theorem completionIsoLimitOfQuotients_geometricStalk (hf : IsProper B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : IsCoherent B S hS X.1 X.2 F) (p : ℕ) :
    CompletionIsoLimitOfQuotients (maximalIdeal Γ((BigFppfOver.toScheme B S hS).obj
        (etaleLocalRingSpecObject (y := y) hY), ⊤))
      ((ModuleCat.restrictScalars (etaleLocalRingSpecFunctionsEquiv y hY).toRingHom).obj
        (geometricModuleStalk B S hS Y y (moduleHigherPushforward B S hS f F p)))
      (fun n ↦ geometricInfinitesimalNeighbourhoodCohomology f y hY F p n)
      (geometricInfinitesimalNeighbourhoodTransition f y hY F hF.toIsQuasicoherentOnSite p)
      (geometricInfinitesimalNeighbourhoodProj f y hY hf F hF.toIsQuasicoherentOnSite p) := by
  have := isNoetherianRing_etaleLocalRingSpecFunctions y hY
  have : IsCoherent B S hS _ _ (geometricBaseChangeModule f y hY F) :=
    isCoherent_geometricBaseChangeModule y hY hf F hF
  have hlim : CompletionIsoLimitOfQuotients _ _ _ _
      (cohomologyIdealQuotientProj (baseFunctionsToGlobalSections B S hS
        (geometricBaseChangeFst f y hY)) (geometricBaseChangeModule f y hY F) (maximalIdeal _) p) :=
    ⟨formalFunctionsEquivOfIsAffine (RingEquiv.refl _) (geometricBaseChangeFst f y hY)
      (isProper_geometricBaseChangeFst y hY hf) _ (fun _ ↦ rfl) _ _ p, fun _ _ ↦ rfl⟩
  exact hlim.of_linearEquiv_of_towerEquiv (geometricStalkCohomologyLinearEquiv y hY hf.2.1.2
      (isQuasiSeparated_of_isSeparated B S hS hf.1) F p)
    (geometricInfinitesimalNeighbourhoodCohomologyEquiv f y hY F hF.toIsQuasicoherentOnSite p)

/-- The ideal `𝔪 ⁿ` annihilates `H ᵖ (X_n, F_n)`. -/
theorem geometricInfinitesimalNeighbourhoodCohomology_smul_eq_zero
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) (p n : ℕ)
    (a : Γ((BigFppfOver.toScheme B S hS).obj (etaleLocalRingSpecObject (y := y) hY), ⊤))
    (ha : a ∈ maximalIdeal _ ^ n) (x : geometricInfinitesimalNeighbourhoodCohomology f y hY F p n) :
    a • x = 0 := by
  rw [← (geometricInfinitesimalNeighbourhoodCohomologyEquiv f y hY F hF p n).apply_symm_apply x,
    ← map_smul]
  have h := pow_smul_top_cohomologyIdealQuotient (baseFunctionsToGlobalSections B S hS
    (geometricBaseChangeFst f y hY)) (geometricBaseChangeModule f y hY F) (maximalIdeal _) p n
  rw [(Submodule.eq_bot_iff _).1 h _ (Submodule.smul_mem_smul ha Submodule.mem_top), map_zero]

end AlgebraicGeometry.Space

