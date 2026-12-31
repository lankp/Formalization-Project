/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NoetherianCoherator/InjectiveRestrictionUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentAbelian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentHomColimitChartDescent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeMap
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GlobalSectionsTerminalChart
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperRepresentableDirectImageCoherence
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingClosedSubspaces
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealGeometricStalk
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctions
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.AnnihilatedByIdealPower
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ModulesOnSpaces
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceFromQuasicoherentIdeal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartwiseIsomorphismDetection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteDirectImageChartFiniteness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedIdealSheafOfClosedSet
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.TerminalAffineChartIso
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.NoetherianDerivedEquivalence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.NoetherianCoherator.DerivedPushforwardBound
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.NoetherianCoherator.EtaleRestrictionInjective
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.NoetherianCoherator.RestrictionAcyclicity
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Schemes.IdealSheafComapMul
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageHigherRank
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.NoetherianAffineScheme
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceIrreducible
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRestriction
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.ChowLemmaAffineBase
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperClosedSubsetUnion
import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.LeftGradedModule

/-!
# Sections of injective quasi-coherent modules extend from open subspaces

Let `N` be an injective quasi-coherent module on a Noetherian affine algebraic space `V` and `k : P
⟶ V` a quasi-compact open subspace. A section of `N` over `P` extends to a power of the ideal of the
complement of `P`, and by injectivity to `V`. So `N ⟶ k_*(N|_P)` is an epimorphism after a direct
image to an affine algebraic space.

## Main results

* `AlgebraicGeometry.Space.epi_of_forall_unit_lift`: a morphism to a quasi-coherent module on
  an affine algebraic space is an epimorphism if all sections lift.
* `AlgebraicGeometry.Space.exists_etaleModulePullback_map_eq_of_injective`: sections of injective
  quasi-coherent modules extend from open subspaces.
* `AlgebraicGeometry.Space.restrictionUnitPushforwardEpi_of_injective`: an injective quasi-coherent
  module on a Noetherian affine scheme satisfies `RestrictionUnitPushforwardEpi`.

## References

* [Stacks Project, Tag 07UM](https://stacks.math.columbia.edu/tag/07UM)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-- Let `L ⊣ R` and `L' ⊣ R'` be adjunctions with `L' O ≅ X`. If every morphism `L X ⟶ L N` is `L s`
for some `s : X ⟶ N`, then every morphism `O ⟶ R' (R (L N))` factors through `R'` of the unit `N ⟶ R
(L N)`. -/
theorem exists_comp_map_unit_eq_of_forall_exists_map_eq {C D E : Type*} [Category C]
    [Category D] [Category E] {L' : C ⥤ D} {R' : D ⥤ C} (adj' : L' ⊣ R') {L : D ⥤ E}
    {R : E ⥤ D} (adj : L ⊣ R) {O : C} {X N : D} (c : L'.obj O ≅ X)
    (H : ∀ u : L.obj X ⟶ L.obj N, ∃ s : X ⟶ N, L.map s = u)
    (t : O ⟶ R'.obj (R.obj (L.obj N))) :
    ∃ r : O ⟶ R'.obj N, r ≫ R'.map (adj.unit.app N) = t := by
  obtain ⟨s, hs⟩ := H ((adj.homEquiv _ _).symm (c.inv ≫ (adj'.homEquiv _ _).symm t))
  have hs' : s ≫ adj.unit.app N = c.inv ≫ (adj'.homEquiv _ _).symm t := by
    have h := congrArg (adj.homEquiv _ _) hs
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit] at h
    rw [← h]
    exact adj.unit.naturality s
  refine ⟨adj'.homEquiv _ _ (c.hom ≫ s), ?_⟩
  rw [← Adjunction.homEquiv_naturality_right, Category.assoc, hs', Iso.hom_inv_id_assoc]
  exact Equiv.apply_symm_apply _ t

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism to a quasi-coherent module that is surjective on sections over a terminal affine
chart is surjective on sections over every affine chart. -/
theorem surjective_val_app_of_surjective_val_app_isTerminal (Y : AlgebraicSpaces B S hS)
    {M N : Modules.{u, u} B S hS Y.1 Y.2} (hN : N.IsQuasicoherentOnSite) (φ : M ⟶ N)
    {V₀ : SmallEtale B S hS Y.1} (hV₀ : IsTerminal V₀) (hV₀aff : IsAffineChart B S hS Y.1 V₀)
    (V : SmallEtale B S hS Y.1) (hV : IsAffineChart B S hS Y.1 V)
    (h : Function.Surjective (φ.val.app (op V₀)).hom) :
    Function.Surjective (φ.val.app (op V)).hom := by
  let f : V ⟶ V₀ := hV₀.from V
  let _ := chartAlgebra (hF := Y.2) f
  have hcomp : Function.Surjective
      (fun z => (φ.val.app (op V)).hom (sectionsBaseChange M f z)) := by
    rw [show (fun z => (φ.val.app (op V)).hom (sectionsBaseChange M f z)) =
        fun z => sectionsBaseChange N f
          (LinearMap.lTensor (chartRing B S hS Y.1 Y.2 V) (φ.val.app (op V₀)).hom z) from
      funext (app_sectionsBaseChange φ f)]
    exact (bijective_sectionsBaseChange_of_isQuasicoherentOnSite B S hS Y.1 Y.2 N hN hV₀aff hV
      f).2.comp (LinearMap.lTensor_surjective _ h)
  exact hcomp.of_comp

/-- Let `φ : M ⟶ Q` be a morphism of modules on an affine algebraic space, with `Q` quasi-coherent.
If every morphism `𝒪 ⟶ Q` factors through `φ`, then `φ` is an epimorphism. -/
theorem epi_of_forall_unit_lift (Y : AlgebraicSpaces B S hS) (hY : IsAffineSpace B S hS Y.1)
    {M Q : Modules.{u, u} B S hS Y.1 Y.2} (hQ : Q.IsQuasicoherentOnSite) (φ : M ⟶ Q)
    (h : ∀ t : SheafOfModules.unit
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O) ⟶ Q,
      ∃ r, r ≫ φ = t) :
    Epi φ := by
  obtain ⟨V₀, ⟨hV₀⟩, hV₀aff⟩ := exists_isTerminal_isAffine_chart B S hS Y hY
  have h₀ : Function.Surjective (φ.val.app (op V₀)).hom := by
    intro x
    obtain ⟨r, hr⟩ := h (Q.unitHomEquiv.symm
      ((DCAG.SheafOfModules.FiniteTypeKernel.sectionsEquivOfTerminal Q hV₀).symm x))
    refine ⟨DCAG.SheafOfModules.FiniteTypeKernel.sectionsEquivOfTerminal M hV₀
      (M.unitHomEquiv r), ?_⟩
    have h1 := congrArg (fun t =>
      DCAG.SheafOfModules.FiniteTypeKernel.sectionsEquivOfTerminal Q hV₀ (Q.unitHomEquiv t)) hr
    simp only [SheafOfModules.unitHomEquiv_comp_apply, Equiv.apply_symm_apply] at h1
    exact h1
  refine (modules_epi_iff_exists_covering B S hS _ _ φ).2 fun U s => ?_
  obtain ⟨R, hR, hRaff⟩ := isCoveringFamily_isAffineChart B S hS Y U
  refine ⟨Sieve.generate R, hR, fun V g hg => ?_⟩
  obtain ⟨Z, k, f, hf, rfl⟩ := hg
  obtain ⟨t, ht⟩ := surjective_val_app_of_surjective_val_app_isTerminal B S hS Y hQ φ hV₀ hV₀aff
    Z (hRaff hf) h₀ (Q.val.map f.op s)
  exact ⟨M.val.map k.op t, (PresheafOfModules.naturality_apply φ.val k.op t).trans
    ((congrArg (fun z => Q.val.map k.op z) ht).trans
      (PresheafOfModules.map_comp_apply Q.val f.op k.op s).symm)⟩

/-- Let `N` be an injective quasi-coherent module on a Noetherian algebraic space `X` and `U` the
complement of a closed subspace given by a quasi-coherent ideal. Every morphism `𝒪_U ⟶ N|_U` extends
to `𝒪_X ⟶ N`. -/
theorem exists_restrictToIdealComplement_map_eq_of_injective
    (X : AlgebraicSpaces B S hS) (hN : IsNoetherian B S hS X.1)
    (I : IdealSheaves B S hS X.1 X.2) (hIq : I.toSheafOfModules.IsQuasicoherentOnSite)
    (𝒩 : Modules.{u, u} B S hS X.1 X.2) (h𝒩 : 𝒩.IsQuasicoherentOnSite)
    (hinj : Injective (⟨𝒩, h𝒩⟩ : QuasicoherentSheaves.{u, u} B S hS X.1 X.2))
    (u : (restrictToIdealComplement B S hS X I).obj
        (SheafOfModules.unit
          (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) ⟶
      (restrictToIdealComplement B S hS X I).obj 𝒩) :
    ∃ s : SheafOfModules.unit
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) ⟶ 𝒩,
      (restrictToIdealComplement B S hS X I).map s = u := by
  have : Fact (HasEtaleLocalProperty B S hS X.1
    (fun V : Scheme.{u} => IsLocallyNoetherian V)) := ⟨hN.2.2⟩
  have hG := isCoherent_structureSheaf B S hS X.1 X.2
  obtain ⟨n, Ψ, hΨ⟩ := exists_homRestrict_eq B S hS X I
    (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X.1 X.2 I.toSheafOfModules hIq)
    _ 𝒩 u hN hIq h𝒩 hG
  have hq := isQuasicoherentOnSite_idealPowModule (B := B) (S := S) (hS := hS) (X := X) (I := I)
    (G := SheafOfModules.unit
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) hN hIq hG n
  let A : QuasicoherentSheaves.{u, u} B S hS X.1 X.2 := ⟨_, hq⟩
  let O : QuasicoherentSheaves.{u, u} B S hS X.1 X.2 :=
    ⟨_, SheafOfModules.isQuasicoherentOnSite_unit _⟩
  let ι' : A ⟶ O := ObjectProperty.homMk (idealPowModuleι I n _)
  have : Mono ι' := (ObjectProperty.ι _).mono_of_mono_map
    (show Mono (idealPowModuleι I n _) from inferInstance)
  let ψ := Injective.factorThru (ObjectProperty.homMk Ψ : A ⟶ ⟨𝒩, h𝒩⟩) ι'
  have hfac : idealPowModuleι I n _ ≫ ψ.hom = Ψ :=
    congrArg (fun f => f.hom) (Injective.comp_factorThru (ObjectProperty.homMk Ψ : A ⟶ ⟨𝒩, h𝒩⟩) ι')
  refine ⟨ψ.hom, ?_⟩
  rw [← hΨ, ← hfac]
  unfold homRestrict
  rw [Functor.map_comp, ← idealPowRestrictIso_hom, Iso.inv_hom_id_assoc]

/-- Two monomorphisms that factor through each other differ by an isomorphism. -/
private theorem exists_iso_of_fac_of_mono {C : Type*} [Category C] {P Q X : C} (k : P ⟶ X)
    (l : Q ⟶ X) [Mono k] [Mono l] (a : P ⟶ Q) (b : Q ⟶ P) (ha : a ≫ l = k) (hb : b ≫ k = l) :
    ∃ φ : P ≅ Q, φ.hom ≫ l = k :=
  ⟨{ hom := a
     inv := b
     hom_inv_id := by rw [← cancel_mono k, Category.assoc, hb, ha, Category.id_comp]
     inv_hom_id := by rw [← cancel_mono l, Category.assoc, ha, hb, Category.id_comp] }, ha⟩

/-- An open immersion `P ⟶ X` is isomorphic over `X` to the complement of the reduced closed
subspace on the complement of its image. -/
theorem exists_iso_idealComplement_of_isOpenImmersion (X : AlgebraicSpaces B S hS)
    {P : AlgebraicSpaces B S hS} (k : P ⟶ X) (hko : IsOpenImmersion B S hS k.hom) :
    ∃ (I : IdealSheaves B S hS X.1 X.2) (_ : I.toSheafOfModules.IsQuasicoherentOnSite)
      (φ : P ≅ idealComplement B S hS X I), φ.hom ≫ idealComplementι B S hS X I = k := by
  have hopen := isOpen_range_pointsMap_of_isOpenImmersion B S hS k.hom hko
  let I : IdealSheaves B S hS X.1 X.2 := reducedIdealSheaf B S hS X _ hopen.isClosed_compl
  have hunit : idealUnitLocus B S hS X I = Set.range (pointsMap B S hS P.1 k.hom) :=
    compl_injective (idealZeroLocus_reducedIdealSheaf B S hS X _ hopen.isClosed_compl)
  have hrange : Set.range (pointsMap B S hS (idealComplementSubfunctor B S hS X I).toFunctor
      (idealComplementSubfunctor B S hS X I).ι) = Set.range (pointsMap B S hS P.1 k.hom) := by
    rw [← hunit]
    exact range_pointsMap_ι_openSubspaceOfPoints B S hS _
  have hU := isOpenSubspace_idealComplementSubfunctor B S hS X I
  obtain ⟨a, ha⟩ := (factorsThrough_openSubspace_iff_points B S hS X.2 P.2 _ hU k.hom).2
    hrange.symm.le
  have : Mono k.hom := mono_of_isOpenImmersion B S hS k.hom hko
  have : Mono k := (ObjectProperty.ι _).mono_of_mono_map this
  have : Mono (idealComplementι B S hS X I) := (ObjectProperty.ι _).mono_of_mono_map
    (inferInstanceAs (Mono (idealComplementSubfunctor B S hS X I).ι))
  obtain ⟨b, hb⟩ := (factorsThrough_openSubspace_iff_points B S hS X.2 hU.1 (Subfunctor.range k.hom)
    (isOpenSubspace_subfunctorRange B S hS P.2 hko) (idealComplementSubfunctor B S hS X I).ι).2 (by
      rw [hrange]
      rintro _ ⟨y, rfl⟩
      refine ⟨pointsMap B S hS _ (Subfunctor.toRange k.hom) y, ?_⟩
      rw [← pointsMap_comp_apply, Subfunctor.toRange_ι])
  let a' : (idealComplementSubfunctor B S hS X I).toFunctor ⟶ P.1 :=
    b ≫ inv (Subfunctor.toRange k.hom)
  have ha' : a' ≫ k.hom = (idealComplementSubfunctor B S hS X I).ι := by
    calc a' ≫ k.hom = b ≫ inv (Subfunctor.toRange k.hom) ≫ Subfunctor.toRange k.hom ≫
          (Subfunctor.range k.hom).ι := by rw [Subfunctor.toRange_ι, Category.assoc]
      _ = _ := by rw [IsIso.inv_hom_id_assoc, hb]
  exact ⟨I, isQuasicoherentOnSite_reducedIdealSheaf B S hS X _ hopen.isClosed_compl,
    exists_iso_of_fac_of_mono k (idealComplementι B S hS X I) (ObjectProperty.homMk a)
      (ObjectProperty.homMk a') (ObjectProperty.hom_ext _ ha) (ObjectProperty.hom_ext _ ha')⟩

/-- Let `N` be an injective quasi-coherent module on a Noetherian algebraic space `X` and `k : P ⟶
X` an open immersion. Every morphism `𝒪_P ⟶ N|_P` is the restriction of a morphism `𝒪_X ⟶ N`. -/
theorem exists_etaleModulePullback_map_eq_of_injective
    (X : AlgebraicSpaces B S hS) (hN : IsNoetherian B S hS X.1)
    (𝒩 : Modules.{u, u} B S hS X.1 X.2) (h𝒩 : 𝒩.IsQuasicoherentOnSite)
    (hinj : Injective (⟨𝒩, h𝒩⟩ : QuasicoherentSheaves.{u, u} B S hS X.1 X.2))
    {P : AlgebraicSpaces B S hS} (k : P ⟶ X) (hk : IsEtale B S hS k.hom)
    (hko : IsOpenImmersion B S hS k.hom)
    (u : (etaleModulePullback.{u, u} B S hS k hk).obj
        (SheafOfModules.unit
          (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) ⟶
      (etaleModulePullback.{u, u} B S hS k hk).obj 𝒩) :
    ∃ s : SheafOfModules.unit
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) ⟶ 𝒩,
      (etaleModulePullback.{u, u} B S hS k hk).map s = u := by
  obtain ⟨I, hIq, φ, hφ⟩ := exists_iso_idealComplement_of_isOpenImmersion B S hS X k hko
  let α := etaleModulePullbackFactorIso B S hS φ.hom (idealComplementι B S hS X I)
    (isEtale_of_isIso B S hS φ.hom.hom) (isEtale_idealComplementι B S hS X I) hφ hk
  let E := etaleModulePullbackEquivalence B S hS φ
  let O := SheafOfModules.unit
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)
  obtain ⟨s, hs⟩ := exists_restrictToIdealComplement_map_eq_of_injective B S hS X hN I hIq 𝒩 h𝒩
    hinj (E.fullyFaithfulFunctor.preimage (α.hom.app O ≫ u ≫ α.inv.app 𝒩))
  refine ⟨s, ?_⟩
  have hmap : E.functor.map ((restrictToIdealComplement B S hS X I).map s) =
      α.hom.app O ≫ u ≫ α.inv.app 𝒩 := by
    rw [hs]
    exact E.fullyFaithfulFunctor.map_preimage _
  have key := (α.hom.naturality s).symm.trans (congrArg (· ≫ α.hom.app 𝒩) hmap)
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] at key
  exact (Iso.cancel_iso_hom_left (α.app O) _ _).1 key

/-- Let `N` be an injective quasi-coherent module on a Noetherian affine algebraic space `V`, `k : P
⟶ V` a quasi-compact open subspace and `b` a morphism from `V` to an affine algebraic space. Then
`b_* N ⟶ b_* k_*(N|_P)` is an epimorphism. -/
theorem epi_modulePushforward_map_unit_of_injective
    {V P T : AlgebraicSpaces B S hS} (hV : IsAffineSpace B S hS V.1)
    (hVN : IsNoetherian B S hS V.1) (𝒩 : Modules.{u, u} B S hS V.1 V.2)
    (h𝒩 : 𝒩.IsQuasicoherentOnSite)
    (hinj : Injective (⟨𝒩, h𝒩⟩ : QuasicoherentSheaves.{u, u} B S hS V.1 V.2))
    (k : P ⟶ V) (hk : IsEtale B S hS k.hom) (hko : IsOpenImmersion B S hS k.hom)
    (hPqc : IsQuasiCompactSpace B S hS P.1) (b : V ⟶ T) (hT : IsAffineSpace B S hS T.1) :
    Epi ((modulePushforward B S hS b).map
      ((etaleModulePullbackAdjunction B S hS k hk).unit.app 𝒩)) := by
  have hkqc : IsQuasiCompact B S hS k.hom := isQuasiCompact_of_isQuasiCompactSpace B S hS V.2
    (IsAffineSpace.isAbsolutelyQuasiSeparated B S hS hV) hPqc k.hom
  have hkqs : IsQuasiSeparated B S hS k.hom :=
    isQuasiSeparated_of_isSeparated B S hS
      (isSeparated_of_mono (B := B) (S := S) (hS := hS) k.hom
        (mono_of_isOpenImmersion B S hS k.hom hko))
  have hb : IsAffineHom B S hS b.hom := isAffineHom_of_isAffineSpace B S hS b.hom hV hT
  have hQ := isQuasicoherentOnSite_modulePushforward_of_isAffineHom B S hS b hb _
    (isQuasicoherentOnSite_modulePushforward_of_qcqs B S hS k hkqc hkqs _
      (isQuasicoherentOnSite_etaleModulePullback B S hS k hk 𝒩 h𝒩))
  exact epi_of_forall_unit_lift B S hS T hT hQ _
    (exists_comp_map_unit_eq_of_forall_exists_map_eq (modulePullbackAdjunction B S hS b)
      (etaleModulePullbackAdjunction B S hS k hk) (modulePullbackUnitIso B S hS b)
      (exists_etaleModulePullback_map_eq_of_injective B S hS V hVN 𝒩 h𝒩 hinj k hk hko))

/-- Let `W` be an affine Noetherian scheme and `J` an injective quasi-coherent module on it. Then
`J` satisfies `RestrictionUnitPushforwardEpi`. -/
theorem restrictionUnitPushforwardEpi_of_injective
    (W : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj W)]
    [IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)]
    (J : QuasicoherentSheaves.{u, u} B S hS (schemeSpace W).1 (schemeSpace W).2)
    (hJ : Injective J) : RestrictionUnitPushforwardEpi B S hS J.obj := by
  intro V P T e he k hk b hV hko hPqc hT
  convert epi_modulePushforward_map_unit_of_injective B S hS hV
    (isNoetherian_of_isEtale_of_isAffineSpace B S hS V.2 (schemeSpace W).2 e.hom he hV
      (isNoetherian_yoneda_of_isAffine B S hS (T := W)).2.2)
    _ (isQuasicoherentOnSite_etaleModulePullback B S hS e he J.obj J.2)
    (injective_etaleModulePullback_of_isAffineSpace B S hS W J hJ hV e he) k hk hko hPqc b hT
    using 3

end AlgebraicGeometry.Space

end
