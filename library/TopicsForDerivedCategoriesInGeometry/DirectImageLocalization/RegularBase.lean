/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.DerivedEquivalence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleChartsAtPoints
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularFibreProduct
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DimensionChartBounds
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
import AlgebraicSpaceTheory.ResolutionOfSurfacesRevisited.Spaces.SurfaceTransfer.SingularPointNeighborhoods
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.DerivedRestrictScalars
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EtaleLocality
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.FlatPullback
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedAffinePushforwardPerfect
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.Limits.ModuleNoetherianModel
import Preliminaries.CommutativeAlgebra.RegularRing.Defs
import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
import Preliminaries.MoreOnAlgebra.DerivedTensorProduct.GlobalDimension
import Preliminaries.MoreOnAlgebra.TorAmplitude.GlobalDimension
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FiniteTorDimension
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Isomorphism
import TopicsForDerivedCategoriesInGeometry.Perfectness.Regular
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseCohomology

/-!
# Morphisms to a regular algebraic space

Let `a : V ⟶ W` be a morphism of algebraic spaces with `W` regular of dimension at most `e`.  Then
`a` has Tor dimension at most `e`: for a quasi-coherent module `F` on `W`, the complex `La^*F` has
no cohomology in degrees below `-e`.  Consequently, if `a` is proper with `𝒪_W ≅ Ra_*𝒪_V` and `W` is
Noetherian, then the functor `Φ^T_a` is an equivalence for every closed subset `T` of `|W|`.

## Main results

* `DCAG.DirectImageLocalization.isZero_homology_pull_of_isRegularSpace`: the vanishing.
* `DCAG.DirectImageLocalization.isEquivalence_quotientPush_of_isRegularLocalRing`: the
  equivalence over the spectrum of a regular local ring.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemmas 3.14 and 4.6.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 00OE, 04N5, 04N6, 0AFS, 0D6D.

## Tags

regular algebraic space, Tor dimension, derived pullback
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The dimension of an affine scheme is that of its ring of sections. -/
private theorem topologicalKrullDim_eq_ringKrullDim_of_isAffine (X : Scheme.{u}) [IsAffine X] :
    topologicalKrullDim X = ringKrullDim Γ(X, ⊤) :=
  (IsHomeomorph.topologicalKrullDim_eq _ X.isoSpec.hom.homeomorph.isHomeomorph).trans
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)

/-- A quasi-coherent module `F` on an affine scheme `U`, placed in degree `0`, corresponds to the
`Γ(U)`-module of its sections, placed in degree `0`. -/
theorem exists_derivedAssociated_single_iso {U : BigFppfOver B S hS}
    [IsAffine ((toScheme B S hS).obj U)]
    {F : Space.Modules.{u, u} B S hS (Affine.space U).1 (Affine.space U).2}
    (hF : F.IsQuasicoherentOnSite) :
    ∃ M : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤),
      Nonempty ((Affine.derivedAssociated U).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
        (DerivedCategory.singleFunctor
          (Space.Modules.{u, u} B S hS (Affine.space U).1 (Affine.space U).2) 0).obj F) :=
  have := isIso_representedAffineAssociatedAdjunction_counit_app B S hS F hF
  let e := asIso ((representedAffineAssociatedAdjunction B S hS U).counit.app F)
  ⟨(representedAffineSections B S hS U).obj F,
    ⟨((Affine.associated U).mapDerivedCategorySingleFunctor 0).app _ ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso e⟩⟩

/-- Let `g : U' ⟶ U` be a morphism of affine schemes, `Γ(U)` regular of dimension at most `e`, and
`F` a quasi-coherent module on `U`.  Then `Lg^*F` has no cohomology in degrees below `-e`: it
corresponds to `M ⊗ᴸ Γ(U')`, where `M` corresponds to `F`. -/
theorem isGE_pull_schemeSpaceMap {U U' : BigFppfOver B S hS}
    [IsAffine ((toScheme B S hS).obj U)] [IsAffine ((toScheme B S hS).obj U')] (g : U' ⟶ U)
    [IsNoetherianRing Γ((toScheme B S hS).obj U, ⊤)] [IsRegularRing Γ((toScheme B S hS).obj U, ⊤)]
    {e : ℕ} (he : ringKrullDim Γ((toScheme B S hS).obj U, ⊤) ≤ e)
    {F : Space.Modules.{u, u} B S hS (Affine.space U).1 (Affine.space U).2}
    (hF : F.IsQuasicoherentOnSite) :
    ((pull (schemeSpaceMap g)).obj ((DerivedCategory.singleFunctor
      (Space.Modules.{u, u} B S hS (Affine.space U).1 (Affine.space U).2) 0).obj F)).IsGE
        (-(e : ℤ)) := by
  obtain ⟨M, ⟨α⟩⟩ := exists_derivedAssociated_single_iso hF
  have hM : HasProjectiveDimensionLE M e :=
    DCAG.TorAmplitude.hasProjectiveDimensionLE_of_globalDimension_le _ e
      (ringGlobalDimension_le_of_isRegularRing _ e he) M
  have h := RingTheory.TorIndependence.isGE_totalDerivedExtensionScalars_single
    (representedAffineCommRingCatHom B S hS g).hom M e hM
  refine (DerivedCategory.isGE_iff _ _).2 fun q hq ↦ ?_
  exact ((Affine.associated U').map_isZero ((DerivedCategory.isGE_iff _ _).1 h q hq)).of_iso <|
    (DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS (Affine.space U').1
      (Affine.space U').2) q).mapIso ((pull (schemeSpaceMap g)).mapIso α.symm ≪≫
      (Affine.derivedAssociatedPullIso g).app _) ≪≫
        Affine.homologyIso U' ((Affine.derivedExtendScalars g).obj _) q

variable {V W : AlgebraicSpaces B S hS}

/-- **Lemma 3.14 (2)** (`lem:triangulated-tor-regular-regular`), the bound: let `a : V ⟶ W` be a
morphism of algebraic spaces with `W` regular of dimension at most `e`.  Then `ℋ^q(La^*F) = 0` for
every quasi-coherent module `F` on `W` and every `q < -e`.

Source statement: "Let $a\colon V \to W$ be a proper morphism of Noetherian algebraic spaces. [...]
Suppose that $W$ is regular of finite dimension $e$ [Tag 04N6]. Then $a$ has finite Tor dimension,
and one can take $n = e$."

Neither that `a` is proper nor that `V` and `W` are Noetherian is needed; a regular algebraic space
is locally Noetherian. -/
@[paper Lan26m "lem:triangulated-tor-regular-regular" "(bound)"]
theorem isZero_homology_pull_of_isRegularSpace (a : V ⟶ W) (hW : IsRegularSpace W) {e : ℕ}
    (he : dimension B S hS W.1 W.2 ≤ e) {F : Space.Modules.{u, u} B S hS W.1 W.2}
    (hF : qcoh W F) {q : ℤ} (hq : q < -e) :
    IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS V.1 V.2) q).obj
      ((pull a).obj ((DerivedCategory.singleFunctor
        (Space.Modules.{u, u} B S hS W.1 W.2) 0).obj F))) := by
  choose U U' φ ψ g w hU hU' hφ hψ hsq hw using fun v ↦ exists_affine_etale_charts_over a v
  refine isZero_homology_of_forall_isZero_homology_pull
    (U := fun v ↦ Affine.space (U' v)) (φ := fun v ↦ ObjectProperty.homMk (ψ v)) hψ
    (fun v ↦ ⟨v, w v, hw v⟩) _ q fun v ↦ ?_
  have := hU v
  have := hU' v
  let φ' : Affine.space (U v) ⟶ W := ObjectProperty.homMk (φ v)
  let ψ' : Affine.space (U' v) ⟶ V := ObjectProperty.homMk (ψ v)
  have hφ' := (isEtale_iff_presheaf_of_yoneda B S hS (φ v)).1 (hφ v)
  have : IsRegularRing Γ((toScheme B S hS).obj (U v), ⊤) :=
    Perfectness.isRegularRing_of_isRegularSpace hW (U v) (φ v) hφ'
  have hd : ringKrullDim Γ((toScheme B S hS).obj (U v), ⊤) ≤ e :=
    (topologicalKrullDim_eq_ringKrullDim_of_isAffine _).ge.trans
      ((topologicalKrullDim_le_dimension_of_etale B S hS W.2 (U v) (φ v) hφ').trans he)
  obtain ⟨α⟩ := nonempty_pull_comp_pull_iso (f := a) (φ := φ') (q := ψ')
    (p := schemeSpaceMap (g v)) ⟨ObjectProperty.hom_ext _ (hsq v)⟩
  obtain ⟨β⟩ := nonempty_singleFunctor_comp_pull_iso (isFlat_of_isEtale B S hS (hφ v)) 0
    (g := φ')
  have h := isGE_pull_schemeSpaceMap (g v) hd
    (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS φ' F hF)
  exact ((DerivedCategory.isGE_iff _ _).1 h q hq).of_iso <|
    (DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS (Affine.space (U' v)).1
      (Affine.space (U' v)).2) q).mapIso (α.app _ ≪≫
      (pull (schemeSpaceMap (g v))).mapIso (β.app F))

/-- **Lemma 3.14 (2)** (`lem:triangulated-tor-regular-regular`): a morphism `a : V ⟶ W` to a
regular algebraic space of finite dimension has finite Tor dimension.

Source statement: "Let $a\colon V \to W$ be a proper morphism of Noetherian algebraic spaces. [...]
Suppose that $W$ is regular of finite dimension $e$ [Tag 04N6]. Then $a$ has finite Tor dimension,
and one can take $n = e$."

The value `n = e` is `isZero_homology_pull_of_isRegularSpace`. -/
@[paper Lan26m "lem:triangulated-tor-regular-regular"]
theorem hasGlobalFiniteTorDimension_of_isRegularSpace (a : V ⟶ W) (hW : IsRegularSpace W) {e : ℕ}
    (he : dimension B S hS W.1 W.2 ≤ e) : RelativelyPerfect.HasGlobalFiniteTorDimension a :=
  (hasGlobalFiniteTorDimension_iff a).2
    ⟨e, fun _ hF _ hq ↦ isZero_homology_pull_of_isRegularSpace a hW he hF hq⟩

/-! ### The functor `Φ^T` over a regular base -/

/-- Let `p : V ⟶ W` be a proper morphism with `𝒪_W ≅ Rp_*𝒪_V` to a regular Noetherian algebraic
space of finite dimension.  Then `Φ^T_p` is an equivalence for every closed subset `T` of `|W|`. -/
theorem isEquivalence_quotientPush_of_isRegularSpace {p : V ⟶ W} (hW : IsNoetherianSpace W)
    (hp : IsProperHom p) (h : IsStructureUnitIso p) (hW' : IsRegularSpace W) {e : ℕ}
    (he : dimension B S hS W.1 W.2 ≤ e) {T : Set (Pts W)} (hT : IsClosed T) :
    (quotientPush p hW hp hT).IsEquivalence :=
  h.isEquivalence_quotientPush hW hT hp fun E hE ↦
    (dbCohSupported_pull (hasGlobalFiniteTorDimension_of_isRegularSpace p hW' he)
      (BaseChange.isNoetherianSpace_of_isProperHom p hW hp) hW T E hE).1

/-- The spectrum of a regular local ring is a regular scheme ([Stacks, Tag 0AFS]). -/
theorem isRegularSpace_of_isRegularLocalRing (U : BigFppfOver B S hS)
    [IsAffine ((toScheme B S hS).obj U)] [IsRegularLocalRing Γ((toScheme B S hS).obj U, ⊤)] :
    IsRegularSpace (Affine.space U) := by
  have : IsRegularRing Γ((toScheme B S hS).obj U, ⊤) :=
    ((IsLocalRing.isRegularRing_tfae
      (R := Γ((toScheme B S hS).obj U, ⊤))).out 1 3).1 ‹_›
  exact (isRegularSpace_yonedaSpace_iff U).2 fun x ↦ ⟨⟨⊤, isAffineOpen_top _⟩, trivial, this⟩

/-- The spectrum of a Noetherian local ring has finite dimension. -/
theorem exists_dimension_le_of_isLocalRing (U : BigFppfOver B S hS)
    [IsAffine ((toScheme B S hS).obj U)] [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    [IsNoetherianRing Γ((toScheme B S hS).obj U, ⊤)] :
    ∃ e : ℕ, dimension B S hS (Affine.space U).1 (Affine.space U).2 ≤ e := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, ringKrullDim Γ((toScheme B S hS).obj U, ⊤) ≤ e := by
    obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1
      (ringKrullDim_ne_bot (R := Γ((toScheme B S hS).obj U, ⊤)))
    obtain ⟨e, rfl⟩ := ENat.ne_top_iff_exists.1 fun h : d = ⊤ ↦
      ringKrullDim_ne_top (R := Γ((toScheme B S hS).obj U, ⊤)) (by rw [← hd, h]; rfl)
    exact ⟨e, hd.ge⟩
  refine ⟨e, (dimension_le_topologicalKrullDim_of_surjective B S hS (Affine.space U).2 U (𝟙 _)
    ((isEtale_iff_presheaf_of_yoneda B S hS _).1 (isEtale_id B S hS _))
      fun x ↦ ⟨x, by simp⟩).trans ?_⟩
  exact (topologicalKrullDim_eq_ringKrullDim_of_isAffine _).trans_le he

/-- **Lemma 4.6** (`lem:regular-base`): let `S` be a regular local ring and `p : Z ⟶ Spec S` a
proper morphism from an algebraic space with `𝒪_{Spec S} ≅ Rp_*𝒪_Z`.  Then `Φ^T_p` is an
equivalence for every closed subset `T` of `Spec S`.

Source statement: "Let $S$ be a regular Noetherian local ring. Suppose
$p\colon Z \to \operatorname{Spec}(S)$ is a proper morphism of algebraic spaces satisfying
$\mathcal{O}_{\operatorname{Spec}(S)} \cong \mathbf{R}p_\ast\mathcal{O}_Z$. Then $\Phi^T_p$ is an
equivalence for every closed subset $T \subseteq \operatorname{Spec}(S)$."

The spectrum of `S` is an affine scheme `U` of the site whose ring of sections is `S`. -/
@[paper Lan26m "lem:regular-base"]
theorem isEquivalence_quotientPush_of_isRegularLocalRing {U : BigFppfOver B S hS}
    [IsAffine ((toScheme B S hS).obj U)] [IsRegularLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    {p : V ⟶ Affine.space U} (hU : IsNoetherianSpace (Affine.space U)) (hp : IsProperHom p)
    (h : IsStructureUnitIso p) {T : Set (Pts (Affine.space U))} (hT : IsClosed T) :
    (quotientPush p hU hp hT).IsEquivalence := by
  obtain ⟨e, he⟩ := exists_dimension_le_of_isLocalRing U
  exact isEquivalence_quotientPush_of_isRegularSpace hU hp h
    (isRegularSpace_of_isRegularLocalRing U) he hT

end DCAG.DirectImageLocalization
