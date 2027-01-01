/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FormalFunctionsGeometricStalk
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.AnnihilatedByIdealPower
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CokernelCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedPushforwardEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedModules
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationSquareStep
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardCoherentProperSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.Noetherian.CoherentHomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentAffineSituation
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.GlobalSmulFunctoriality
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorUnitIsoLeftNaturality
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposId
public import Preliminaries.SheavesOnSpaces.RingedSpace.Thickening
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.EventualBijective
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentFiniteProduct
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageUniformBound
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperHigherDirectImageCoherent
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Maps
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Residual
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardSupport
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ClosedImmersionPushforward
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.FiniteSupport
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.GenericFibreExtension
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.OpenExtension
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.SingleModule
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Finiteness
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.GenericRank

/-!
# Coherent modules with prescribed generic fibre

Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces and `W` an integral closed
subspace of `X` with generic point `η`.  Every coherent module on the fibre of `f` over `η` comes
from a coherent module `G` on `Y` supported in the preimage of `W`, and the cohomology modules of
`Rf_* G` are, up to modules supported in a proper closed subset of `W`, powers of `𝒪_W` whose
exponents are the dimensions of the cohomology of the given module.

## Main results

* `DCAG.AlgebraicSpace.exists_isCoherent_forall_homology_push_iso`: for a coherent module `F` on the
  fibre over the generic point of an integral closed subspace `W` there is a coherent module `G` on
  `Y`, supported over `W`, such that `H^q(Rf_*G)` is, up to modules supported in a proper closed
  subset of `W`, a power of `𝒪_W` with exponent `dim H^q(F)` ([Lan26m, Lemma 3.10]).

## References

* [Lan26m], Lemma 3.10 (`lem:triangulated-generic-pushforward`)

## Tags

proper morphism, generic point, coherent module, derived direct image
-/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.BaseChange (ptsMap_comp_apply)
open DCAG.DirectImageLocalization (dminusCoh_singleAt homologyPushSingleIso singleAt)
open DCAG.IntegralTransform (isQuasiCompact_of_isProper isQuasiSeparated_of_isProper)

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {W X Y : AlgebraicSpaces B S hS}

/-- A monomorphism from the spectrum of a field representing the image in `X` of a point `η` of a
closed subspace `W` of `X` factors through a monomorphism to `W` representing `η`. -/
private theorem exists_hom_comp_eq_of_isClosedImmersion (hW : IsNoetherianSpace W) {i : W ⟶ X}
    (hi : IsClosedImmersion B S hS i.hom) {η : Pts W} {r : Representative X}
    (hr : r.Represents (ptsMap i η)) [Mono r.hom.hom] :
    ∃ t : r.space ⟶ W, t ≫ i = r.hom ∧ (ofHom t).Represents η ∧ Mono t.hom := by
  obtain ⟨s, hs, hsm, -⟩ :=
    isDecentSpace_of_isAbsolutelyQuasiSeparated B S hS W.1 W.2 hW.2.1 η
  let s : Representative W := s
  have : Mono i.hom := mono_of_isClosedImmersion B S hS i.hom hi
  have : Mono s.hom.hom := hsm
  have : Mono (s.hom ≫ i).hom := mono_comp s.hom.hom i.hom
  obtain ⟨e, he⟩ := exists_iso_hom_comp_eq_of_mono (hk := s.contained) (σ := s.toBase) r (s.hom ≫ i)
    ((Openness.point_ofHom_comp s i).trans ((congrArg _ hs).trans hr.symm))
  have : IsIso e.hom.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map e.hom))
  have : Mono e.hom.hom := IsIso.mono_of_iso _
  refine ⟨e.hom ≫ s.hom, (Category.assoc _ _ _).trans he, ofHom_represents_of_mem_range _
    ⟨(tautological hS r.contained r.toBase).point, ?_⟩, mono_comp e.hom.hom s.hom.hom⟩
  exact (ptsMap_comp_apply e.hom s.hom _).trans ((BaseChange.ptsMap_hom_eq s _).trans hs)

/-- The fibre product of `f : Y ⟶ X` with a composite `t ≫ i` is a fibre product of the base change
of `f` along `i` with `t`. -/
private theorem isPullback_lift_pullback_fst_snd_comp {C : Type*} [Category* C] [HasPullbacks C]
    {X Y W Z : C} (f : Y ⟶ X) (i : W ⟶ X) (t : Z ⟶ W) {r : Z ⟶ X} (h : t ≫ i = r) :
    IsPullback (pullback.lift (pullback.fst f r) (pullback.snd f r ≫ t)
      (by rw [Category.assoc, h, pullback.condition]) : pullback f r ⟶ pullback f i)
      (pullback.snd f r) (pullback.snd f i) t :=
  .of_right (by simpa only [h, pullback.lift_fst] using IsPullback.of_hasPullback f r)
    (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f i)

/-- For a commutative square `i' ≫ f = f' ≫ i` with `i'` and `i` closed immersions and `f'` proper
and a coherent module `G`, the cohomology of `Rf_*(i'_* G)` is the direct image along `i` of
the higher direct images of `G` along `f'`. -/
private theorem nonempty_homology_push_iso {P : AlgebraicSpaces B S hS} {i' : P ⟶ Y} {f : Y ⟶ X}
    {f' : P ⟶ W} {i : W ⟶ X} (h : i' ≫ f = f' ≫ i) (hi' : IsClosedImmersion B S hS i'.hom)
    (hi : IsClosedImmersion B S hS i.hom) (hf' : IsProperHom f')
    {G : Space.Modules.{u, u} B S hS P.1 P.2} (hG : coh P G) (q : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) q).obj
        ((push f).obj ((DerivedCategory.singleFunctor _ 0).obj
          ((modulePushforward B S hS i').obj G))) ≅
      (modulePushforward B S hS i).obj
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS W.1 W.2) q).obj
          ((push f').obj ((DerivedCategory.singleFunctor _ 0).obj G)))) := by
  obtain ⟨e⟩ := nonempty_singleFunctor_comp_push_iso_of_isClosedImmersion i' hi'
  have hq : Dqc W ((push f').obj
      ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS P.1 P.2) 0).obj G)) :=
    BaseChange.dqc_push f' (isQuasiCompact_of_isProper hf') (isQuasiSeparated_of_isProper hf') _
      (BaseChange.dqc_of_dminusCoh (dminusCoh_singleAt 0 hG))
  exact ⟨(DerivedCategory.homologyFunctor _ q).mapIso ((push f).mapIso (e.app G).symm ≪≫
    (smallEtaleDerivedPushforwardCompIso B S hS i' f).app _ ≪≫
    eqToIso (congrArg (fun g ↦ (push g).obj ((DerivedCategory.singleFunctor _ 0).obj G)) h) ≪≫
    (smallEtaleDerivedPushforwardCompIso B S hS f' i).symm.app _) ≪≫
    homologyPushIso i (isFinite_of_isClosedImmersion B S hS i.hom hi).isAffineHom hq q⟩

/-- Let `W` be an integral Noetherian algebraic space, `r : Spec κ ⟶ W` a monomorphism representing
its generic point, `f : P ⟶ W` a proper morphism with fibre `Q` over `r`, and `G` a coherent module
on `P` with pullback `F` to `Q`.  Then `R^q f_* G` and the power of `𝒪_W` whose exponent is the
dimension of `H^q(Q, F)` receive morphisms from a coherent module whose kernels and cokernels are
supported in a proper closed subset of `|W|`. -/
private theorem exists_isCoherent_hom_hom_moduleHigherPushforward {P Q : AlgebraicSpaces B S hS}
    (hW : IsNoetherianSpace W) (hWi : IsIntegralSpace B S hS W.1) {η : Pts W}
    (hη : IsGenericPoint η Set.univ) {r : Representative W} (hr : r.Represents η) [Mono r.hom.hom]
    {f : P ⟶ W} (hf : IsProperHom f) {a : Q ⟶ P} {b : Q ⟶ fieldSpace hS r.contained r.toBase}
    (sq : IsPullback a b f r.hom) {G : Space.Modules.{u, u} B S hS P.1 P.2}
    (hG : IsCoherent B S hS P.1 P.2 G) {F : Space.Modules.{u, u} B S hS Q.1 Q.2}
    (e : (modulePullback B S hS a).obj G ≅ F) (q : ℕ) :
    ∃ (T : Set (Pts W)) (M : Space.Modules.{u, u} B S hS W.1 W.2)
      (c : M ⟶ moduleHigherPushforward B S hS f G q)
      (d : M ⟶ ⨁ fun _ : Fin (Module.finrank r.carrier (fieldCohomology b F q)) ↦
        SheafOfModules.unit _),
      IsClosed T ∧ η ∉ T ∧ IsCoherent B S hS W.1 W.2 M ∧
      supportedModules B S hS W T (kernel c) ∧ supportedModules B S hS W T (cokernel c) ∧
      supportedModules B S hS W T (kernel d) ∧ supportedModules B S hS W T (cokernel d) := by
  obtain ⟨U, j, hj, hηj, ⟨e₁⟩⟩ :=
    exists_moduleHigherPushforward_iso_biproduct hW hWi hη hr hf sq hG q
  have h : Module.finrank r.carrier (fieldCohomology b ((modulePullback B S hS a).obj G) q) =
      Module.finrank r.carrier (fieldCohomology b F q) :=
    finrank_fieldCohomology_congr b e q
  rw [h] at e₁
  obtain ⟨e₂⟩ := nonempty_modulePullback_biproduct_unit_iso j
    (Module.finrank r.carrier (fieldCohomology b F q))
  have hU : IsCoherent B S hS W.1 W.2
      (⨁ fun _ : Fin (Module.finrank r.carrier (fieldCohomology b F q)) ↦
        SheafOfModules.unit _) :=
    have : Fact _ := ⟨hW.2.2⟩
    isCoherent_biproductConst B S hS W.1 W.2 _
      (isCoherent_structureSheaf B S hS W.1 W.2) _
  obtain ⟨M, c, d, hM, hc, hc', hd, hd'⟩ :=
    exists_isCoherent_hom_hom_of_etaleModulePullback_iso hW j hj
      (isCoherent_higherDirectImage_of_isProper B S hS f hf hW.2.2 G hG q) hU
      (e₁ ≪≫ e₂.symm ≪≫ (modulePullbackIsoEtaleModulePullback B S hS j
        (isEtale_of_isOpenImmersion B S hS hj)).app _)
  exact ⟨_, M, c, d, (isOpen_range_pointsMap_of_isOpenImmersion B S hS _ hj).isClosed_compl,
    fun h ↦ h hηj, hM, hc, hc', hd, hd'⟩

/-- If a module `N` is zero and `n = 0`, then `N` and `𝒪_W^n` receive morphisms from a coherent
module whose kernels and cokernels are zero. -/
private theorem exists_isCoherent_hom_hom_of_isZero {N : Space.Modules.{u, u} B S hS W.1 W.2}
    (hN : IsZero N) (hNc : IsCoherent B S hS W.1 W.2 N) {n : ℕ} (hn : n = 0) (T : Set (Pts W)) :
    ∃ (M : Space.Modules.{u, u} B S hS W.1 W.2) (a : M ⟶ N)
      (b : M ⟶ ⨁ fun _ : Fin n ↦ SheafOfModules.unit _), IsCoherent B S hS W.1 W.2 M ∧
        supportedModules B S hS W T (kernel a) ∧ supportedModules B S hS W T (cokernel a) ∧
        supportedModules B S hS W T (kernel b) ∧ supportedModules B S hS W T (cokernel b) := by
  subst hn
  have := supportedModules_isSerreClass B S hS W T
  have hU : IsZero (⨁ fun _ : Fin 0 ↦ SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS W.1 W.2).O)) :=
    (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun i ↦ i.elim0)
  exact ⟨N, 𝟙 _, 0, hNc, ObjectProperty.prop_of_isZero _ (hN.of_mono (kernel.ι _)),
    ObjectProperty.prop_of_isZero _ (hN.of_epi (cokernel.π _)),
    ObjectProperty.prop_of_isZero _ (hN.of_mono (kernel.ι _)),
    ObjectProperty.prop_of_isZero _ (hU.of_epi (cokernel.π _))⟩

/-- Let `W`, `r`, `f : P ⟶ W` and the fibre `Q` be as in
`exists_isCoherent_hom_hom_moduleHigherPushforward`.  Every coherent module `F` on `Q` comes from a
coherent module `G` on `P` such that for all `q`, with one proper closed subset of `|W|`,
`R^q f_* G` and the power of `𝒪_W` whose exponent is the dimension of `H^q(Q, F)` receive such
morphisms. -/
private theorem exists_isCoherent_forall_exists_hom_hom {P Q : AlgebraicSpaces B S hS}
    (hW : IsNoetherianSpace W) (hWi : IsIntegralSpace B S hS W.1) {η : Pts W}
    (hη : IsGenericPoint η Set.univ) {r : Representative W} (hr : r.Represents η) [Mono r.hom.hom]
    {f : P ⟶ W} (hf : IsProperHom f) {a : Q ⟶ P} {b : Q ⟶ fieldSpace hS r.contained r.toBase}
    (sq : IsPullback a b f r.hom) {F : Space.Modules.{u, u} B S hS Q.1 Q.2}
    (hF : IsCoherent B S hS Q.1 Q.2 F) :
    ∃ (G : Space.Modules.{u, u} B S hS P.1 P.2) (T : Set (Pts W)), IsCoherent B S hS P.1 P.2 G ∧
      IsClosed T ∧ T ≠ Set.univ ∧ ∀ q : ℕ, ∃ (M : Space.Modules.{u, u} B S hS W.1 W.2)
        (c : M ⟶ moduleHigherPushforward B S hS f G q)
        (d : M ⟶ ⨁ fun _ : Fin (Module.finrank r.carrier (fieldCohomology b F q)) ↦
          SheafOfModules.unit _), IsCoherent B S hS W.1 W.2 M ∧
        supportedModules B S hS W T (kernel c) ∧ supportedModules B S hS W T (cokernel c) ∧
        supportedModules B S hS W T (kernel d) ∧ supportedModules B S hS W T (cokernel d) := by
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_isCoherent_nonempty_modulePullback_iso hW hWi hη hr hf sq hF
  choose T M c d hT hηT hM hc hc' hd hd' using
    exists_isCoherent_hom_hom_moduleHigherPushforward hW hWi hη hr hf sq hG e
  obtain ⟨n₁, h₁⟩ := exists_forall_isZero_rightDerived_modulePushforward_of_qcqs B S hS f
    (isQuasiCompact_of_isProper hf) (isQuasiSeparated_of_isProper hf) hW.1
  obtain ⟨n₂, h₂⟩ := exists_forall_isZero_fieldCohomology
    ((isProper_isStableUnderBaseChange B S hS).of_isPullback sq hf)
  refine ⟨G, ⋃ q ∈ Finset.range (max n₁ n₂), T q, hG, isClosed_biUnion_finset fun q _ ↦ hT q,
    fun h ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨q, _, hq⟩ := Set.mem_iUnion₂.1 (h ▸ Set.mem_univ η)
    exact hηT q hq
  by_cases hq : q < max n₁ n₂
  · have hTq : T q ⊆ ⋃ q ∈ Finset.range (max n₁ n₂), T q :=
      Set.subset_biUnion_of_mem (u := T) (Finset.mem_range.2 hq)
    exact ⟨M q, c q, d q, hM q, (hc q).trans hTq, (hc' q).trans hTq, (hd q).trans hTq,
      (hd' q).trans hTq⟩
  -- for large `q` both modules are zero
  · have hq' := max_le_iff.1 (not_lt.1 hq)
    have := ModuleCat.subsingleton_of_isZero (h₂ F hF.toIsQuasicoherentOnSite q hq'.2)
    exact exists_isCoherent_hom_hom_of_isZero
      (h₁ _ _ (𝟙 _) (𝟙 _) _ (IsPullback.id_horiz _) G hG.toIsQuasicoherentOnSite q hq'.1)
      (isCoherent_higherDirectImage_of_isProper B S hS _ hf hW.2.2 G hG q)
      (Module.finrank_zero_of_subsingleton (R := r.carrier) (M := fieldCohomology b F q)) _

/-- The direct image of a module has no cohomology in negative degrees. -/
private lemma isZero_homology_push_single (f : Y ⟶ X) (G : Space.Modules.{u, u} B S hS Y.1 Y.2)
    {q : ℤ} (hq : q < 0) : IsZero ((DerivedCategory.homologyFunctor _ q).obj
      ((push f).obj ((DerivedCategory.singleFunctor _ 0).obj G))) := by
  have := Perfectness.isGE_push f ((singleAt Y 0).obj G) 0 inferInstance
  exact DerivedCategory.isZero_of_isGE ((push f).obj ((singleAt Y 0).obj G)) 0 q hq

/-- **Lemma 3.10** (`lem:triangulated-generic-pushforward`): let `f : Y ⟶ X` be a proper morphism of
Noetherian algebraic spaces and `i : W ⟶ X` an integral closed subspace with generic point `η`,
whose image in `X` is represented by a monomorphism `r : Spec κ ⟶ X`.  Let `F` be a coherent module
on the fibre `Y ×_X Spec κ`, with `n_q` the dimension of its `q`-th cohomology.  Then there are a
coherent module `G` on `Y` supported in the preimage of `W` and a closed subset `T ≠ |W|` of `|W|`
such that for every `q` the module `H^q(Rf_* G)` is the direct image of a coherent module `N` on `W`
and there are a coherent module `M` and morphisms `M ⟶ N` and `M ⟶ 𝒪_W^{n_q}` whose kernels and
cokernels are supported in `T`.  That the higher direct images are free on an open subspace is
AxiomMath's theorem on generic freeness, `AlgebraicGeometry.Space.exists_generic_basis` (Stacks,
Tag 07UQ).

Source statement: "Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces.
Suppose $i\colon W \to X$ is an integral closed subspace with generic point $\eta$. Set
$x := |i|(\eta)$. Consider a coherent module $\mathcal{F}$ on
$Y \times_X \operatorname{Spec}(\kappa(x))$. For every integer $q$, set
$n_q := \dim_{\kappa(x)} H^q(Y \times_X \operatorname{Spec}(\kappa(x)), \mathcal{F})$. Then there
exist a coherent $\mathcal{O}_Y$-module $\mathcal{G}$ supported in $|f|^{-1}(|W|)$ and a closed
subset $S \subsetneq |W|$ with the following property. For every integer $q$, there exist coherent
$\mathcal{O}_W$-modules $\mathcal{N}_q$ and $\mathcal{M}_q$ and morphisms
$u_q\colon \mathcal{M}_q \to \mathcal{N}_q$ and
$v_q\colon \mathcal{M}_q \to \mathcal{O}_W^{\oplus n_q}$ such that
$\mathcal{H}^q(\mathbf{R}f_\ast\mathcal{G}) \cong i_\ast\mathcal{N}_q$ and the kernels and cokernels
of $u_q$ and $v_q$ are supported in $S$."
The cohomology `H^q` of modules is indexed by the natural numbers here; the last assertion is the
printed one for `q < 0`, where `n_q = 0` and all modules are zero. -/
@[paper Lan26m "lem:triangulated-generic-pushforward"]
theorem exists_isCoherent_forall_homology_push_iso (hX : IsNoetherianSpace X) {f : Y ⟶ X}
    (hf : IsProperHom f) {i : W ⟶ X} (hi : IsClosedImmersion B S hS i.hom)
    (hWi : IsIntegralSpace B S hS W.1) {η : Pts W} (hη : IsGenericPoint η Set.univ)
    {r : Representative X} (hr : r.Represents (ptsMap i η)) [Mono r.hom.hom]
    {F : Space.Modules.{u, u} B S hS (pullback f r.hom).1 (pullback f r.hom).2}
    (hF : IsCoherent B S hS (pullback f r.hom).1 (pullback f r.hom).2 F) :
    ∃ (G : Space.Modules.{u, u} B S hS Y.1 Y.2) (T : Set (Pts W)), IsCoherent B S hS Y.1 Y.2 G ∧
      supportedModules B S hS Y (ptsMap f ⁻¹' Set.range (ptsMap i)) G ∧
      IsClosed T ∧ T ≠ Set.univ ∧
      (∀ q : ℕ, ∃ (N M : Space.Modules.{u, u} B S hS W.1 W.2) (a : M ⟶ N)
        (b : M ⟶ ⨁ fun _ : Fin (Module.finrank r.carrier
          (fieldCohomology (pullback.snd f r.hom) F q)) ↦ SheafOfModules.unit _),
        IsCoherent B S hS W.1 W.2 N ∧ IsCoherent B S hS W.1 W.2 M ∧
        Nonempty ((DerivedCategory.homologyFunctor _ (q : ℤ)).obj
          ((push f).obj ((DerivedCategory.singleFunctor _ 0).obj G)) ≅
            (modulePushforward B S hS i).obj N) ∧
        supportedModules B S hS W T (kernel a) ∧ supportedModules B S hS W T (cokernel a) ∧
        supportedModules B S hS W T (kernel b) ∧ supportedModules B S hS W T (cokernel b)) ∧
      ∀ q : ℤ, q < 0 → IsZero ((DerivedCategory.homologyFunctor _ q).obj
        ((push f).obj ((DerivedCategory.singleFunctor _ 0).obj G))) := by
  have hY : IsNoetherianSpace Y :=
    AlgebraicGeometry.Space.isNoetherian_of_isProper Y.2 X.2 hX f.hom hf
  have hW : IsNoetherianSpace W := AlgebraicGeometry.Space.isNoetherian_of_isProper
    W.2 X.2 hX i.hom (isProper_of_isClosedImmersion B S hS W.2 X.2 i.hom hi)
  -- the fibre over `η` is a fibre of the base change of `f` to `W`
  obtain ⟨t, ht, hs, htm⟩ := exists_hom_comp_eq_of_isClosedImmersion hW hi hr
  let s : Representative W := ofHom t
  have hst : s.hom = t := hom_ofHom t
  have : Mono s.hom.hom := hst ▸ htm
  have hi' : IsClosedImmersion B S hS (pullback.fst f i).hom :=
    (isClosedImmersion_isStableUnderBaseChange B S hS).of_isPullback
      (AlgebraicSpaces.isPullback_hom _ _ _ (IsPullback.of_hasPullback f i).flip) hi
  have hf' : IsProperHom (pullback.snd f i) := BaseChange.isProperHom_snd hf
  have sq := isPullback_lift_pullback_fst_snd_comp f i s.hom (hst ▸ ht)
  obtain ⟨G, T, hG, hT, hTu, h⟩ :=
    exists_isCoherent_forall_exists_hom_hom hW hWi hη hs hf' sq hF
  have hiso (q : ℤ) := nonempty_homology_push_iso (pullback.condition (f := f) (g := i)) hi' hi hf'
    ((Duality.coh_iff_isCoherent _ G).2 hG) q
  refine ⟨(modulePushforward B S hS (pullback.fst f i)).obj G, T, ?_, ?_, hT, hTu, fun q ↦ ?_,
    fun q hq ↦ isZero_homology_push_single f _ hq⟩
  · exact isCoherent_modulePushforward_of_isClosedImmersion B S hS hY.2.2 _ hi' _ hG
  · refine supportOfSheaf_modulePushforward_subset_of_isClosed B S hS _ G _
      ((isClosedEmbedding_ptsMap_of_isClosedImmersion i hi).isClosed_range.preimage
        (continuous_pointsMap B S hS _)) fun z _ ↦ ⟨ptsMap (pullback.snd f i) z, ?_⟩
    rw [← ptsMap_comp_apply, ← pullback.condition, ptsMap_comp_apply]
  · obtain ⟨M, c, d, hM, h⟩ := h q
    exact ⟨_, M, c, d, isCoherent_higherDirectImage_of_isProper B S hS _ hf' hW.2.2 G hG q, hM,
      (hiso q).map (· ≪≫ (modulePushforward B S hS i).mapIso
        (homologyPushSingleIso (pullback.snd f i) G q)), h⟩

end DCAG.AlgebraicSpace
