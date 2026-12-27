/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.DerivedCategory.Defs
public import FourierMukai.DirectImageLocalization.FibreDimension
public import FourierMukai.DirectImageLocalization.StructureUnit
public import FourierMukai.Tags.Attribute
public import StacksFrontier.AlgebraicGeometry.Spaces.DerivedPushforwardHigherDirectImages
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackTopDegree
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleModulePullback
import FourierMukai.AlgebraicSpace.Coherent.FiniteSupport
import FourierMukai.BaseChange.BoundedCoherent.Coherent
import FourierMukai.DirectImageLocalization.ProperDirectImage
import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.TruncationCorrection
import FourierMukai.ForMathlib.CategoryTheory.Adjunction.CounitQuotient
import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.FinitelyBuilt
import FourierMukai.WeakApproximability.AlgebraicSpace.StandardTStructure
import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedFunctorSingleRightDerived
import StacksFrontier.Algebra.Homology.DerivedCategory.SerreSubcategoryCone
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentAscendingChain
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentModulePullback
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedModulePushforward
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedSupportTriangulated
import StacksFrontier.AlgebraicGeometry.Spaces.ModuleHigherPushforwardEtaleBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedPushforwardCoherentProperSupport
import StacksFrontier.AlgebraicGeometry.Spaces.ProperHigherDirectImageCoherence
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModulePullbackBounded

/-!
# Acyclic modifications of coherent modules

Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces with `𝒪_X ≅ Rf_* 𝒪_Y` whose
fibres have dimension at most `2`.  The pull-back of a coherent module has no higher direct
images, and every coherent module on `Y` receives a morphism from a coherent module without higher
direct images that is an isomorphism on direct images.

## Main results

* `FourierMukai.DirectImageLocalization.isZero_moduleHigherPushforward_modulePullback`
* `FourierMukai.DirectImageLocalization.exists_acyclic_hom`

## References

* [Lan26m], Lemma A.3 (`lem:appendix-generation-acyclic`)

## Tags

higher direct image, coherent module, fibre dimension
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.DirectImageLocalization

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  {f : Y ⟶ X}

instance : (coh X).IsClosedUnderIsomorphisms := by
  rw [coh_eq_isCoherent]
  infer_instance

instance : (coh X).IsClosedUnderKernels := by
  rw [coh_eq_isCoherent]
  infer_instance

instance : (coh X).IsClosedUnderCokernels := by
  rw [coh_eq_isCoherent]
  infer_instance

instance : (coh X).IsClosedUnderExtensions := by
  rw [coh_eq_isCoherent]
  infer_instance

/-- The complex `M[-a]` of a module `M`, placed in degree `a`.  An abbreviation, so that the lemmas
on `DerivedCategory.singleFunctor` apply. -/
abbrev singleAt (X : AlgebraicSpaces B S hS) (a : ℤ) :
    Space.Modules.{u, u} B S hS X.1 X.2 ⥤ D B S hS X :=
  DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) a

/-- A coherent module, placed in one degree, lies in $D^-_{coh}(X)$. -/
lemma dminusCoh_singleAt (a : ℤ) {M : Space.Modules.{u, u} B S hS X.1 X.2} (hM : coh X M) :
    DminusCoh X ((singleAt X a).obj M) :=
  ⟨(DerivedCategoryB.isBounded_singleFunctor_obj a M).2,
    DerivedCategoryB.derivedCategoryB_singleFunctor_obj _ (isWeakSerre_coh X) a hM⟩

instance (a : ℤ) (M : Space.Modules.{u, u} B S hS X.1 X.2) : ((singleAt X a).obj M).IsLE a :=
  inferInstanceAs (((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) a).obj
    M).IsLE a)

instance (a : ℤ) (M : Space.Modules.{u, u} B S hS X.1 X.2) : ((singleAt X a).obj M).IsGE a :=
  inferInstanceAs (((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) a).obj
    M).IsGE a)

/-- `H^n(Rf_* G) = R^n f_* G`. -/
def homologyPushSingleIso (f : Y ⟶ X) (G : Space.Modules.{u, u} B S hS Y.1 Y.2) (n : ℕ) :
    (DerivedCategory.homologyFunctor _ (n : ℤ)).obj ((push f).obj ((singleAt Y 0).obj G)) ≅
      moduleHigherPushforward B S hS f G n :=
  (DerivedCategory.homologyFunctor _ (n : ℤ)).mapIso
      ((smallEtaleDerivedModulePushforwardIso B S hS f).app _) ≪≫
    homologyDerivedModulePushforwardSingleIso B S hS f G 0 n n (by lia)

/-- `H⁰(Rf_* G) ≅ f_* G`, naturally in the module `G`. -/
def singlePushHomologyZeroIso (f : Y ⟶ X) :
    singleAt Y 0 ⋙ push f ⋙
        DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0 ≅
      modulePushforward B S hS f :=
  have := hasInjectiveResolutions_modules B S hS Y.1 Y.2
  have : PreservesFiniteLimits (modulePushforward B S hS f) :=
    have := (modulePullbackAdjunction B S hS f).rightAdjoint_preservesLimits.{0, 0}
    inferInstance
  Functor.isoWhiskerLeft (singleAt Y 0) (Functor.isoWhiskerRight
      (smallEtaleDerivedModulePushforwardIso B S hS f)
      (DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0)) ≪≫
    Stacks.DerivedFunctor.singleCompDerivedCompHomologyIsoRightDerived (modulePushforward B S hS f)
      (Stacks.DerivedFunctor.totalRightDerived (modulePushforward B S hS f))
      ((Stacks.DerivedFunctor.homotopyMap (modulePushforward B S hS f)).totalRightDerivedUnit
        DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))
      (exists_quasiIso_isKInjective_modules B S hS Y.1 Y.2) 0 ≪≫
    (modulePushforward B S hS f).rightDerivedZeroIsoSelf

/-- In a short exact sequence, the middle term has no `n`-th higher direct image if the outer terms
have none. -/
lemma isZero_moduleHigherPushforward_X₂ (f : Y ⟶ X)
    {T : ShortComplex (Space.Modules.{u, u} B S hS Y.1 Y.2)} (hT : T.ShortExact) (n : ℕ)
    (h₁ : IsZero (moduleHigherPushforward B S hS f T.X₁ n))
    (h₃ : IsZero (moduleHigherPushforward B S hS f T.X₃ n)) :
    IsZero (moduleHigherPushforward B S hS f T.X₂ n) := by
  have hd := (push f).map_distinguished _ hT.singleTriangle_distinguished
  exact ((DerivedCategory.HomologySequence.exact₂ _ hd n).isZero_of_both_isZero
    (h₁.of_iso (homologyPushSingleIso f _ n)) (h₃.of_iso (homologyPushSingleIso f _ n))).of_iso
    (homologyPushSingleIso f _ n).symm

/-- In a short exact sequence, the right term has no `n`-th higher direct image if the middle term
has none and the left term has no `(n + 1)`-st. -/
lemma isZero_moduleHigherPushforward_X₃ (f : Y ⟶ X)
    {T : ShortComplex (Space.Modules.{u, u} B S hS Y.1 Y.2)} (hT : T.ShortExact) (n : ℕ)
    (h₂ : IsZero (moduleHigherPushforward B S hS f T.X₂ n))
    (h₁ : IsZero (moduleHigherPushforward B S hS f T.X₁ (n + 1))) :
    IsZero (moduleHigherPushforward B S hS f T.X₃ n) := by
  have hd := (push f).map_distinguished _ hT.singleTriangle_distinguished
  exact ((DerivedCategory.HomologySequence.exact₃ _ hd n ((n + 1 : ℕ) : ℤ)
      (by push_cast; rfl)).isZero_of_both_isZero
    (h₂.of_iso (homologyPushSingleIso f _ n))
    (h₁.of_iso (homologyPushSingleIso f _ (n + 1)))).of_iso (homologyPushSingleIso f _ n).symm

/-- The support of a module placed in one degree is the support of the module. -/
lemma supp_singleAt_subset_iff (a : ℤ) {M : Space.Modules.{u, u} B S hS X.1 X.2}
    {T : Set (Pts X)} : supp X ((singleAt X a).obj M) ⊆ T ↔ supportedModules B S hS X T M := by
  let e := (DerivedCategory.singleFunctorCompHomologyFunctorIso
    (Space.Modules.{u, u} B S hS X.1 X.2) a).app M
  refine ⟨fun h ↦ WeakApproximability.supportOfSheaf_subset_of_iso _ T e
    ((Set.subset_iUnion _ a).trans h), fun h ↦ Set.iUnion_subset fun j ↦ ?_⟩
  obtain rfl | hj := eq_or_ne j a
  · exact WeakApproximability.supportOfSheaf_subset_of_iso _ T e.symm h
  · refine WeakApproximability.supportOfSheaf_subset_of_isZero _ T ?_
    obtain h | h := hj.lt_or_gt
    · exact DerivedCategory.isZero_of_isGE _ a j h
    · exact DerivedCategory.isZero_of_isLE _ a j h

/-- The morphism `Lf^* N ⟶ f^* N` is an isomorphism on the cohomology in degree `0`. -/
lemma isIso_homologyMap_toOrdinary (f : Y ⟶ X) (N : Space.Modules.{u, u} B S hS X.1 X.2) :
    IsIso ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) 0).map
      (smallEtaleDerivedToOrdinaryPullbackSingle f N 0)) := by
  have : IsIso ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) 0).map
      (smallEtaleDerivedToOrdinaryPullbackSingle f N 0) ≫
        (Stacks.AlgebraicGeometry.TopDegreeBaseChange.homologySingleIso _ 0).hom) :=
    isIso_homologySmallEtaleDerivedModulePullbackSingleMap f N 0
  exact (isIso_comp_right_iff _
    (Stacks.AlgebraicGeometry.TopDegreeBaseChange.homologySingleIso _ 0).hom).1 this

/-- The pull-back of a coherent module is coherent. -/
lemma coh_modulePullback (hY : IsNoetherianSpace Y) (f : Y ⟶ X)
    {N : Space.Modules.{u, u} B S hS X.1 X.2} (hN : coh X N) :
    coh Y ((modulePullback B S hS f).obj N) := by
  rw [coh_eq_isCoherent] at hN ⊢
  have : Fact (HasEtaleLocalProperty B S hS Y.1 (fun V : Scheme.{u} => IsLocallyNoetherian V)) :=
    ⟨hY.2.2⟩
  exact isCoherent_modulePullback B S hS f N hN

/-- The direct image of a coherent module under a proper morphism is coherent. -/
lemma coh_modulePushforward (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    {M : Space.Modules.{u, u} B S hS Y.1 Y.2} (hM : coh Y M) :
    coh X ((modulePushforward B S hS f).obj M) := by
  rw [coh_eq_isCoherent] at hM ⊢
  exact (isCoherent.{u, u} B S hS X.1 X.2).prop_of_iso
    ((homologyPushSingleIso f M 0).symm ≪≫ (singlePushHomologyZeroIso f).app M)
    (isCoherent_rightDerived_modulePushforward_of_isProper B S hS f hf hX.2.2 M hM 0)

/-- If `F` is supported on `|f|⁻¹(Z)`, so is `f^* f_* F`. -/
lemma supportedModules_modulePullback_modulePushforward (f : Y ⟶ X) {Z : Set (Pts X)}
    (hZ : IsClosed Z) {F : Space.Modules.{u, u} B S hS Y.1 Y.2}
    (hs : supp Y ((singleAt Y 0).obj F) ⊆ ptsMap f ⁻¹' Z) :
    supportedModules B S hS Y (ptsMap f ⁻¹' Z)
      ((modulePullback B S hS f).obj ((modulePushforward B S hS f).obj F)) := by
  have h1 : supportedModules B S hS X Z ((modulePushforward B S hS f).obj F) :=
    WeakApproximability.supportOfSheaf_subset_of_iso _ Z
      ((singlePushHomologyZeroIso f).app F)
      ((Set.subset_iUnion _ (0 : ℤ)).trans (supp_push_subset f hZ hs))
  have := isIso_homologyMap_toOrdinary f ((modulePushforward B S hS f).obj F)
  exact WeakApproximability.supportOfSheaf_subset_of_iso _ _
    (asIso ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) 0).map
        (smallEtaleDerivedToOrdinaryPullbackSingle f ((modulePushforward B S hS f).obj F) 0)) ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso
        (Space.Modules.{u, u} B S hS Y.1 Y.2) 0).app _)
    ((Set.subset_iUnion _ (0 : ℤ)).trans (supp_pull_subset f ((supp_singleAt_subset_iff 0).2 h1)))

/-- **Lemma A.3 (1)** (`lem:appendix-generation-acyclic-pullback`): the pull-back of a coherent
module has no higher direct images.

Source statement: Assume \Cref{setup:appendix}. Suppose that
$\dim (Y \times_X \operatorname{Spec}(\kappa(x))) \leq 2$ for every $x \in |X|$. […] For every
coherent $\mathcal{O}_X$-module $\mathcal{N}$, we have
$\mathbf{R}^jf_\ast(f^\ast\mathcal{N}) = 0$ for all $j > 0$. -/
@[paper Lan26m "lem:appendix-generation-acyclic-pullback"]
theorem isZero_moduleHigherPushforward_modulePullback (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2)
    (N : Space.Modules.{u, u} B S hS X.1 X.2) (hN : coh X N) {j : ℕ} (hj : 0 < j) :
    IsZero (moduleHigherPushforward B S hS f ((modulePullback B S hS f).obj N) j) := by
  have hY : IsNoetherianSpace Y := BaseChange.isNoetherianSpace_of_isProperHom f hX hf
  have hN' := dminusCoh_singleAt 0 hN
  let φ : (pull f).obj ((singleAt X 0).obj N) ⟶
      (singleAt Y 0).obj ((modulePullback B S hS f).obj N) :=
    smallEtaleDerivedToOrdinaryPullbackSingle f N 0
  obtain ⟨C, g, d, hT⟩ := distinguished_cocone_triangle φ
  have hP : DminusCoh Y ((pull f).obj ((singleAt X 0).obj N)) := dminusCoh_pull f hY hX _ hN'
  have hC : DminusCoh Y C := (DminusCoh Y).ext_of_isTriangulatedClosed₃ _ hT hP
    (dminusCoh_singleAt 0 (coh_modulePullback hY f hN))
  have h1 : (Triangle.mk φ g d).obj₁.IsLE 0 :=
    isLE_smallEtaleDerivedModulePullback_obj f ((singleAt X 0).obj N) 0 inferInstance
  have h2' : (Triangle.mk φ g d).obj₂.IsLE 0 :=
    inferInstanceAs (((singleAt Y 0).obj ((modulePullback B S hS f).obj N)).IsLE 0)
  have h3 : (Triangle.mk φ g d).obj₂.IsGE 0 :=
    inferInstanceAs (((singleAt Y 0).obj ((modulePullback B S hS f).obj N)).IsGE 0)
  have hC' : C.IsLE (0 - 2) :=
    DerivedCategory.isLE_obj₃_of_isIso_homologyMap hT 0 (isIso_homologyMap_toOrdinary f N)
  have hC'' := isLE_push_of_fibreDimensionLE hX hf h2 hC hC'
  have hu := h.isIso_unit_app hf (E := (singleAt X 0).obj N) (fun n ↦ (hN'.2 n).1)
  have hd := (push f).map_distinguished _ hT
  have hzP : IsZero ((DerivedCategory.homologyFunctor _ (j : ℤ)).obj
      ((push f).obj ((pull f).obj ((singleAt X 0).obj N)))) :=
    (isZero_homology_singleFunctor_obj N (by lia : (j : ℤ) ≠ 0)).of_iso
      ((DerivedCategory.homologyFunctor _ (j : ℤ)).mapIso
        (asIso ((pullPushAdj f).unit.app ((singleAt X 0).obj N)))).symm
  exact ((DerivedCategory.HomologySequence.exact₂ _ hd j).isZero_of_both_isZero hzP
    (DerivedCategory.isZero_of_isLE ((push f).obj C) (0 - 2 + (2 : ℕ)) j (by lia))).of_iso
      (homologyPushSingleIso f _ j).symm

/-- The class $\mathcal{C}$ of the proof of Lemma A.3 (2): the coherent modules `M` with
$\mathbf{R}^2f_\ast M = 0$. -/
def cohSecondAcyclic (f : Y ⟶ X) : ObjectProperty (Space.Modules.{u, u} B S hS Y.1 Y.2) :=
  fun M ↦ coh Y M ∧ IsZero (moduleHigherPushforward B S hS f M 2)

instance (f : Y ⟶ X) : (cohSecondAcyclic f).IsClosedUnderExtensions :=
  ⟨fun hT h₁ h₃ ↦ ⟨(coh Y).prop_X₂_of_shortExact hT h₁.1 h₃.1,
    isZero_moduleHigherPushforward_X₂ f hT 2 h₁.2 h₃.2⟩⟩

instance (f : Y ⟶ X) : (cohSecondAcyclic f).IsClosedUnderIsomorphisms :=
  ⟨fun e h ↦ ⟨(coh Y).prop_of_iso e h.1,
    h.2.of_iso (((modulePushforward B S hS f).rightDerived 2).mapIso e.symm)⟩⟩

/-- The class $\mathcal{C}$ is closed under coherent quotients. -/
lemma cohSecondAcyclic_of_epi (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h2 : FibreDimensionLE f hX.2.1 2) {M N : Space.Modules.{u, u} B S hS Y.1 Y.2} (p : M ⟶ N)
    [Epi p] (hM : cohSecondAcyclic f M) (hN : coh Y N) : cohSecondAcyclic f N := by
  have hT : (ShortComplex.mk _ p (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  exact ⟨hN, isZero_moduleHigherPushforward_X₃ f hT 2 hM.2
    (isZero_moduleHigherPushforward_of_lt hX hf h2 ((coh Y).prop_kernel p hM.1 hN) (by lia))⟩

/-- The class $\mathcal{C}$ contains `f^* f_* M` for `M` coherent. -/
lemma cohSecondAcyclic_modulePullback_modulePushforward (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2)
    {M : Space.Modules.{u, u} B S hS Y.1 Y.2} (hM : coh Y M) :
    cohSecondAcyclic f ((modulePullback B S hS f).obj ((modulePushforward B S hS f).obj M)) :=
  ⟨coh_modulePullback (BaseChange.isNoetherianSpace_of_isProperHom f hX hf) f
      (coh_modulePushforward hX hf hM),
    isZero_moduleHigherPushforward_modulePullback hX hf h h2 _
      (coh_modulePushforward hX hf hM) (by lia)⟩

/-- Let `M` be without higher direct images and `A'` a submodule in the class $\mathcal{C}$.  Then
`M / A'` has no higher direct images. -/
lemma isZero_moduleHigherPushforward_cokernel (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h2 : FibreDimensionLE f hX.2.1 2) {A' M : Space.Modules.{u, u} B S hS Y.1 Y.2} (i : A' ⟶ M)
    [Mono i] (hA' : cohSecondAcyclic f A')
    (hM : ∀ j : ℕ, 0 < j → IsZero (moduleHigherPushforward B S hS f M j)) {j : ℕ} (hj : 0 < j) :
    IsZero (moduleHigherPushforward B S hS f (cokernel i) j) := by
  have hT : (ShortComplex.mk i _ (cokernel.condition i)).ShortExact :=
    { exact := ShortComplex.exact_cokernel i }
  refine isZero_moduleHigherPushforward_X₃ f hT j (hM j hj) ?_
  obtain rfl | hj' := (show 1 ≤ j from hj).eq_or_lt
  · exact hA'.2
  · exact isZero_moduleHigherPushforward_of_lt hX hf h2 hA'.1 (by lia)

/-- **Lemma A.3 (2)** (`lem:appendix-generation-acyclic-cover`): a coherent module receives a
morphism from one without higher direct images which is an isomorphism on direct images.

Source statement: Assume \Cref{setup:appendix}. Suppose that
$\dim (Y \times_X \operatorname{Spec}(\kappa(x))) \leq 2$ for every $x \in |X|$. […] Let
$\mathcal{F}$ be a coherent $\mathcal{O}_Y$-module. Then there exist a coherent
$\mathcal{O}_Y$-module $\mathcal{G}$ and a morphism $c\colon \mathcal{G} \to \mathcal{F}$ such that
$\mathbf{R}^jf_\ast\mathcal{G} = 0$ for all $j > 0$ and
$f_\ast(c)\colon f_\ast\mathcal{G} \to f_\ast\mathcal{F}$ is an isomorphism. If $\mathcal{F}$ is
supported in $|f|^{-1}(Z)$ for a closed subset $Z \subseteq |X|$, then so is $\mathcal{G}$. -/
@[paper Lan26m "lem:appendix-generation-acyclic-cover"]
theorem exists_acyclic_hom (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2)
    (F : Space.Modules.{u, u} B S hS Y.1 Y.2) (hF : coh Y F) :
    ∃ (G : Space.Modules.{u, u} B S hS Y.1 Y.2) (c : G ⟶ F), coh Y G ∧
      (∀ j : ℕ, 0 < j → IsZero (moduleHigherPushforward B S hS f G j)) ∧
      IsIso ((modulePushforward B S hS f).map c) ∧
      ∀ Z : Set (Pts X), IsClosed Z →
        supp Y ((singleAt Y 0).obj F) ⊆ ptsMap f ⁻¹' Z →
        supp Y ((singleAt Y 0).obj G) ⊆ ptsMap f ⁻¹' Z := by
  have hY : IsNoetherianSpace Y := BaseChange.isNoetherianSpace_of_isProperHom f hX hf
  have hq : ∀ ⦃M N : Space.Modules.{u, u} B S hS Y.1 Y.2⦄ (p : M ⟶ N) [Epi p],
      cohSecondAcyclic f M → coh Y N → cohSecondAcyclic f N :=
    fun _ _ p _ ↦ cohSecondAcyclic_of_epi hX hf h2 p
  have hLR := fun M ↦ cohSecondAcyclic_modulePullback_modulePushforward hX hf h h2 (M := M)
  obtain ⟨A', i, c, hi, hA', hc, hiso⟩ :=
    Adjunction.exists_cokernel_hom_isIso_map (coh Y) (cohSecondAcyclic f)
      (modulePullbackAdjunction B S hS f) (fun _ h ↦ h.1) hq hLR hF (fun G hG hm ↦
        exists_eventually_constant_quasicoherentSubobjects (hZ := B.contains_terminal) (hN := hY)
          (hM := (coh_eq_isCoherent Y).le _ ((coh Y).prop_kernel _ (hLR F hF).1 hF)) (G := G)
          (hG := fun n ↦ (hG n).1) (hmono := hm))
  refine ⟨cokernel i, c, (coh Y).prop_cokernel i hA'.1 (hLR F hF).1, fun j hj ↦
    isZero_moduleHigherPushforward_cokernel hX hf h2 i hA' (fun j hj ↦
      isZero_moduleHigherPushforward_modulePullback hX hf h h2 _
        (coh_modulePushforward hX hf hF) hj) hj, hiso, fun Z hZ hs ↦ ?_⟩
  have := supportedModules_isSerreClass B S hS Y (ptsMap f ⁻¹' Z)
  rw [supp_singleAt_subset_iff]
  exact (supportedModules B S hS Y (ptsMap f ⁻¹' Z)).prop_of_epi (cokernel.π i)
    (supportedModules_modulePullback_modulePushforward f hZ hs)

end FourierMukai.DirectImageLocalization
