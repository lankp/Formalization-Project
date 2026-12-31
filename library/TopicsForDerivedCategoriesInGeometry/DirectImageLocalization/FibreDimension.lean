/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FormalFunctionsGeometricStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Dimension.Defs
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationConvergenceWeakSerre
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedCohomologicalDimensionPlus
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageStalkVanishing
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.DimensionOnePointBaseChange
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Dimension.Relative
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkExactness
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.VanishingAboveTheDimensionQcqs
import Preliminaries.DerivedCategories.HomAcyclic
import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.PerfectnessCoincide
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.BoundedCoherent.TrivialFibre

/-!
# Direct images along a proper morphism with fibres of small dimension

Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces whose fibres over the points
of `X` have dimension at most `e`.  Then `R^j f_*` vanishes on coherent modules for `j > e`, and
`Rf_*` raises the upper bound of a complex with coherent cohomology by at most `e`.

## Main results

* `DCAG.DirectImageLocalization.fibreDimensionLE_iff_hasRelativeDimensionLE`: the
  condition is that of relative dimension at most `e`.
* `DCAG.DirectImageLocalization.isZero_moduleHigherPushforward_of_lt`: the vanishing of
  `R^j f_*`.
* `DCAG.DirectImageLocalization.isLE_push_of_fibreDimensionLE`: the bound on `Rf_*`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma A.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04K5, 0A4T, 0D4M.

## Tags

fibre dimension, higher direct image, cohomological amplitude, proper morphism
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space DerivedCategory

universe u

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

variable {f : Y ⟶ X}

/-- The fibre over a morphism from the spectrum of a field, in the two orders of the factors and as
a fibre product of presheaves, has the dimension of the fibre over any other representative of the
same point (Stacks 0D4M). -/
theorem dimension_pullback_presheaf_eq (hf : IsProperHom f) {r s : Representative X}
    (h : r.point = s.point) :
    dimension B S hS (Limits.pullback (yonedaEquiv.symm s.value) f.hom)
        (isAlgebraicSpace_pullback B S hS (yonedaEquiv.symm s.value) f.hom
          (isAlgebraicSpace_yoneda B S hS (s.siteObject B S hS X.1)) Y.2 X.2) =
      dimension B S hS (pullback f r.hom).1 (pullback f r.hom).2 := by
  have hr : Subsingleton ((BigFppfOver.toScheme B S hS).obj (r.siteObject B S hS X.1)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum r.carrier))
  let t : Pts r.space :=
    (pointsEquivScheme B S hS (r.siteObject B S hS X.1)).symm (⊥ : PrimeSpectrum r.carrier)
  have ht : pointsMap B S hS (yoneda.obj (r.siteObject B S hS X.1)) r.hom.hom t =
      s.class B S hS X.1 :=
    (BaseChange.ptsMap_hom_eq r t).trans h
  rw [← dimension_pullback_eq_of_subsingleton B S hS f.hom Y.2 X.2 hf.2.1 hr r.hom.hom t s ht]
  exact dimension_eq_of_iso B S hS _ _
    (IsPullback.isoPullback ((IsPullback.of_hasPullback f r.hom).map (ObjectProperty.ι _))).symm

/-- For a proper morphism to a quasi-separated algebraic space, the fibres over the points have
dimension at most `e` if and only if the morphism has relative dimension at most `e`
(AxiomMath's `AlgebraicGeometry.Space.HasRelativeDimensionLE`, Stacks 04NS). -/
theorem fibreDimensionLE_iff_hasRelativeDimensionLE (hX : IsQuasiSeparatedSpace X)
    (hf : IsProperHom f) (e : ℕ) :
    FibreDimensionLE f hX e ↔ HasRelativeDimensionLE e B S hS f.hom := by
  rw [hasRelativeDimensionLE_iff_forall_dimension_fibre_le hf.2.1.1]
  refine ⟨fun h s ↦ ?_, fun h x ↦ h _⟩
  rw [← dimension_pullback_presheaf_eq hf rfl, dimension_pullback_presheaf_eq hf
    (Openness.residueRepresentative_represents hX s.point)]
  exact h _

/-- **Lemma A.2** (`lem:appendix-generation-amplitude`), first claim: let `f : Y ⟶ X` be a proper
morphism of Noetherian algebraic spaces whose fibres have dimension at most `e`.  Then
`R^j f_* G = 0` for every coherent `𝒪_Y`-module `G` and `j > e`.  The stalks vanish by Stacks 0A4T,
AxiomMath's
`AlgebraicGeometry.Space.subsingleton_moduleHigherPushforwardGeometricStalk_of_dimension_le`.

Source statement: Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces.
Suppose that $e \geq 0$ is an integer such that the fiber
$Y \times_X \operatorname{Spec}(\kappa(x))$ is empty or of dimension at most $e$ for every
$x \in |X|$.  Then
$\mathbf{R}^jf_\ast\mathcal{G} = 0$ for every coherent $\mathcal{O}_Y$-module $\mathcal{G}$ and
$j > e$. -/
@[paper Lan26m "lem:appendix-generation-amplitude" "(coherent modules)"]
theorem isZero_moduleHigherPushforward_of_lt (hX : IsNoetherianSpace X) (hf : IsProperHom f) {e : ℕ}
    (he : FibreDimensionLE f hX.2.1 e) {G : Space.Modules.{u, u} B S hS Y.1 Y.2} (hG : coh Y G)
    {j : ℕ} (hj : e < j) : IsZero (moduleHigherPushforward B S hS f G j) := by
  rw [isZero_iff_subsingleton_geometricModuleStalk]
  intro y
  refine subsingleton_moduleHigherPushforwardGeometricStalk_of_dimension_le B S hS f hf hX.2.2 y e
    ?_ G { toIsQuasicoherentOnSite := hG.1, toIsCoherentOnSite := hG.2 } j (by exact_mod_cast hj)
  exact (dimension_pullback_presheaf_eq (s := y.val) hf
    (Openness.residueRepresentative_represents hX.2.1 _)).trans_le (he _)

/-- For a coherent module `G` placed in degree `q`, `Rf_*` lies in degrees `≤ q + e`. -/
theorem isLE_push_singleFunctor (hX : IsNoetherianSpace X) (hf : IsProperHom f) {e : ℕ}
    (he : FibreDimensionLE f hX.2.1 e) {G : Space.Modules.{u, u} B S hS Y.1 Y.2} (hG : coh Y G)
    (q : ℤ) : ((push f).obj ((singleFunctor _ q).obj G)).IsLE (q + e) := by
  refine (isLE_iff _ _).2 fun i hi ↦ ?_
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i - q by lia)
  exact (isZero_moduleHigherPushforward_of_lt hX hf he hG (show e < j by lia)).of_iso
    ((homologyFunctor _ _).mapIso ((smallEtaleDerivedModulePushforwardIso B S hS f).app _) ≪≫
      homologyDerivedModulePushforwardSingleIso B S hS f G q i j hj)

/-- For `E ∈ D^-_coh(Y)` in degrees `≤ m`, `Rf_*` of the truncation of `E` to degrees `≥ k` lies in
degrees `≤ m + e`: the truncation is a finite iterated extension of the cohomology modules of `E` in
the degrees from `k` to `m`.  The induction over these is AxiomMath's
`DCAG.BoundedCohomologicalDimension.isLE_map_obj_of_cohomology_mem`. -/
theorem isLE_push_truncGE (hX : IsNoetherianSpace X) (hf : IsProperHom f) {e : ℕ}
    (he : FibreDimensionLE f hX.2.1 e) {E : D B S hS Y} (hE : DminusCoh Y E) {m : ℤ}
    (hm : E.IsLE m) (k : ℤ) :
    ((push f).obj ((TStructure.t.truncGE k).obj E)).IsLE (m + e) := by
  have hGE : ((TStructure.t.truncGE k).obj E).IsGE k := inferInstance
  have hLE : ((TStructure.t.truncGE k).obj E).IsLE m := inferInstance
  obtain hk | hk := lt_or_ge m k
  · have h₀ := TStructure.t.isZero ((TStructure.t.truncGE k).obj E) m k hk
    exact TStructure.t.isLE_of_isZero ((push f).map_isZero h₀) (m + e)
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hk)
    obtain rfl : m = k + n := by lia
    let K : Plus (Space.Modules.{u, u} B S hS Y.1 Y.2) := ⟨(TStructure.t.truncGE k).obj E, k, hGE⟩
    exact DCAG.BoundedCohomologicalDimension.isLE_map_obj_of_cohomology_mem
      (Plus.ι ⋙ push f) (coh Y) e
      (fun q M hM ↦ isLE_push_singleFunctor hX hf he hM q) k n K
      ((Plus.isGE_ι_obj_iff K _).1 hGE) ((Plus.isLE_ι_obj_iff K _).1 hLE)
      fun q _ _ ↦ (dminusCoh_truncGE k hE).2 q

/-- **Lemma A.2** (`lem:appendix-generation-amplitude`), second claim: let `f : Y ⟶ X` be a proper
morphism of Noetherian algebraic spaces whose fibres have dimension at most `e`.  Then `Rf_* E` lies
in degrees `≤ m + e` for every `E ∈ D^-_coh(Y)` in degrees `≤ m`.

Source statement: Moreover, $\mathbf{R}f_\ast E \in D^{\leq m+e}(X)$ for every integer $m$ and
$E \in D^-_{\operatorname{coh}}(Y) \cap D^{\leq m}(Y)$. -/
@[paper Lan26m "lem:appendix-generation-amplitude" "(bounded above complexes)"]
theorem isLE_push_of_fibreDimensionLE (hX : IsNoetherianSpace X) (hf : IsProperHom f) {e : ℕ}
    (he : FibreDimensionLE f hX.2.1 e) {E : D B S hS Y} (hE : DminusCoh Y E) {m : ℤ}
    (hm : E.IsLE m) : ((push f).obj E).IsLE (m + e) := by
  refine (isLE_iff _ _).2 fun q hq ↦ ?_
  obtain ⟨r, hr⟩ := exists_isLE_push f hX hf
  let T := (TStructure.t.triangleLTGE (q - r)).obj E
  have hT : T ∈ distTriang _ := TStructure.t.triangleLTGE_distinguished (q - r) E
  -- by Lemma 2.9 (1), `Rf_*` of the lower truncation lies in degrees `≤ q - 1`
  have h₁ : ((push f).obj T.obj₁).IsLE (q - r - 1 + r) :=
    (hr T.obj₁ (BaseChange.dqc_of_dminusCoh (dminusCoh_truncLT (q - r) hE)) (q - r - 1)
      (inferInstanceAs (((TStructure.t.truncLT (q - r)).obj E).IsLE (q - r - 1)))).2
  -- so `H^q(Rf_* E)` is `H^q` of `Rf_*` of the upper truncation
  have : IsIso ((homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) q).map
      ((push f).map T.mor₂)) :=
    isIso_homologyMap_mor₂ _ ((push f).map_distinguished T hT) q
      (((push f).obj T.obj₁).isZero_of_isLE (q - r - 1 + r) q (by lia))
      (((push f).obj T.obj₁).isZero_of_isLE (q - r - 1 + r) (q + 1) (by lia))
  have h₃ : ((push f).obj T.obj₃).IsLE (m + e) := isLE_push_truncGE hX hf he hE hm (q - r)
  let φ := asIso ((homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) q).map
    ((push f).map T.mor₂))
  exact (((push f).obj T.obj₃).isZero_of_isLE (m + e) q hq).of_iso φ

end DCAG.DirectImageLocalization
