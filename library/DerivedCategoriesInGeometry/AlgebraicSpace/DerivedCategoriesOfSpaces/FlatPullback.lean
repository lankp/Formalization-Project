/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentAdicPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherence.EtaleLocal
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded

/-!
# Pullback along a flat morphism of algebraic spaces

For a flat morphism `g : X' ⟶ X` of algebraic spaces the functor `g^*` on modules is exact, so that
`Lg^*` is computed by `g^*` and commutes with cohomology sheaves.  It preserves the bounds on the
cohomology sheaves, their coherence on locally Noetherian algebraic spaces, and supports.

## Main results

* `DCAG.AlgebraicSpace.shortExact_map_modulePullback`: `g^*` is exact.
* `DCAG.AlgebraicSpace.nonempty_singleFunctor_comp_pull_iso`: `Lg^*F = g^*F` for a module.
* `DCAG.AlgebraicSpace.nonempty_pull_comp_homologyFunctor_iso`: `Lg^*` commutes with
  cohomology sheaves.
* `DCAG.AlgebraicSpace.isLE_and_isGE_pull_of_isFlatHom`: `Lg^*` preserves `D^{≤n}_qc` and
  `D^{≥n}_qc`.
* `DCAG.AlgebraicSpace.dminusCoh_pull_of_isFlatHom` and
  `DCAG.AlgebraicSpace.boundedCoh_and_supp_pull_of_isFlatHom`: `Lg^*` preserves `D^-_coh`,
  and `D^b_coh` with supports.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 2.10.
* [Stacks] The Stacks Project, Tags 03DO, 04JC, 073C and 07UB.

## Tags

flat morphism, derived pullback, coherent module, algebraic space
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X X' : AlgebraicSpaces B S hS}

/-- **Lemma 2.10** (`lem:preliminaries-flat-pullback`), (1), exactness: for a flat morphism `g` the
functor `g^*` maps short exact sequences of modules to short exact sequences.  The printed statement
is for quasi-coherent modules.

Source statement: "The functor $g^\ast$ is exact on quasi-coherent modules [...]." -/
@[paper Lan26m "lem:preliminaries-flat-pullback-exact" "(exactness)"]
theorem shortExact_map_modulePullback {g : X' ⟶ X} (hg : IsFlatHom g)
    {E : ShortComplex (Space.Modules.{u, u} B S hS X.1 X.2)} (hE : E.ShortExact) :
    (E.map (modulePullback B S hS g)).ShortExact :=
  have := preservesFiniteLimits_modulePullback_of_isFlat_hom B S hS g hg
  have := preservesFiniteColimits_modulePullback B S hS g
  hE.map_of_exact _

/-- **Lemma 2.10** (`lem:preliminaries-flat-pullback`), (1), modules: for a flat morphism `g` and a
module `F`, the object `Lg^*F` is the module `g^*F`, naturally in `F`.  The printed statement is for
quasi-coherent modules.

Source statement: "[...] $\mathbf{L}g^\ast\mathcal{F} = g^\ast\mathcal{F}$ for a quasi-coherent
$\mathcal{O}_X$-module $\mathcal{F}$." -/
@[paper Lan26m "lem:preliminaries-flat-pullback-exact" "(modules)"]
theorem nonempty_singleFunctor_comp_pull_iso {g : X' ⟶ X} (hg : IsFlatHom g) (n : ℤ) :
    Nonempty (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n ⋙ pull g ≅
      modulePullback B S hS g ⋙
        DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X'.1 X'.2) n) :=
  have := preservesFiniteLimits_modulePullback_of_isFlat_hom B S hS g hg
  have := preservesFiniteColimits_modulePullback B S hS g
  ⟨Functor.isoWhiskerLeft _ (pullIsoMapDerivedCategory g) ≪≫
    (modulePullback B S hS g).mapDerivedCategorySingleFunctor n⟩

/-- **Lemma 2.10** (`lem:preliminaries-flat-pullback`), (1), cohomology sheaves: for a flat morphism
`g`, there is an isomorphism `H^i(Lg^*E) ≅ g^*H^i(E)`, natural in `E`.  The printed statement is for
`E ∈ D_qc(X)`.

Source statement: "For $E \in D_{\operatorname{qc}}(X)$, we have
$\mathcal{H}^i(\mathbf{L}g^\ast E) \cong g^\ast\mathcal{H}^i(E)$ for all $i$." -/
@[paper Lan26m "lem:preliminaries-flat-pullback-exact" "(cohomology sheaves)"]
theorem nonempty_pull_comp_homologyFunctor_iso {g : X' ⟶ X} (hg : IsFlatHom g) (i : ℤ) :
    Nonempty (pull g ⋙ DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X'.1 X'.2) i ≅
      DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i ⋙
        modulePullback B S hS g) :=
  have := preservesFiniteLimits_modulePullback_of_isFlat_hom B S hS g hg
  have := preservesFiniteColimits_modulePullback B S hS g
  ⟨Functor.isoWhiskerRight (pullIsoMapDerivedCategory g) _ ≪≫
    (modulePullback B S hS g).mapDerivedCategoryHomologyIso i⟩

/-- **Lemma 2.10** (`lem:preliminaries-flat-pullback`), (1), bounds: for a flat morphism `g`, the
functor `Lg^*` maps `D^{≤n}_qc(X)` into `D^{≤n}_qc(X')` and `D^{≥n}_qc(X)` into `D^{≥n}_qc(X')`.

Source statement: "In particular, $\mathbf{L}g^\ast$ maps $D^{\leq n}_{\operatorname{qc}}(X)$ into
$D^{\leq n}_{\operatorname{qc}}(X^\prime)$ and $D^{\geq n}_{\operatorname{qc}}(X)$ into
$D^{\geq n}_{\operatorname{qc}}(X^\prime)$ for every $n$." -/
@[paper Lan26m "lem:preliminaries-flat-pullback-exact"]
theorem isLE_and_isGE_pull_of_isFlatHom {g : X' ⟶ X} (hg : IsFlatHom g) {E : D B S hS X}
    (hE : Dqc X E) (n : ℤ) :
    Dqc X' ((pull g).obj E) ∧ (E.IsLE n → ((pull g).obj E).IsLE n) ∧
      (E.IsGE n → ((pull g).obj E).IsGE n) := by
  refine ⟨derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS g E hE, fun h ↦ ?_,
    fun h ↦ ?_⟩
  · rw [DerivedCategory.isLE_iff] at h ⊢
    exact fun i hi ↦ isZero_homology_pull_of_isFlat g hg E i (h i hi)
  · rw [DerivedCategory.isGE_iff] at h ⊢
    exact fun i hi ↦ isZero_homology_pull_of_isFlat g hg E i (h i hi)

/-- **Lemma 2.10** (`lem:preliminaries-flat-pullback`), (2), modules: for a morphism `g : X' ⟶ X`
with `X'` locally Noetherian, the functor `g^*` maps coherent modules to coherent modules (Stacks,
Tag 07UB).  The printed statement is for a flat morphism of locally Noetherian algebraic spaces.

Source statement: "If $X$ and $X^\prime$ are locally Noetherian, then $g^\ast$ maps coherent modules
to coherent modules." -/
@[paper Lan26m "lem:preliminaries-flat-pullback-coh" "(modules)"]
theorem isCoherent_modulePullback_of_isLocallyNoetherian (g : X' ⟶ X)
    (hX' : HasEtaleLocalProperty B S hS X'.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    {F : Space.Modules.{u, u} B S hS X.1 X.2} (hF : IsCoherent B S hS X.1 X.2 F) :
    IsCoherent B S hS X'.1 X'.2 ((modulePullback B S hS g).obj F) :=
  isCoherent_modulePullback_of_hasEtaleLocalProperty B S hS g hX' F hF

/-- **Lemma 2.10** (`lem:preliminaries-flat-pullback`), (2), complexes bounded above: for a flat
morphism `g : X' ⟶ X` with `X'` locally Noetherian, the functor `Lg^*` maps `D^-_coh(X)` into
`D^-_coh(X')`.

Source statement: "In particular, $\mathbf{L}g^\ast$ maps $D^-_{\operatorname{coh}}(X)$ into
$D^-_{\operatorname{coh}}(X^\prime)$ [...]." -/
@[paper Lan26m "lem:preliminaries-flat-pullback-coh" "(bounded above)"]
theorem dminusCoh_pull_of_isFlatHom {g : X' ⟶ X} (hg : IsFlatHom g)
    (hX' : HasEtaleLocalProperty B S hS X'.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) :
    DminusCoh X ≤ (DminusCoh X').inverseImage (pull g) := by
  rintro E ⟨⟨n, hn⟩, hE⟩
  exact ⟨⟨n, fun i hi ↦ isZero_homology_pull_of_isFlat g hg E i (hn i hi)⟩,
    fun i ↦ coh_homology_pull_of_isFlat g hg hX' E i (hE i)⟩

/-- **Lemma 2.10** (`lem:preliminaries-flat-pullback`), (2), bounded complexes with supports: for a
flat morphism `g : X' ⟶ X` with `X'` locally Noetherian and a subset `T` of `|X|`, the functor
`Lg^*` maps a bounded complex with coherent cohomology sheaves which is supported in `T` to a
bounded complex with coherent cohomology sheaves which is supported in `|g|⁻¹(T)`.

Source statement: "[...] $\mathbf{L}g^\ast$ maps [...] $D^b_{\operatorname{coh},T}(X)$ into
$D^b_{\operatorname{coh},|g|^{-1}(T)}(X^\prime)$ for every closed subset $T \subseteq |X|$." -/
@[paper Lan26m "lem:preliminaries-flat-pullback-coh"]
theorem boundedCoh_and_supp_pull_of_isFlatHom {g : X' ⟶ X} (hg : IsFlatHom g)
    (hX' : HasEtaleLocalProperty B S hS X'.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    {T : Set (Pts X)} {E : D B S hS X} (hE : DerivedCategoryB.derivedCategoryBBounded (coh X) E)
    (hT : supp X E ⊆ T) :
    (DerivedCategoryB.derivedCategoryBBounded (coh X')).inverseImage (pull g) E ∧
      supp X' ((pull g).obj E) ⊆ ptsMap g ⁻¹' T :=
  ⟨derivedCategoryBBounded_coh_pull_of_isFlat g hg hX' hE,
    DirectImageLocalization.supp_pull_subset g hT⟩

end DCAG.AlgebraicSpace
