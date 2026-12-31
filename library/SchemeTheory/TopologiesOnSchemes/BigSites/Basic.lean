/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/BigSites/ChangeOfBigSites.lean
StacksFrontier/AlgebraicGeometry/Topologies/BigSites/StandardCoveringSieves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules, docstrings and proofs. It was changed by Pat
Lank in 2026.
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Limits.IsConnected
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Topology.LocallyConstant.Algebra
public import Preliminaries.SetTheory.Topologies.Etale
public import Preliminaries.SitesAndSheaves.Cocontinuous.MorphismsOfTopoi
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Preliminaries.SitesAndSheaves.Presheaf.Functoriality.StructuredArrowCompletion
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.Descent.Topologies.StandardCoveringDisjointUnion
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import SchemeTheory.EtaleCohomology.Topologies.StandardCoverings
public import SchemeTheory.EtaleCohomology.Topologies.StandardRefinement
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Defs
public import SchemeTheory.TopologiesOnSchemes.BigSites.AbelianSheaves
public import SchemeTheory.TopologiesOnSchemes.BigSites.CoveringRefinesSieve
public import SchemeTheory.TopologiesOnSchemes.BigSites.LeftKanExtensionExactness
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiPrecoverage
public import SchemeTheory.TopologiesOnSchemes.Etale.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.TopologiesOnSchemes.Fppf.StandardCoverings
public import SchemeTheory.TopologiesOnSchemes.Fpqc.DisjointUnion
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.Smooth.StandardRefinement
public import SchemeTheory.TopologiesOnSchemes.Syntomic.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.SyntomicTopology.SiteRefinement
public import SchemeTheory.TopologiesOnSchemes.Zariski.BigSite
public import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering
public import SchemeTheory.TopologiesOnSchemes.ZariskiTopology.Sites

/-!
# Big sites of schemes, uniformly in the topology

A big Zariski, étale, smooth, syntomic or fppf site is a category of schemes below a cutoff with a
set of chosen covering families. This file gives the data and properties that the five have in
common, and those of their localizations at a scheme.

## Main definitions

* `AlgebraicGeometry.BigSite`: the big sites of a topology `τ : CoveringTopology`, with
  `AlgebraicGeometry.cutoff`, `AlgebraicGeometry.siteCategory`, `AlgebraicGeometry.siteTopology`,
  `AlgebraicGeometry.isCovering` and `AlgebraicGeometry.bigSitePrecoverage`.
* `AlgebraicGeometry.base`, `AlgebraicGeometry.overTopology`: the localization at a scheme.

## Main results

* `AlgebraicGeometry.hasFiniteLimits_siteCategory`: a big site has finite limits.
* `AlgebraicGeometry.exists_isCovering_refining_sieve`,
  `AlgebraicGeometry.generate_mem_siteTopology`: a sieve is covering if and only if it contains a
  chosen covering family.
* `AlgebraicGeometry.size_lt_cutoff_of_isAffine_of_locallyOfFiniteType`: an affine scheme locally of
  finite type over an object of a big site is below its cutoff.

## Implementation notes

Instance search does not see through definitions by cases on `τ`; the proofs that need the single
topologies use `cases τ`.

## References

* [Stacks Project, Tag 022K](https://stacks.math.columbia.edu/tag/022K)
* [Stacks Project, Tag 000J](https://stacks.math.columbia.edu/tag/000J)
* [Stacks Project, Tag 00VU](https://stacks.math.columbia.edu/tag/00VU)
* [Stacks Project, Tag 03XA](https://stacks.math.columbia.edu/tag/03XA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry

/-! ### The schemes below a cardinal -/

private theorem schemeTerminal_size_lt (κ : Cardinal.{u}) (hκ : ℵ₀ < κ) :
    (⊤_ Scheme.{u}).size < κ := by
  have hsize : (⊤_ Scheme.{u}).size = Cardinal.aleph0 := by
    calc
      (⊤_ Scheme.{u}).size = (Spec (CommRingCat.of (ULift.{u} ℤ))).size :=
        Scheme.size_congr (IsTerminal.uniqueUpToIso terminalIsTerminal specULiftZIsTerminal)
      _ = max Cardinal.aleph0 (Cardinal.mk (ULift.{u} ℤ)) :=
        Scheme.size_Spec (CommRingCat.of (ULift.{u} ℤ))
      _ = Cardinal.aleph0 := by simp
  rwa [hsize]

/-- The class of schemes below an uncountable cardinal contains the final scheme. -/
theorem schemeSizeBelow_closedUnderTerminal (κ : Cardinal.{u}) (hκ : ℵ₀ < κ) :
    (schemeSizeBelow κ).IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) := by
  apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
  rintro _ ⟨F, _⟩
  have ht : IsTerminal (limit F) :=
    (isLimitEquivIsTerminalOfIsEmpty Scheme (J := Discrete.{0} PEmpty) (F := F)
      (limit.cone F)) (limit.isLimit F)
  change (limit F).size < κ
  rw [Scheme.size_congr (ht.uniqueUpToIso terminalIsTerminal)]
  exact schemeTerminal_size_lt κ hκ

/-- The category of schemes below an uncountable cardinal has finite limits. -/
theorem hasFiniteLimits_schemeBelow (κ : Cardinal.{u}) (hκ : ℵ₀ < κ) :
    HasFiniteLimits (SchemeBelow κ) := by
  let P := schemeSizeBelow κ
  let : P.IsClosedUnderLimitsOfShape WalkingCospan :=
    schemeSizeBelow_isClosedUnderLimitsOfShape_walkingCospan κ
  let : P.IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) :=
    schemeSizeBelow_closedUnderTerminal κ hκ
  let : HasTerminal (SchemeBelow κ) := inferInstance
  let : HasPullbacks (SchemeBelow κ) := inferInstance
  exact hasFiniteLimits_of_hasTerminal_and_pullbacks

/-- The big sites of the topology `τ`. -/
def BigSite : CoveringTopology → Type (u + 2)
  | .zariski => BigZariskiSite.{u}
  | .etale => BigEtaleSite.{u}
  | .smooth => BigSmoothSite.{u}
  | .syntomic => BigSyntomicSite.{u}
  | .fppf => BigFppfSite.{u}

/-- The cardinal below which the schemes of a big site are. -/
def cutoff : (τ : CoveringTopology) → BigSite.{u} τ → Cardinal.{u}
  | .zariski, B => B.schemeCardinal
  | .etale, B => B.cutoff
  | .smooth, B => B.cutoff
  | .syntomic, B => B.cutoff
  | .fppf, B => B.cutoff

/-- The underlying category of a big site: the schemes below its cutoff. -/
abbrev siteCategory {τ : CoveringTopology} (B : BigSite.{u} τ) :=
  SchemeBelow (cutoff τ B)

/-- The Grothendieck topology of a big site. -/
def siteTopology : (τ : CoveringTopology) → (B : BigSite.{u} τ) →
    GrothendieckTopology (siteCategory B)
  | .zariski, B => B.grothendieckTopology
  | .etale, B => B.topology
  | .smooth, B => B.grothendieckTopology
  | .syntomic, B => B.topology
  | .fppf, B => B.topology

/-- The distinguished covering families of a big site. -/
def isCovering : (τ : CoveringTopology) → (B : BigSite.{u} τ) →
    Covering (siteCategory B) → Prop
  | .zariski, B => B.IsCovering
  | .etale, B => B.IsCovering
  | .smooth, B => B.IsCovering
  | .syntomic, B => B.IsCovering
  | .fppf, B => B.IsCovering

/-! ### Covering families -/

section

variable (τ : CoveringTopology) (B : BigSite.{u} τ)

/-- The presieves of the chosen covering families of a big site. -/
def bigSitePrecoverage : (τ : CoveringTopology) → (B : BigSite.{u} τ) →
    Precoverage (siteCategory B)
  | .zariski, B => B.precoverage
  | .etale, B => B.precoverage
  | .smooth, B => B.precoverage
  | .syntomic, B => B.precoverage
  | .fppf, B => B.precoverage

/-- The topology of a big site is generated by its chosen covering families. -/
theorem siteTopology_eq_toGrothendieck :
    siteTopology τ B = (bigSitePrecoverage τ B).toGrothendieck := by
  cases τ <;> rfl

/-- The members of `bigSitePrecoverage τ B` are the presieves of the chosen covering families. -/
theorem mem_bigSitePrecoverage_iff {X : siteCategory B} {R : Presieve X} :
    R ∈ bigSitePrecoverage τ B X ↔
      ∃ E : PreZeroHypercover X, isCovering τ B ⟨X, E⟩ ∧ R = E.presieve₀ := by
  cases τ with
  | zariski => rfl
  | smooth => rfl
  | etale | syntomic | fppf =>
      constructor <;> rintro ⟨E, h₁, h₂⟩ <;> exact ⟨E, h₂, h₁⟩

/-- The chosen covering families of a big site satisfy the site axioms. -/
theorem siteCoverings_isSite : IsSite (isCovering τ B) := by
  cases τ with
  | zariski => exact B.coverings_isSite
  | etale => exact B.coverings_isSite
  | smooth => exact B.covering_isSite
  | syntomic => exact B.covering_isSite
  | fppf => exact B.coverings_isSite

/-- Each covering sieve of a big site contains a chosen covering family. -/
theorem exists_isCovering_refining_sieve {X : siteCategory B} {R : Sieve X}
    (hR : R ∈ siteTopology τ B X) :
    ∃ E : PreZeroHypercover X, isCovering τ B ⟨X, E⟩ ∧ E.presieve₀ ≤ R := by
  rw [siteTopology_eq_toGrothendieck] at hR
  exact CategoryTheory.exists_covering_refining_sieve (isCovering τ B) (bigSitePrecoverage τ B)
    (mem_bigSitePrecoverage_iff τ B).mp (siteCoverings_isSite τ B) hR

/-- Each chosen covering family of a big site generates a covering sieve. -/
theorem generate_mem_siteTopology {X : siteCategory B} (E : PreZeroHypercover X)
    (hE : isCovering τ B ⟨X, E⟩) :
    Sieve.generate E.presieve₀ ∈ siteTopology τ B X := by
  rw [siteTopology_eq_toGrothendieck]
  exact (bigSitePrecoverage τ B).generate_mem_toGrothendieck
    ((mem_bigSitePrecoverage_iff τ B).mpr ⟨E, hE, rfl⟩)

/-- A chosen covering family of a big site is a `τ`-covering of schemes. -/
theorem mem_precoverage_of_isCovering {X : siteCategory B}
    (E : PreZeroHypercover.{u + 1} X) (hE : isCovering τ B ⟨X, E⟩) :
    (E.map (schemeBelowInclusion (cutoff τ B))).presieve₀ ∈
      Scheme.precoverage (coveringMorphismProperty τ) X.obj := by
  cases τ with
  | zariski => exact hE.1
  | etale => exact hE.1
  | smooth => exact hE.1
  | syntomic => exact isSyntomicCovering_iff_mem_precoverage.mp hE.1
  | fppf =>
      have h : E.presieve₀.map (schemeBelowInclusion (cutoff CoveringTopology.fppf B)) ∈
          Scheme.fppfPrecoverage
            ((schemeBelowInclusion (cutoff CoveringTopology.fppf B)).obj X) := hE.1
      rw [PreZeroHypercover.presieve₀_map]
      exact h

end

/-! ### Size bounds -/

section

variable (τ : CoveringTopology) (B : BigSite.{u} τ)

/-- The cutoff of a big site satisfies the conditions of **Stacks 000J**. -/
theorem isBigSchemeCutoff_cutoff : IsBigSchemeCutoff (cutoff τ B) := by
  cases τ <;> exact B.isBigSchemeCutoff

/-- The cutoff of a big site is uncountable. -/
theorem aleph0_lt_cutoff : Cardinal.aleph0 < cutoff τ B :=
  (isBigSchemeCutoff_cutoff τ B).aleph0_lt

/-- The cutoff of a big site is a strong prelimit cardinal. -/
theorem cutoff_isStrongPrelimit : Cardinal.IsStrongPrelimit (cutoff τ B) :=
  (isBigSchemeCutoff_cutoff τ B).isStrongPrelimit

/-- An affine scheme locally of finite type over an object of a big site is below the cutoff. -/
theorem size_lt_cutoff_of_isAffine_of_locallyOfFiniteType {X : Scheme.{u}} [IsAffine X]
    {Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] (hY : Y.size < cutoff τ B) :
    X.size < cutoff τ B := by
  have hcov : (⨆ _ : ULift.{u} Unit, (⟨⊤, isAffineOpen_top X⟩ : X.affineOpens).1) = ⊤ := by
    ext x; simp
  have hI : Cardinal.mk (ULift.{u} Unit) ≤ Y.size ^ Cardinal.aleph0 :=
    calc
      Cardinal.mk (ULift.{u} Unit) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
      _ ≤ Y.size := Scheme.aleph0_le_size _
      _ ≤ Y.size ^ Cardinal.aleph0 := Cardinal.self_le_power _ (by simp)
  exact Scheme.size_lt_of_locallyOfFiniteType_of_affineCover (aleph0_lt_cutoff τ B)
    (cutoff_isStrongPrelimit τ B) f (fun _ ↦ ⟨⊤, isAffineOpen_top X⟩) hcov hI hY

end

/-! ### Finite limits -/

/-- A big site has finite limits. -/
@[stacks 022K "existence of finite limits in the big sites"]
instance hasFiniteLimits_siteCategory {τ : CoveringTopology}
    (B : BigSite.{u} τ) : HasFiniteLimits (siteCategory B) :=
  hasFiniteLimits_schemeBelow (cutoff τ B) (aleph0_lt_cutoff τ B)

add_to_stacks 022K "existence of finite limits in localized big sites"
  CategoryTheory.Over.hasFiniteLimits

/-! ### Localization at a scheme -/

/-- A scheme below the cutoff, as an object of the underlying category of a big site. -/
abbrev base {τ : CoveringTopology} (B : BigSite.{u} τ)
    (S : Scheme.{u}) (hS : S.size < cutoff τ B) : siteCategory B := ⟨S, hS⟩

/-- The Grothendieck topology of a big site localized at a scheme. -/
def overTopology : (τ : CoveringTopology) → (B : BigSite.{u} τ) →
    (S : Scheme.{u}) → (hS : S.size < cutoff τ B) →
      GrothendieckTopology (Over (base B S hS))
  | .zariski, B, S, hS => BigZariskiOver.topology B S hS
  | .etale, B, S, hS => BigEtaleOver.topology B S hS
  | .smooth, B, S, hS => BigSmoothOver.topology B S hS
  | .syntomic, B, S, hS => BigSyntomicOver.topology B S hS
  | .fppf, B, S, hS => BigFppfOver.topology B S hS

/-- The topology of a localized big site is the localization of the topology of the big site. -/
theorem overTopology_eq_over {τ : CoveringTopology}
    (B : BigSite.{u} τ) (S : Scheme.{u}) (hS : S.size < cutoff τ B) :
    overTopology τ B S hS = (siteTopology τ B).over (base B S hS) := by
  cases τ with
  | zariski => exact BigZariskiOver.topology_eq_over B ⟨S, hS⟩
  | etale => exact bigEtaleOver_topology_eq B S hS
  | smooth => rfl
  | syntomic => rfl
  | fppf => rfl

variable (τ : CoveringTopology) (B : BigSite.{u} τ) (S : Scheme.{u})
  (hS : S.size < cutoff τ B)

/-- A big site has finite wide pullbacks. -/
instance hasFiniteWidePullbacks_siteCategory :
    HasFiniteWidePullbacks (siteCategory B) :=
  hasFiniteWidePullbacks_of_hasFiniteLimits _

/-- A localized big site has finite wide pullbacks. -/
instance hasFiniteWidePullbacks_overBase :
    HasFiniteWidePullbacks (Over (base B S hS)) :=
  hasFiniteWidePullbacks_of_hasFiniteLimits _

end AlgebraicGeometry
