/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/BigSites/StandardCoveringSieves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: corrected; reduced to the declarations that this library needs; names of modules.
It was changed by Pat Lank in 2026; results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.BigSites.CoveringRefinesSieve
public import SchemeTheory.TopologiesOnSchemes.BigSites.AbelianSheaves
public import SchemeTheory.TopologiesOnSchemes.BigSites.ChangeOfBigSites
public import SchemeTheory.Descent.Topologies.StandardCoveringDisjointUnion
public import SchemeTheory.EtaleCohomology.Topologies.StandardRefinement

/-!
# Standard coverings as covering sieves of a localized big site

Fix one of the five big sites `B` of a topology `τ` and localize it at a scheme `S` of the
site, giving the site `Over (base B S hS)` with the topology
`AlgebraicGeometry.overTopology`.  This file relates the *standard* `τ`-coverings of
[Stacks, Tag 03X9] — finite families of affines over an affine, of the standard affine form
attached to `τ` — to the covering sieves of that localized site, in both directions, and
uniformly in `τ`.

The two directions are:

* a standard `τ`-covering of the scheme underlying an object `U` lifts to a family in the
  localized site and generates a covering sieve of `U` (its members are below the cutoff of
  `B`, since a standard morphism is locally of finite presentation and quasi-compact, or an
  open immersion);
* every covering sieve of an object with affine total space contains such a lifted standard
  covering, by [Stacks, Tag 03XA].

Together these say that the lifted standard coverings are *cofinal* among the coverings of the
objects with affine total space, which is the hypothesis `hCovCofinal` of the Čech-vanishing
criterion `DCAG.CechSite.sheafCohomology_isZero_of_cechCohomology_isZero_of_functor`.

## Main definitions

* `AlgebraicGeometry.bigSitePrecoverage`: the precoverage presenting the topology of a big
  site, uniformly in `τ`.

## Main results

* `AlgebraicGeometry.siteTopology_eq_toGrothendieck`,
  `AlgebraicGeometry.mem_bigSitePrecoverage_iff` and
  `AlgebraicGeometry.exists_isCovering_refining_sieve`: the uniform-in-`τ` form of the relation
  between a big site's chosen covering families and its covering sieves.  The remaining half of
  that relation, `AlgebraicGeometry.generate_mem_siteTopology`, is proved upstream in
  `SchemeTheory.TopologiesOnSchemes.BigSites.ChangeOfBigSites`.

## Implementation notes

No `@[stacks]` attribute is attached to anything here.  The two mathematical inputs are
[Stacks, Tag 03XA] (`AlgebraicGeometry.exists_standardCovering_refinement`, already in the
library) and the per-topology statements that a `τ`-covering of an object of a big site has a
combinatorially equivalent chosen representative, which are structure fields of the five big
sites; what this file adds is their uniform-in-`τ` packaging and the transport to the
localization, neither of which is the content of a tag.

**What is not here.**  Of the hypotheses of the Čech-vanishing criterion, the third clause of
`hCovObjects` — that the iterated fibre products of a selected covering again have affine total
space — is *not* proved in this file, and neither is the Čech-vanishing hypothesis `hCech`
itself.  Nothing below assumes either of them: every statement in this file is unconditional.

Instance search cannot see through the `AlgebraicGeometry.overTopology` dispatch, which is why
`StacksFrontier/AlgebraicGeometry/Topologies/BigSites/OverTopologyInstances.lean` exists; for the
same reason every statement below that mentions a per-topology notion is proved by an explicit
five-way `cases τ` rather than by unfolding.

The chosen covering families of a big site are indexed in `Type (u + 1)`, while the
covering-index universe of the Čech-vanishing criterion is `Type u`.  Combinatorial
equivalence of [Stacks, Tag 00VU] (1) is universe-polymorphic in the two index types and
implies equality of the generated presieves, so a `Type u`-indexed family is compared with a
`Type (u + 1)`-indexed representative directly, with no reindexing lemma in between; the
`ULift` of the index type is what crosses the gap.

## References

* [Stacks Project, Tag 03X9](https://stacks.math.columbia.edu/tag/03X9)
* [Stacks Project, Tag 03XA](https://stacks.math.columbia.edu/tag/03XA)
* [Stacks Project, Tag 03WV](https://stacks.math.columbia.edu/tag/03WV)
* [Stacks Project, Tag 03WW](https://stacks.math.columbia.edu/tag/03WW)
* [Stacks Project, Tag 03WX](https://stacks.math.columbia.edu/tag/03WX)
* [Stacks Project, Tag 00VU](https://stacks.math.columbia.edu/tag/00VU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry

/-! ### The chosen covering families of a big site, uniformly in the topology -/

section SiteTopology

variable (τ : CoveringTopology) (B : BigSite.{u} τ)

/-- The precoverage presenting the topology of a big site: its members are the presieves of the
site's own chosen covering families.  This is the uniform-in-`τ` form of the five
`precoverage` definitions. -/
public def bigSitePrecoverage : (τ : CoveringTopology) → (B : BigSite.{u} τ) →
    Precoverage (siteCategory B)
  | .zariski, B => B.precoverage
  | .etale, B => B.precoverage
  | .smooth, B => B.precoverage
  | .syntomic, B => B.precoverage
  | .fppf, B => B.precoverage

/-- The topology of a big site is generated by the presieves of its chosen covering
families. -/
public theorem siteTopology_eq_toGrothendieck :
    siteTopology τ B = (bigSitePrecoverage τ B).toGrothendieck := by
  cases τ <;> rfl

/-- A presieve belongs to the precoverage of a big site exactly when it is the presieve of one
of the site's chosen covering families. -/
public theorem mem_bigSitePrecoverage_iff {X : siteCategory B} {R : Presieve X} :
    R ∈ bigSitePrecoverage τ B X ↔
      ∃ E : PreZeroHypercover X, isCovering τ B ⟨X, E⟩ ∧ R = E.presieve₀ := by
  cases τ with
  | zariski => rfl
  | smooth => rfl
  | etale | syntomic | fppf =>
      constructor <;> rintro ⟨E, h₁, h₂⟩ <;> exact ⟨E, h₂, h₁⟩

/-- A chosen covering family of a big site is a `τ`-covering of schemes. -/
public theorem mem_precoverage_of_isCovering {X : siteCategory B}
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

end SiteTopology

/-! ### Size bounds inside a big site -/

section Size

variable (τ : CoveringTopology) (B : BigSite.{u} τ)

/-- The cutoff of a big site satisfies the conditions of Stacks 000J. -/
public theorem isBigSchemeCutoff_cutoff : IsBigSchemeCutoff (cutoff τ B) := by
  cases τ <;> exact B.isBigSchemeCutoff

/-- The cutoff of a big site is uncountable. -/
public theorem aleph0_lt_cutoff' : Cardinal.aleph0 < cutoff τ B :=
  (isBigSchemeCutoff_cutoff τ B).aleph0_lt

/-- The cutoff of a big site is a strong prelimit cardinal. -/
public theorem cutoff_isStrongPrelimit : Cardinal.IsStrongPrelimit (cutoff τ B) :=
  (isBigSchemeCutoff_cutoff τ B).isStrongPrelimit

/-- An affine scheme locally of finite type over an object of a big site is again an object of
the big site: it is covered by the single affine open `⊤`, so
`AlgebraicGeometry.Scheme.size_lt_of_locallyOfFiniteType_of_affineCover` applies with a
one-element index type. -/
public theorem size_lt_cutoff_of_isAffine_of_locallyOfFiniteType {X : Scheme.{u}} [IsAffine X]
    {Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] (hY : Y.size < cutoff τ B) :
    X.size < cutoff τ B := by
  have hcov : (⨆ _ : ULift.{u} Unit, (⟨⊤, isAffineOpen_top X⟩ : X.affineOpens).1) = ⊤ := by
    ext x; simp
  have hI : Cardinal.mk (ULift.{u} Unit) ≤ Y.size ^ Cardinal.aleph0 :=
    calc
      Cardinal.mk (ULift.{u} Unit) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
      _ ≤ Y.size := Scheme.aleph0_le_size _
      _ ≤ Y.size ^ Cardinal.aleph0 := Cardinal.self_le_power _ (by simp)
  exact Scheme.size_lt_of_locallyOfFiniteType_of_affineCover (aleph0_lt_cutoff' τ B)
    (cutoff_isStrongPrelimit τ B) f (fun _ => ⟨⊤, isAffineOpen_top X⟩) hcov hI hY

end Size

/-! ### Covering sieves of a localized big site -/

section Localized

variable (τ : CoveringTopology) (B : BigSite.{u} τ) (S : Scheme.{u})
  (hS : S.size < cutoff τ B)

/-! ### The data of the Čech-vanishing criterion -/

/-- The underlying category of a big site has finite wide pullbacks: it has finite limits by
[Stacks, Tag 022K]. -/
public instance hasFiniteWidePullbacks_siteCategory :
    HasFiniteWidePullbacks (siteCategory B) :=
  hasFiniteWidePullbacks_of_hasFiniteLimits _

/-- A localized big site has finite wide pullbacks, so each of its slices has finite limits.
This is what makes the iterated fibre products of a covering exist. -/
public instance hasFiniteWidePullbacks_overBase :
    HasFiniteWidePullbacks (Over (base B S hS)) :=
  hasFiniteWidePullbacks_of_hasFiniteLimits _

end Localized

end AlgebraicGeometry
