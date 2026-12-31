/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Smooth/BigSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules, docstrings and proofs. It was changed by Pat
Lank in 2026.
-/
module

public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SetTheory.Topologies.Etale
public import Preliminaries.SitesAndSheaves.Pretopology.SmallSubsite
public import Preliminaries.Tags.StacksAttribute

/-!
# The big smooth site

A big smooth site is the category of the schemes below a cardinal with a set of smooth coverings
that represents every smooth covering up to combinatorial equivalence.  It contains a prescribed set
of schemes and of coverings.

## Main definitions

* `AlgebraicGeometry.SmoothCovering`
* `AlgebraicGeometry.BigSmoothSite`
* `AlgebraicGeometry.BigSmoothSite.grothendieckTopology`

## Implementation notes

The structure keeps the coverings and not only their topology, since sites with different bounds can
have comparable topologies.

## References

* [Stacks Project, Tag 03WY](https://stacks.math.columbia.edu/tag/03WY)
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- A smooth covering in a cutoff category of schemes: after applying the full-subcategory
inclusion, the family is a jointly surjective family of smooth morphisms of schemes. -/
def SmoothCovering (κ : Cardinal.{u})
    (𝒰 : Covering.{u + 1, u, u + 1} (AlgebraicGeometry.SchemeBelow κ)) : Prop :=
  Presieve.ofArrows (fun i ↦ (𝒰.2.X i).1)
      (fun i ↦ (ObjectProperty.ι _).map (𝒰.2.f i)) ∈
    Scheme.precoverage (@Smooth.{u}) 𝒰.1.1

/-- A big smooth site: a cardinal that bounds the schemes, a set of smooth coverings of these
schemes, and the prescribed sets `S₀` and `Cov₀` of schemes and coverings that they contain. -/
@[stacks 03WY]
structure BigSmoothSite where
  /-- The prescribed set `S₀` of schemes. -/
  initialSchemes : Set Scheme.{u}
  /-- The prescribed collection of schemes is small in the ambient universe. -/
  initialSchemes_small : Small.{u} initialSchemes
  /-- The cardinal defining the full subcategory `Sch_κ`. -/
  cutoff : Cardinal.{u}
  /-- The cutoff `κ` is a strong limit cardinal of uncountable cofinality, and a countable diagram
  of schemes of size below `κ` has the same limits and colimits among these as among all schemes
  ([Stacks Project, Tag 000J]). -/
  isBigSchemeCutoff : IsBigSchemeCutoff cutoff
  /-- Every scheme prescribed in `S₀` belongs to `Sch_κ`. -/
  contains_initialScheme : ∀ X ∈ initialSchemes, X.size < cutoff
  /-- The prescribed set `Cov₀` of smooth covering families among the schemes in `S₀`. -/
  initialCoverings : Set (Covering (AlgebraicGeometry.SchemeBelow cutoff))
  /-- The prescribed collection of coverings is small. -/
  initialCoverings_small : Small.{u + 1} initialCoverings
  /-- Every prescribed covering is smooth. -/
  initialCoverings_smooth : ∀ 𝒰 ∈ initialCoverings, SmoothCovering cutoff 𝒰
  /-- The target and sources of every prescribed covering belong to `S₀`. -/
  initialCoverings_among_initialSchemes : ∀ 𝒰 ∈ initialCoverings,
    𝒰.1.1 ∈ initialSchemes ∧ ∀ i, (𝒰.2.X i).1 ∈ initialSchemes
  /-- The cardinal bound selecting the covering families of the site. -/
  coveringBound : Cardinal.{u + 1}
  /-- The limit ordinal accompanying the selected covering set. -/
  coveringOrdinal : Ordinal.{u + 1}
  /-- The selected ordinal is a limit ordinal. -/
  coveringOrdinal_isSuccLimit : Order.IsSuccLimit coveringOrdinal
  /-- Every prescribed covering belongs to the selected bounded collection. -/
  contains_initialCovering : ∀ 𝒰 ∈ initialCoverings,
    CovBounded (SmoothCovering cutoff) coveringBound 𝒰
  /-- The selected bounded smooth coverings satisfy the site axioms. -/
  covering_isSite : IsSite (CovBounded (SmoothCovering cutoff) coveringBound)
  /-- Every smooth covering is combinatorially equivalent to a selected covering. -/
  has_coveringRepresentative : ∀ 𝒰, SmoothCovering cutoff 𝒰 →
    ∃ 𝒰', CovBounded (SmoothCovering cutoff) coveringBound 𝒰' ∧
      Covering.CombEquiv 𝒰 𝒰'

namespace BigSmoothSite

/-- The cutoff of a big smooth site is uncountable. -/
theorem aleph0_lt_cutoff (B : BigSmoothSite.{u}) : Cardinal.aleph0 < B.cutoff :=
  B.isBigSchemeCutoff.aleph0_lt

/-- The underlying category of a big smooth site. -/
abbrev category (S : BigSmoothSite.{u}) : Type (u + 1) :=
  AlgebraicGeometry.SchemeBelow S.cutoff

/-- The chosen collection of covering families of a big smooth site. -/
abbrev IsCovering (S : BigSmoothSite.{u}) : Covering S.category → Prop :=
  CovBounded (SmoothCovering S.cutoff) S.coveringBound

/-- The precoverage whose members are the presieves represented by the chosen covering
families. -/
def precoverage (S : BigSmoothSite.{u}) : Precoverage S.category where
  coverings X := { R | ∃ 𝒰 : PreZeroHypercover.{u + 1} X,
    S.IsCovering ⟨X, 𝒰⟩ ∧ R = 𝒰.presieve₀ }

/-- The Grothendieck topology generated by the chosen smooth covering families. -/
abbrev grothendieckTopology (S : BigSmoothSite.{u}) :
    GrothendieckTopology S.category :=
  S.precoverage.toGrothendieck

end BigSmoothSite

end AlgebraicGeometry
