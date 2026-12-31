/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Etale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules. It was changed by Pat Lank in 2026.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Preliminaries.SetTheory.Basic
public import Preliminaries.SitesAndSheaves.Pretopology.SmallSubsite
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Big étale sites of schemes of bounded size

## Main definitions

* `AlgebraicGeometry.SchemeBelow`: the category of schemes of size below a cardinal `κ`, with its
  inclusion `AlgebraicGeometry.schemeBelowInclusion` into all schemes.
* `AlgebraicGeometry.IsBigSchemeCutoff`: the category `SchemeBelow κ` has the countable limits and
  colimits that exist for schemes.
* `AlgebraicGeometry.IsEtaleCovering`: a family in `SchemeBelow κ` is an étale covering.
* `AlgebraicGeometry.BigEtaleSite`: a big étale site, with underlying category `SchemeBelow κ`.
* `AlgebraicGeometry.BigEtaleSite.topology`: its topology.

## Main results

* `AlgebraicGeometry.BigEtaleSite.mem_precoverage_iff`: the coverings of the precoverage are the
  presieves of the chosen families.

## Implementation notes

A big étale site in the sense of [Stacks, Tag 021A] has a set of objects and a set of coverings. The
objects of `BigEtaleSite` form an essentially small class instead: all schemes of size below the
cutoff. Its coverings are all étale coverings whose index set has cardinality at most a bound.

## References

* [Stacks Project, Tag 000J](https://stacks.math.columbia.edu/tag/000J)
* [Stacks Project, Tag 000X](https://stacks.math.columbia.edu/tag/000X)
* [Stacks Project, Tag 021A](https://stacks.math.columbia.edu/tag/021A)
-/

@[expose] public section

open Cardinal CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The property of a scheme to have size below `κ`. It is an abbreviation, so that a proof of
`X.size < κ` is one of the property. -/
abbrev schemeSizeBelow (κ : Cardinal.{u}) : ObjectProperty Scheme.{u} :=
  fun X ↦ X.size < κ

/-- The category of schemes of size below `κ`. It is an abbreviation, so that the instances of
full subcategories apply. -/
abbrev SchemeBelow (κ : Cardinal.{u}) := (schemeSizeBelow κ).FullSubcategory

/-- The inclusion of the schemes of size below `κ` into all schemes. -/
abbrev schemeBelowInclusion (κ : Cardinal.{u}) : SchemeBelow κ ⥤ Scheme.{u} :=
  (schemeSizeBelow κ).ι

/-- The cardinal `κ` is a strong limit cardinal of uncountable cofinality, and `SchemeBelow κ`
satisfies conditions (3) and (4) of [Stacks, Tag 000J]: a countable diagram in `SchemeBelow κ` has
a limit (or a colimit) there if and only if it has one in the category of schemes, and the natural
morphism between the two is an isomorphism.
The diagram categories range over the countable categories in `Type`; every countable category is
equivalent to one of these. -/
@[stacks 000J]
structure IsBigSchemeCutoff (κ : Cardinal.{u}) : Prop where
  /-- The cutoff is a strong limit cardinal. -/
  isStrongPrelimit : κ.IsStrongPrelimit
  /-- The cutoff has uncountable cofinality. -/
  aleph0_lt_cof : ℵ₀ < κ.ord.cof
  /-- A countable diagram has a limit in `SchemeBelow κ` if and only if it has one in the category
  of schemes. -/
  hasLimit_iff_of_smallCategory : ∀ (J : Type) [SmallCategory J] [CountableCategory J]
    (F : J ⥤ SchemeBelow κ),
    Limits.HasLimit F ↔ Limits.HasLimit (F ⋙ schemeBelowInclusion κ)
  /-- The natural morphism from the limit in `SchemeBelow κ` to the limit in the category of schemes
  is an isomorphism. -/
  isIso_limit_post_of_smallCategory : ∀ (J : Type) [SmallCategory J] [CountableCategory J]
    (F : J ⥤ SchemeBelow κ) [Limits.HasLimit F] [Limits.HasLimit (F ⋙ schemeBelowInclusion κ)],
    IsIso (Limits.limit.post F (schemeBelowInclusion κ))
  /-- A countable diagram has a colimit in `SchemeBelow κ` if and only if it has one in the category
  of schemes. -/
  hasColimit_iff_of_smallCategory : ∀ (J : Type) [SmallCategory J] [CountableCategory J]
    (F : J ⥤ SchemeBelow κ),
    Limits.HasColimit F ↔ Limits.HasColimit (F ⋙ schemeBelowInclusion κ)
  /-- The natural morphism from the colimit in the category of schemes to the colimit in
  `SchemeBelow κ` is an isomorphism. -/
  isIso_colimit_post_of_smallCategory : ∀ (J : Type) [SmallCategory J] [CountableCategory J]
    (F : J ⥤ SchemeBelow κ) [Limits.HasColimit F]
    [Limits.HasColimit (F ⋙ schemeBelowInclusion κ)],
    IsIso (Limits.colimit.post F (schemeBelowInclusion κ))

/-- A cardinal with `IsBigSchemeCutoff` is uncountable. -/
theorem IsBigSchemeCutoff.aleph0_lt {κ : Cardinal.{u}} (hκ : IsBigSchemeCutoff κ) :
    ℵ₀ < κ :=
  hκ.aleph0_lt_cof.trans_le ((Ordinal.cof_le_card _).trans_eq (Cardinal.card_ord κ))

/-- A family of morphisms in `SchemeBelow κ` is an étale covering if it is one in the category of
schemes. -/
abbrev IsEtaleCovering {κ : Cardinal.{u}}
    (𝒰 : Covering.{u + 1, u, u + 1} (SchemeBelow κ)) : Prop :=
  (𝒰.2.map (schemeBelowInclusion κ)).presieve₀ ∈
    Scheme.etalePrecoverage ((schemeBelowInclusion κ).obj 𝒰.1)

/-- A big étale site of schemes of bounded size: the category of schemes of size below a cardinal
`cutoff`, with all étale coverings whose index set has cardinality at most `coveringBound`. The
site contains an initial set of schemes and an initial set of étale coverings of these.
The site of [Stacks, Tag 021A] has a set of objects and a set of coverings; this one is equivalent
to such a site. -/
@[stacks 021A "a size-bounded variant, equivalent by stacksBigEtaleSiteEquivalence"]
structure BigEtaleSite where
  /-- The initial set of schemes. -/
  S₀ : Set Scheme.{u}
  /-- The initial schemes form a small set. -/
  small_S₀ : Small.{u} S₀
  /-- The bound for the size of the schemes of the site. -/
  cutoff : Cardinal.{u}
  /-- The underlying category has the countable limits and colimits that exist for schemes. -/
  isBigSchemeCutoff : IsBigSchemeCutoff cutoff
  /-- The initial schemes belong to the site. -/
  mem_cutoff_of_mem : ∀ X ∈ S₀, X.size < cutoff
  /-- The initial set of coverings. -/
  initialCoverings : Set (Covering (SchemeBelow cutoff))
  /-- The initial coverings form a small set. -/
  small_initialCoverings : Small.{u + 1} initialCoverings
  /-- The initial coverings are families of morphisms between initial schemes. -/
  initial_objects_mem : ∀ 𝒰 ∈ initialCoverings,
    (schemeBelowInclusion cutoff).obj 𝒰.1 ∈ S₀ ∧
      ∀ i, (schemeBelowInclusion cutoff).obj (𝒰.2.X i) ∈ S₀
  /-- The initial coverings are étale coverings. -/
  initialCoverings_etale : ∀ 𝒰 ∈ initialCoverings, IsEtaleCovering 𝒰
  /-- The bound for the index sets of the coverings of the site. -/
  coveringBound : Cardinal.{u + 1}
  /-- The limit ordinal in the construction of the set of coverings; nothing else depends on it. -/
  coveringOrdinal : Ordinal.{u + 1}
  /-- It is a limit ordinal. -/
  coveringOrdinal_isSuccLimit : Order.IsSuccLimit coveringOrdinal
  /-- The initial coverings are coverings of the site. -/
  initialCoverings_bounded : ∀ 𝒰 ∈ initialCoverings,
    CovBounded IsEtaleCovering coveringBound 𝒰
  /-- The coverings satisfy the axioms of a site. -/
  coverings_isSite : IsSite (CovBounded (IsEtaleCovering (κ := cutoff)) coveringBound)
  /-- Every étale covering is combinatorially equivalent to a covering of the site. -/
  exists_covering_rep : ∀ 𝒰 : Covering (SchemeBelow cutoff), IsEtaleCovering 𝒰 →
    ∃ 𝒱 : Covering (SchemeBelow cutoff),
      CovBounded IsEtaleCovering coveringBound 𝒱 ∧ Covering.CombEquiv 𝒰 𝒱

namespace BigEtaleSite

/-- The cutoff of a big étale site is uncountable. -/
theorem aleph0_lt_cutoff (B : BigEtaleSite.{u}) : ℵ₀ < B.cutoff :=
  B.isBigSchemeCutoff.aleph0_lt

/-- The initial schemes form a small set. -/
instance (B : BigEtaleSite.{u}) : Small.{u} B.S₀ := B.small_S₀

/-- The initial coverings form a small set. -/
instance (B : BigEtaleSite.{u}) : Small.{u + 1} B.initialCoverings :=
  B.small_initialCoverings

/-- The underlying category of a big étale site. -/
abbrev Scheme (B : BigEtaleSite.{u}) := SchemeBelow B.cutoff

/-- The inclusion of a big étale site into all schemes. -/
abbrev inclusion (B : BigEtaleSite.{u}) : B.Scheme ⥤ AlgebraicGeometry.Scheme.{u} :=
  schemeBelowInclusion B.cutoff

/-- The scheme `X` belongs to the site: its size is below the cutoff. -/
abbrev Contains (B : BigEtaleSite.{u}) (X : AlgebraicGeometry.Scheme.{u}) : Prop :=
  X.size < B.cutoff

/-- A scheme that belongs to the site, as an object of it. -/
abbrev obj (B : BigEtaleSite.{u}) (X : AlgebraicGeometry.Scheme.{u})
    (hX : B.Contains X) : B.Scheme := ⟨X, hX⟩

/-- The coverings of a big étale site. -/
abbrev IsCovering (B : BigEtaleSite.{u}) : Covering B.Scheme → Prop :=
  CovBounded IsEtaleCovering B.coveringBound

/-- The precoverage given by the coverings of a big étale site. -/
def precoverage (B : BigEtaleSite.{u}) : Precoverage B.Scheme where
  coverings X := {R | ∃ 𝒰 : PreZeroHypercover.{u + 1} X, R = 𝒰.presieve₀ ∧
    B.IsCovering ⟨X, 𝒰⟩}

/-- A presieve is in the precoverage of a big étale site if and only if it is the presieve of a
covering. -/
theorem mem_precoverage_iff (B : BigEtaleSite.{u}) {X : B.Scheme} {R : Presieve X} :
    R ∈ B.precoverage X ↔ ∃ 𝒰 : PreZeroHypercover.{u + 1} X, R = 𝒰.presieve₀ ∧
      B.IsCovering ⟨X, 𝒰⟩ := Iff.rfl

/-- The topology generated by the coverings of a big étale site. -/
abbrev topology (B : BigEtaleSite.{u}) : GrothendieckTopology B.Scheme :=
  B.precoverage.toGrothendieck

namespace IsCovering

/-- A covering of a big étale site is an étale covering. -/
theorem etale {B : BigEtaleSite.{u}} {𝒰 : Covering B.Scheme}
    (h𝒰 : B.IsCovering 𝒰) : IsEtaleCovering 𝒰 := h𝒰.1

end IsCovering

end BigEtaleSite

add_to_sga "3 IV 6.3" AlgebraicGeometry.Scheme.etaleTopology
add_to_sga "4 VII 1.2" AlgebraicGeometry.Scheme.etaleTopology
add_to_sga "4 VII 1.3" AlgebraicGeometry.Scheme.etaleTopology
add_to_sga "4 XVII 0.10" "étale topology on Sch" AlgebraicGeometry.Scheme.etaleTopology

end AlgebraicGeometry
