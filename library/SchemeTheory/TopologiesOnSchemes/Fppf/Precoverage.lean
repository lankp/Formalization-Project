/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fppf/Precoverage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage

/-!
# The precoverage of a big fppf site, and the families inside a covering sieve

The covering families of a big fppf site were specified by hand, as the *bounded* fppf covering
families of Stacks 000X. This file identifies the precoverage they present with the fppf
precoverage of all schemes comapped along the site's inclusion, which is what lets closure under
isomorphisms, base change and composition be inherited from the corresponding properties of
`AlgebraicGeometry.Scheme.fppfPrecoverage` instead of being reproved. The cardinality bound is
invisible to the comparison: by `AlgebraicGeometry.BigFppfSite.fppf_has_representative` every
fppf covering family of the site is combinatorially equivalent to a bounded one, and
combinatorially equivalent families present the same presieve.

The point of doing this is the last two results. A hypothesis of local essential surjectivity —
as in Stacks 045D — produces a *covering sieve* of an object of the big fppf site of `S`, while a
locality hypothesis on a property of morphisms, `CategoryTheory.MorphismProperty.IsLocalAtTarget`
for `AlgebraicGeometry.Space.Topology.fppf.precoverage`, consumes a covering *family*. With the
four stability properties in hand, Mathlib's
`CategoryTheory.Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition` extracts from a
covering sieve a covering family contained in it, and
`AlgebraicGeometry.exists_family_of_mem_topology` records the result in the form
`AlgebraicGeometry.Space.isFppfCovering_yoneda_map` consumes: a family of morphisms of the site
which is flat, locally of finite presentation and jointly surjective, every member of which is an
arrow of the given sieve.

## Main results

* `AlgebraicGeometry.bigFppfPrecoverage_eq_comap`: the site's precoverage is the fppf precoverage
  of schemes, comapped along the inclusion.
* The instances record that the site's precoverage has isomorphisms and is stable under base
  change and composition, and has pullbacks.

## Implementation notes

The three identifications are the fppf analogues of
`AlgebraicGeometry.bigEtalePrecoverage_eq_comap` and its companions, and the proofs are the same.
`AlgebraicGeometry.Scheme.fppfPrecoverage` is already known to Mathlib to be stable under base
change and under composition; only `CategoryTheory.Precoverage.HasIsos` has to be supplied, and
it is the observation that an isomorphism of schemes is flat, locally of finite presentation and
surjective.

`AlgebraicGeometry.exists_family_of_mem_topology` is stated with the family's target spelled `U`
and its members `Over.homMk (m i) : Over.mk (m i ≫ U.hom) ⟶ U`, which is the shape in which a
member of the family is a morphism *of the site over `S`* and at the same time the comparison
morphism of `CategoryTheory.OverShriek.isPullback_relocalizeRestrictMap`. Both the index type of
the family and the sieve live in `Type (u + 1)`, the universe of the site's underlying category.

## References

* [Stacks Project, Tag 021R](https://stacks.math.columbia.edu/tag/021R)
* [Stacks Project, Tag 021S](https://stacks.math.columbia.edu/tag/021S)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- An isomorphism of schemes is a one-member fppf covering family: it is flat, locally of finite
presentation and surjective. -/
instance fppfPrecoverage_hasIsos : Scheme.fppfPrecoverage.{u}.HasIsos := ⟨by
  intro X Y f hf
  have : IsIso f := hf
  exact f.singleton_mem_fppfPrecoverage⟩

/-- **The precoverage of a big fppf site is the fppf precoverage of schemes comapped along the
site's inclusion.** The cardinality bound on the chosen families is invisible here: a presieve
which is fppf after inclusion is presented by *some* family, and that family is combinatorially
equivalent to a bounded one presenting the same presieve. -/
theorem bigFppfPrecoverage_eq_comap (B : BigFppfSite.{u}) :
    B.precoverage = Scheme.fppfPrecoverage.comap B.inclusion := by
  ext X R
  rw [Precoverage.mem_comap_iff]
  constructor
  · rintro ⟨E, rfl, hE⟩
    exact Precoverage.mem_comap_iff.1 hE.1
  · intro hR
    let E : PreZeroHypercover.{u + 1} X := ⟨R.uncurry, fun i => i.1.1, fun i => i.1.2⟩
    have hE : E.presieve₀ = R := by
      funext Y g
      refine propext ⟨?_, fun hg => Presieve.ofArrows.mk (⟨⟨Y, g⟩, hg⟩ : R.uncurry)⟩
      rintro ⟨i⟩
      exact i.2
    have hEt : IsFppfCovering ⟨X, E⟩ := by
      change E.presieve₀ ∈ (Scheme.fppfPrecoverage.comap B.inclusion).coverings X
      rwa [Precoverage.mem_comap_iff, hE]
    obtain ⟨V, hV, hXV, hcomb⟩ := B.fppf_has_representative ⟨X, E⟩ hEt
    cases hXV
    exact ⟨V.2, hE.symm.trans
      (PreZeroHypercover.presieve₀_eq_of_combinatoriallyEquivalent hcomb), hV⟩

/-- The precoverage of a big fppf site has isomorphisms. -/
instance bigFppfPrecoverage_hasIsos (B : BigFppfSite.{u}) : B.precoverage.HasIsos := by
  rw [bigFppfPrecoverage_eq_comap B]
  infer_instance

/-- The precoverage of a big fppf site is stable under base change. -/
instance bigFppfPrecoverage_isStableUnderBaseChange (B : BigFppfSite.{u}) :
    B.precoverage.IsStableUnderBaseChange := by
  rw [bigFppfPrecoverage_eq_comap B]
  infer_instance

/-- The precoverage of a big fppf site is stable under composition. -/
instance bigFppfPrecoverage_isStableUnderComposition (B : BigFppfSite.{u}) :
    B.precoverage.IsStableUnderComposition := by
  rw [bigFppfPrecoverage_eq_comap B]
  infer_instance

/-- The members of a covering family of a big fppf site admit fibre products with any morphism to
the family's target. -/
instance bigFppfPrecoverage_hasPullbacks (B : BigFppfSite.{u}) :
    B.precoverage.HasPullbacks := by
  rw [bigFppfPrecoverage_eq_comap B]
  infer_instance

end AlgebraicGeometry

end
