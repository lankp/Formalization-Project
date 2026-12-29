/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SmallEtaleStructureSheafPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Perfect.StructureSheafPerfect
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFinitenessEtaleChart

/-!
# The structure sheaf of an algebraic space is a perfect object

Let `F` be an algebraic space over a scheme `S`.  Its small étale ringed site
`AlgebraicGeometry.Space.smallEtaleRingedSite` is an `AlgebraicGeometry.RingedSite.{u + 1, u, u}`:
the objects of the site live one universe above the sections of the structure sheaf.  The
structure sheaf placed in degree zero is a perfect object of `D(𝒪_F)` in the sense of
Stacks 08G5, by `AlgebraicGeometry.RingedSite.isPerfect_derivedStructureSheaf`, which is stated
for a ringed site with independent universes.

**Nothing here is a clause of a Stacks tag and nothing here is tagged.**  These are inhabitants
of the perfectness hypotheses of the tagged statements about an algebraic space — Stacks 08HK,
08HL, 08HM, 09RI, 0CRU, 0DNC and 0DNF all bind
`(AlgebraicGeometry.Space.smallEtaleRingedSite …).IsPerfect` — and not part of any assertion.

## Main results

* `AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify_over_addCommGrpCat`: presheaves of
  abelian groups with sections in the universe of the schemes sheafify on every slice of the
  small étale ringed site of `F`.

## Implementation notes

The slice sheafification instance is the one-level form of
`AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify_over_over`, proved the same way: a
`change` to the spelling in terms of `AlgebraicGeometry.Space.SmallEtale.topology`, which
instance search does not reach through the projections of the ringed site, followed by instance
search.

## References

* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
* [Stacks Project, Tag 04KH](https://stacks.math.columbia.edu/tag/04KH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u d

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- Presheaves of abelian groups with sections in the universe of the schemes sheafify on every
slice of the small étale ringed site of the algebraic space `F`, in the `∀`-quantified form that
the sheaves-of-modules API consumes.

This is the one-level form of
`AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify_over_over`; the projections of
`AlgebraicGeometry.Space.smallEtaleRingedSite` are not unfolded by instance search, so the
instance of `AlgebraicGeometry.Space.SmallEtale` does not fire at a goal phrased in terms of the
ringed site. -/
instance smallEtaleRingedSite_hasSheafify_over_addCommGrpCat :
    ∀ V : (smallEtaleRingedSite B S hS F hF).C,
      HasSheafify ((smallEtaleRingedSite B S hS F hF).J.over V) AddCommGrpCat.{u} := by
  change ∀ V : SmallEtale B S hS F,
    HasSheafify ((SmallEtale.topology B S hS F).over V) AddCommGrpCat.{u}
  infer_instance

end AlgebraicGeometry.Space

end
