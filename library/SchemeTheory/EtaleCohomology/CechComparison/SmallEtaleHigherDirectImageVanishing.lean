/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/CechComparison/SmallEtaleHigherDirectImageVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.EtaleCohomology.CechComparison.QuasiCoherentAffineAcyclicity
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Sheafify
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOnSites.HigherDirectImage.PushforwardVanishingOnACover
public import Preliminaries.CohomologyOfSheaves.CompactSubset.RestrictionUnivLE

/-!
# The higher direct images of the associated module along `S_étale ⟶ S_Zar` vanish

Let `S` be a scheme and `F` a quasi-coherent `𝒪_S`-module, and let `Fᵃ` be the associated module
of [Stacks, Tag 03DU], read as an abelian sheaf on the small étale site of `S`.  This file proves
that the higher direct images of `Fᵃ` along the comparison `ε : S_étale ⟶ S_Zar` vanish, which is
the hypothesis of the Leray collapse
`DCAG.Cohomology.BiggerSite.sheafCohomologyPushforwardIso` and the last input of
[Stacks, Tag 03P2] other than the identification `ε_* Fᵃ ≅ ℱ`.

Everything is in place: the affine opens of `S` form a basis, an affine open read in the small
étale site is an affine object of it — definitionally — and the higher cohomology of `Fᵃ` at an
affine object vanishes by
`AlgebraicGeometry.isZero_sheafCohomology_succ_smallEtaleAffine`.  The criterion that turns that
into the vanishing of the higher direct images is
`DCAG.Cohomology.HigherDirectImageOnACover.isZero_rightDerived_pushforward_of_presieve`.

## Main definitions

* `AlgebraicGeometry.affineOpensPresieve`: the affine opens contained in a given open, as a
  presieve.

## Main results

* `AlgebraicGeometry.generate_affineOpensPresieve_mem`: it generates a covering sieve.

## Implementation notes

The covering family is a *presieve* and not a sieve, which is why the criterion is applied in
its presieve form: an open subset of an affine open need not be affine, so the affine opens
below a given open are not downward closed.

`AlgebraicGeometry.opensToEtale` is the functor to use, with
`AlgebraicGeometry.opensToEtale_isContinuous` its continuity instance, stated for exactly the
two topologies the acyclicity statement is about.  The other candidates in the library are
functors into *other* sites — `AlgebraicGeometry.SmallEtale.opensToSmallEtale` lands in the
size-bounded small étale site `AlgebraicGeometry.SmallEtale`, not in
`AlgebraicGeometry.Scheme.Etale` — and do not compose with the acyclicity.

The `Ext` universe of `CategoryTheory.Sheaf.H'` is the morphism universe `u` of the small étale
site on both sides of the step: in the acyclicity statement because the instance priority is
flipped there, and here because
`DCAG.Cohomology.FreeYonedaUnivLE.sheafCohomologyIsoRightDerivedSections` asks for
`CategoryTheory.HasExt.{u}` outright, so no second flip is needed.

## References

* [Stacks Project, Tag 03P2](https://stacks.math.columbia.edu/tag/03P2)
* [Stacks Project, Tag 072W](https://stacks.math.columbia.edu/tag/072W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.HigherDirectImageOnACover

universe u

namespace AlgebraicGeometry

variable (S : Scheme.{u})

/-- The affine opens of `S` contained in a given open, as a presieve on that open.  Not a
sieve: an open subset of an affine open need not be affine. -/
public def affineOpensPresieve (V : S.Opens) : Presieve V :=
  fun W _ ↦ IsAffineOpen W

/-- **The affine opens below an open generate a covering sieve of it**, the affine opens of a
scheme being a basis of its topology. -/
public theorem generate_affineOpensPresieve_mem (V : S.Opens) :
    Sieve.generate (affineOpensPresieve S V) ∈ Opens.grothendieckTopology S V := by
  rw [Opens.mem_grothendieckTopology]
  intro x hx
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open hx V.2
  exact ⟨W, homOfLE hWV, ⟨W, 𝟙 W, homOfLE hWV, hW, by simp⟩, hxW⟩

end AlgebraicGeometry

end
