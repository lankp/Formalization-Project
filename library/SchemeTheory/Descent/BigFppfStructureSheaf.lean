/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigFppfStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BaseSites
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import Preliminaries.Tags.StacksAttribute

/-!
# The structure sheaf of the big fppf site of a scheme

The presheaf `T ↦ Γ(T, 𝒪_T)` on the big fppf category of schemes over `S` is a sheaf of
rings.  This is fppf descent of functions, the structure-sheaf case of faithfully flat
descent for quasi-coherent modules.

The proof has the same three steps as the small étale case of the same tag.  Global functions
are an fpqc sheaf of types on the category of all schemes.  The canonical functor from the big
fppf category over `S` to all schemes is compatible-preserving, because that category has
fibre products and the functor preserves them.  And every covering sieve of the localized fppf
topology has an fpqc covering image, because the selected covering families of a big fppf site
are fppf coverings of schemes and the fppf precoverage is contained in the fpqc one.

## Implementation notes

The ring-valued conclusion of the tag, `AlgebraicGeometry.BigFppfOver.structure_isSheaf`, and
the structure sheaf `AlgebraicGeometry.BigFppfOver.structureSheaf` that packages it, are stated
in `SchemeTheory.Descent.Topologies.BigFppfStructureSheaf`, which this file imports and
re-exports.  They are the same two statements in either place — the sheaf condition on
`DCAG.Sites.structurePresheaf S (Over.post B.inclusion)` for the localized topology — so they
are stated once, there, where they carry the tag.  The descent route of this file reaches them
in one step from `isSheaf_globalSections` above, by
`DCAG.Sites.isSheaf_ringCat_of_isSheaf_forget`: the restriction maps are jointly injective on
a covering sieve, so the ring-valued sheaf condition follows from the type-valued one.  The
imported proof takes the other road and does not use descent at all — global functions are
represented by the affine line, which is an object of every big fppf site, and a big fppf site
is subcanonical.

Cover preservation is proved in two stages because the localized topology is a localization
of a generated topology, and only the generated topology has generators to induct over:
`coverPreserving_of_generators` handles the inclusion of the chosen category of schemes into
all schemes, and `GrothendieckTopology.mem_over_iff` together with
`Sieve.functorPushforward_comp` transports the result along the slice projection.

The single-sieve form `DCAG.Sites.isSheafFor_op_comp` is used rather than
`Functor.isContinuous_of_coverPreserving`, so no sheafification instance on the big fppf site
is needed and the sheaf condition is established directly from the definition.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The canonical functor from the big fppf category over `S` to all schemes preserves fibre
products: the slice projection does, and the inclusion of the chosen category of schemes
creates them. -/
public instance preservesPullbacks_toScheme :
    PreservesLimitsOfShape WalkingCospan (toScheme B S hS) :=
  comp_preservesLimitsOfShape _ _

end AlgebraicGeometry.BigFppfOver

end
