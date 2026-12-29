/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Size/BlowupContains.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.Size.Blowup
public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Blowups belong to a big fppf site whose base does

`AlgebraicGeometry.BigFppfSite.Contains X` is `X.size < B.cutoff`, so the size bounds of
`library/SchemeTheory/Divisors/Size/Blowup.lean` say at once that a blowup of a scheme
belonging to a big fppf site again belongs to it, in any centre whatsoever: the blowup is no
larger than the scheme it is a blowup of.

This is the form the size side conditions of Stacks 085Q ask for.  Those conditions name the
relative `Proj`s of `DCAG.Blowup.reesSituation` of three sheaves of ideals — on an étale
chart of an algebraic space, on the relation of the chart, and on the scheme of composable
pairs — and each of those three schemes is an object of the site, so
`AlgebraicGeometry.BigFppfSite.contains_relativeProj_reesSituation` applies to each with no
further hypothesis.

## Main results

* `AlgebraicGeometry.BigFppfSite.contains_relativeProj_reesSituation`: the same for the
  relative `Proj` of `DCAG.Blowup.reesSituation`.

## Implementation notes

`library/SchemeTheory/TopologiesOnSchemes/Fppf.lean` imports the cardinality layer, so this
file — which goes the other way, from the layer to the site — is a leaf of it rather than part
of it.  It is kept in the same directory as the bound it applies because it says nothing beyond
unfolding `AlgebraicGeometry.BigFppfSite.Contains`.

## References

* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
* [Stacks Project, Tag 021R](https://stacks.math.columbia.edu/tag/021R)
* [Stacks Project, Tag 085Q](https://stacks.math.columbia.edu/tag/085Q)
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.BigFppfSite

/-- **The relative `Proj` of the Rees algebra of a quasi-coherent sheaf of ideals on a scheme
contained in a big fppf site is contained in it.**  This is
`AlgebraicGeometry.BigFppfSite.contains_blowUp` for the explicitly built Rees algebra
`DCAG.Blowup.reesSituation`, which the blowup of an algebraic space is constructed from. -/
theorem contains_relativeProj_reesSituation (B : BigFppfSite.{u}) {X : Scheme.{u}}
    (hX : B.Contains X) (ℐ : X.IdealSheafData) :
    B.Contains (DCAG.Blowup.reesSituation ℐ).relativeProj :=
  lt_of_le_of_lt (DCAG.Blowup.size_relativeProj_reesSituation_le ℐ) hX

end AlgebraicGeometry.BigFppfSite

end
