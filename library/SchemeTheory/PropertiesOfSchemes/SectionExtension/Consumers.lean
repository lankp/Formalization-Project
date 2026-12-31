/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionExtension/Consumers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleQuasiAffinePullback.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Basic

/-!
# Pullback of ample modules and ratios of sections

Suppose that every function on a nonvanishing locus of a power of an invertible module `L` is a
ratio of global sections of a power of `L` ([Stacks, Tag 01PW]).

## Main results

* `DCAG.SectionExtension.basicOpenIsPow_of_isSectionRatio`: the basic open of a function on a
  nonvanishing locus is a nonvanishing locus.
* `DCAG.SectionExtension.isAmple_modulePullback_of_isSectionRatio`: the pullback of an ample `L`
  along a quasi-compact immersion is ample ([Stacks, Tag 0B3E]).

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 0B3E](https://stacks.math.columbia.edu/tag/0B3E)
* [Stacks Project, Tag 01VN](https://stacks.math.columbia.edu/tag/01VN)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.Ample

universe u

namespace DCAG.SectionExtension

/-! ### Basic opens -/

section Premise

variable (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L]

/-- If functions on nonvanishing loci of `L` are ratios of sections, then the basic open of a
function on such a locus is the nonvanishing locus of a section of a positive power of `L`. -/
theorem basicOpenIsPow_of_isSectionRatio (h : IsSectionRatio X L) :
    DCAG.AmpleQuasiAffinePullback.BasicOpenIsPow X L :=
  fun n hn s g ↦ exists_powNonvanishingOpen_eq_basicOpen X L h n hn s g

/-- If functions on nonvanishing loci of `L` are ratios of sections, then the basic open of a
function on an affine such locus is the nonvanishing locus of a section of a positive power of `L`.
-/
theorem basicOpenIsPowNonvanishing_of_isSectionRatio (h : IsSectionRatio X L) :
    DCAG.AmplePullback.BasicOpenIsPowNonvanishing X L :=
  DCAG.AmpleQuasiAffinePullback.basicOpenIsPowNonvanishing X L
    (basicOpenIsPow_of_isSectionRatio X L h)

end Premise

/-! ### Pullback -/

section Pullback

variable {X' X : Scheme.{u}} (i : X' ⟶ X) (L : X.Modules) [IsInvertibleModule X L]

/-- Let `L` be ample on `X`, with functions on nonvanishing loci ratios of sections. Then the
pullback of `L` along `i : X' ⟶ X` is ample if `i` satisfies one of the four conditions of [Stacks,
Tag 0B3E]. -/
theorem isAmple_modulePullback_of_isSectionRatio (hL : IsAmple X L)
    (hi : (QuasiCompact i ∧ IsImmersion i) ∨ (CompactSpace X' ∧ IsImmersion i) ∨
      (QuasiCompact i ∧ Topology.IsEmbedding i) ∨
      (CompactSpace X' ∧ Topology.IsEmbedding i))
    (h : IsSectionRatio X L) :
    IsAmple X' (DCAG.AmpleLocallyClosed.pullbackModule i L) :=
  DCAG.AmplePullback.isAmple_modulePullback i L hL hi
    (basicOpenIsPowNonvanishing_of_isSectionRatio X L h)

end Pullback

end DCAG.SectionExtension
