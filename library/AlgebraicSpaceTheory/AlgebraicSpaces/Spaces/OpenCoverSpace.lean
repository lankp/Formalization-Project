/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenCoverSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductInclusion
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SiteGluing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiGluingInSite
public import Preliminaries.Categories.Pullback
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# Glueing algebraic spaces along an open covering

An fppf sheaf on the big fppf site of `S` which is covered, locally for the fppf topology, by a
coproduct of algebraic-space subfunctors attached through representable open immersions has a
representable diagonal, and the covering map itself is representable.

## Main results

* `AlgebraicGeometry.Space.sieveOfSection_iSup_range_mem`: every section of a presheaf lies, on a
  covering sieve, in the range of one of a family of morphisms whose ranges have sheafified
  supremum the whole presheaf.

## Implementation notes

The covering condition is carried as the single equation
`(⨆ i, Subfunctor.range (c i)).sheafify J = ⊤` on a family of morphisms `c i : Ci i ⟶ K` of
presheaves, rather than as local surjectivity of a map out of a coproduct, so that it applies
both to the legs of a coproduct cofan and to their composites with the covering map.

## References

* [Stacks Project, Tag 02WR](https://stacks.math.columbia.edu/tag/02WR)
* [Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
* [Stacks Project, Tag 0024](https://stacks.math.columbia.edu/tag/0024)
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Every section of a presheaf lies, on a covering sieve, in the range of one of a family of
morphisms whose ranges have sheafified supremum the whole presheaf. -/
theorem sieveOfSection_iSup_range_mem
    {K : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {I : Type*}
    {Ci : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (c : ∀ i, Ci i ⟶ K)
    (hcov : (⨆ i, Subfunctor.range (c i)).sheafify (BigFppfOver.topology B S hS) = ⊤)
    {U : (BigFppfOver B S hS)ᵒᵖ} (t : K.obj U) :
    (⨆ i, Subfunctor.range (c i)).sieveOfSection t ∈
      BigFppfOver.topology B S hS (unop U) := by
  have ht : t ∈ ((⨆ i, Subfunctor.range (c i)).sheafify
      (BigFppfOver.topology B S hS)).obj U := by
    rw [hcov]; trivial
  exact ht

end AlgebraicGeometry.Space

end
