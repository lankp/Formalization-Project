/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Representable/Bootstrap/SheafFromSubsheaves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductInclusion
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Fppf.ChosenCoverings
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# Gluing a sheaf out of representable subsheaves

Let `F` be a presheaf of sets on the big fppf site over a scheme `S` which is a sheaf for the
*Zariski* topology, and let `(G i)` be a family of subfunctors of `F` which are fppf sheaves and
whose inclusions are representable by algebraic spaces. If the union of the `G i` is all of `F`
locally for the fppf topology, then `F` is itself an fppf sheaf.

## Implementation notes

The union of the subfunctors is their supremum in the lattice of subfunctors, and the covering
hypothesis is local surjectivity of its inclusion into `F`. Stated that way the index type may
live in any universe, and no coproduct universe has to be chosen.

Given a compatible family of sections over an fppf covering sieve of `U`, the covering is first
refined so that each member carries a section of one of the `G i`. The image of such a member is
an open subscheme of `U`, over which the section descends — the member covers its image by a
single flat, surjective morphism locally of finite presentation, hence by a one-element fppf
covering, and a representable subfunctor of `F` is separated enough for the descended section to
be unique. Those opens cover `U`, so the Zariski sheaf condition on `F` amalgamates the descended
sections, and the amalgamation restricts to the given family because two sections of `F` which
agree locally on a representable subfunctor agree.

Representability enters only through separatedness: for `s` a section of `F` over `U`, the fibre
product of `yoneda.obj U ⟶ F` with the inclusion of `G i` is an algebraic space, hence an fppf
sheaf, and `yoneda.obj U` is one because the topology of a big fppf site is subcanonical.

## References

* [Stacks Project, Tag 07WE](https://stacks.math.columbia.edu/tag/07WE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w x

namespace AlgebraicGeometry.Space

/-! ### Fppf coverings of the big site over a base -/

/-- Every covering sieve of the big fppf site over `S` is refined by the family of a covering. -/
theorem exists_overCovering_refining_sieve
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {U : BigFppfOver B S hS} {R : Sieve U} (hR : R ∈ BigFppfOver.topology B S hS U) :
    ∃ E : PreZeroHypercover.{u + 1} U,
      BigFppfOver.IsCovering B S hS ⟨U, E⟩ ∧ E.presieve₀ ≤ R := by
  rw [BigFppfOver.topology, GrothendieckTopology.mem_over_iff] at hR
  obtain ⟨E, hE, hle⟩ := exists_covering_refining_sieve B hR
  refine ⟨⟨E.I₀, fun i ↦ Over.mk (E.f i ≫ U.hom), fun i ↦ Over.homMk (E.f i) rfl⟩, ?_, ?_⟩
  · change B.IsCovering ⟨U.left, _⟩
    simpa [PreZeroHypercover.map] using hE
  · rw [Presieve.ofArrows_le_iff]
    intro i
    exact (Sieve.overEquiv_iff R (E.f i)).mp (hle _ _ ⟨i⟩)

end AlgebraicGeometry.Space

end
