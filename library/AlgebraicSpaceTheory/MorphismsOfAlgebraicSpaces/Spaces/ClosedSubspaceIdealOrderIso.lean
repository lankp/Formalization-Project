/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedSubspaceIdealOrderIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealBijection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom

/-!
# Stacks 03MB as an order isomorphism, and the two inputs it still lacks

Stacks 03MB asserts that `Z ↦ 𝓘_Z` is an inclusion-reversing *bijection* between the closed
subspaces of an algebraic space `X` and the **quasi-coherent** sheaves of ideals
`𝓘 ⊆ 𝒪_X` on the small étale site of `X`.  The injective, inclusion-reversing half of that
correspondence is `AlgebraicGeometry.Space.definingIdealOrderEmbedding` of
`library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/Spaces/ClosedSubspaceIdealBijection.lean`.

**This file does not prove Stacks 03MB, and carries no `@[stacks]` attribute.**  What it does is
assemble the proved half into the shape the tag asks for — an
`AlgebraicGeometry.Space.QuasicoherentIdeals`-valued `OrderIso`, pinned down by the kernel
formula — *from two explicit hypotheses*, and those two hypotheses are exactly the whole of the
mathematics that is still missing:

* `hq`, that the defining ideal sheaf of a closed subspace is quasi-coherent on the site, which
  is what makes the forward map land in the quasi-coherent ideals at all;
* `hr`, that every quasi-coherent sheaf of ideals is the defining ideal sheaf of some closed
  subspace, which is the surjectivity half.

Nothing else is needed: injectivity and both directions of monotonicity come from
`AlgebraicGeometry.Space.definingIdealSheaf_injective`,
`AlgebraicGeometry.Space.definingIdealSheaf_antitone` and
`AlgebraicGeometry.Space.le_of_definingIdealSheaf_le`.  So this file is a *reduction*: it is
machine-checked that `hq` and `hr` suffice, and that there is no third gap.

Both `hq` and `hr` are out of reach of the present library, and for the same reason.  Each of
them needs quasi-coherence on the small étale site to be compared with quasi-coherence on an
étale scheme chart: `𝓘_Z` is a kernel, and quasi-coherence of a kernel of quasi-coherent
modules is Stacks 03M1, whose proof passes through the identification of quasi-coherent modules
on the small étale site of a scheme with quasi-coherent modules on that scheme, Stacks 03DX(2)
and 03LX.  That identification is absent from this library: it is carried as the hypothesis
`AlgebraicGeometry.Space.IsCartesianOnAffineCharts` of
`library/AlgebraicSpaceTheory/DivisorsOnAlgebraicSpaces/Spaces/ChartSections.lean`.  Going the other
way, `hr` has to cut
out a closed subscheme inside each étale scheme chart from the chart sections of `𝓘`, which
needs the same comparison to know that those sections base-change along étale restriction.

## Main definitions

* `AlgebraicGeometry.Space.QuasicoherentIdeals` is the ordered type of quasi-coherent sheaves of
  ideals of `𝒪_X` on the small étale site of an algebraic space `X`: the sheaf submodules of
  `𝒪_X` whose associated module is quasi-coherent in the sense of Stacks 03DL(6).

## Implementation notes

The statement of `AlgebraicGeometry.Space.closedSubspaceIdealOrderIso` writes the subspace
`⟨Z.1.toFunctor, Z.2.1⟩` and its inclusion `ObjectProperty.homMk Z.1.ι` out where they are used
instead of binding them with `let`; the two readings are the same up to zeta reduction.

The kernel in that statement is taken of the structure map of
`AlgebraicGeometry.Space.smallEtaleRingedToposHom`, a homomorphism of sheaves of *commutative*
rings, whereas `AlgebraicGeometry.Space.definingIdealAt` is defined from
`AlgebraicGeometry.Space.structureSharp`, the same map read in sheaves of rings.  The two have
the same kernel because `AlgebraicGeometry.Space.forgetCommRingSheaf_map_fSharp` identifies the
maps, and forgetting commutativity changes neither the sections nor the ring homomorphism
between them; `AlgebraicGeometry.Space.ker_fSharp_app` records this.

## References

* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
-/

@[expose] public section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Quasi-coherent sheaves of ideals -/

/-- **The quasi-coherent sheaves of ideals of `𝒪_X`**, ordered by inclusion: the sheaf
submodules of the structure sheaf of an algebraic space on its small étale site whose
associated sheaf of modules is quasi-coherent in the sense of Stacks 03DL(6).  This is the
right-hand side of the correspondence of Stacks 03MB. -/
abbrev QuasicoherentIdeals (X : AlgebraicSpaces B S hS) :=
  {I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule //
    I.toSheafOfModules.IsQuasicoherentOnSite}

end AlgebraicGeometry.Space

end
