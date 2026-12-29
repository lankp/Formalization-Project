/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/AffineDiagonal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Preliminaries.Tags.StacksAttribute

/-!
# Schemes with affine diagonal

For a scheme `X`, affineness of its diagonal is equivalent to affineness of the intersection of
any two affine open subschemes. It is also enough that one affine open cover have affine
nonempty finite intersections. In particular every separated scheme has affine diagonal.

## Main results

* `AlgebraicGeometry.Scheme.IsSeparated.isSeparated_terminal_from`,
  `AlgebraicGeometry.IsSeparated.isClosedImmersion_diagonal` and
  `AlgebraicGeometry.IsClosedImmersion.instIsAffineHom` together say that the diagonal of a
  separated scheme is affine.
* `AlgebraicGeometry.quasiSeparatedSpace_of_isAffineHom_diagonal`: a scheme with affine diagonal
  is quasi-separated.

## Implementation notes

The diagonal is represented by the pullback diagonal of the structure morphism to the terminal
scheme. In the covering condition the case `p = 0` already requires every member of the cover to
be affine, so the cover is packaged as a `Scheme.AffineOpenCover` and its `(p + 1)`-fold
intersections are indexed by `Fin (p + 1)`.

For the final assertion the three cited results state respectively that the structure morphism
of a separated scheme is separated, that the diagonal of a separated morphism is a closed
immersion, and that every closed immersion is affine.

## References

* [Stacks Project, Tag 0BDX](https://stacks.math.columbia.edu/tag/0BDX)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

add_to_stacks 0BDX "separated case: the structure morphism is separated"
  AlgebraicGeometry.Scheme.IsSeparated.isSeparated_terminal_from
add_to_stacks 0BDX "separated case: the diagonal is a closed immersion"
  AlgebraicGeometry.IsSeparated.isClosedImmersion_diagonal
add_to_stacks 0BDX "separated case: closed immersions are affine"
  AlgebraicGeometry.IsClosedImmersion.instIsAffineHom
add_to_sga "3 VIB 2.9.1" "special case" AlgebraicGeometry.IsClosedImmersion.instIsAffineHom
add_to_sga "3 XXV 4.3" "partial" AlgebraicGeometry.IsClosedImmersion.instIsAffineHom
add_to_ega "I 4.2.3" "more general" AlgebraicGeometry.IsClosedImmersion.instIsAffineHom
add_to_ega "II 1.2.2" AlgebraicGeometry.IsClosedImmersion.instIsAffineHom
add_to_ega "II 1.6.2" AlgebraicGeometry.IsClosedImmersion.instIsAffineHom

/-- **A scheme with affine diagonal is quasi-separated.**  An affine morphism is quasi-compact,
and quasi-separatedness of a scheme is quasi-compactness of its diagonal. -/
instance quasiSeparatedSpace_of_isAffineHom_diagonal (Z : Scheme.{u})
    [IsAffineHom (pullback.diagonal (terminal.from Z))] : QuasiSeparatedSpace Z :=
  have : QuasiSeparated (terminal.from Z) := ⟨inferInstance⟩
  quasiSeparatedSpace_of_quasiSeparated (terminal.from Z)

end AlgebraicGeometry
