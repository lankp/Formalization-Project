/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/AffineDiagonal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# Schemes with affine diagonal

A scheme with affine diagonal is quasi-separated.  The diagonal of a separated scheme is a closed
immersion, hence affine.

## Main results

* `AlgebraicGeometry.quasiSeparatedSpace_of_isAffineHom_diagonal`: a scheme with affine diagonal is
  quasi-separated.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0BDX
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
add_to_ega "II 1.2.2" AlgebraicGeometry.IsClosedImmersion.instIsAffineHom
add_to_ega "II 1.6.2" AlgebraicGeometry.IsClosedImmersion.instIsAffineHom

/-- A scheme with affine diagonal is quasi-separated. -/
instance quasiSeparatedSpace_of_isAffineHom_diagonal (Z : Scheme.{u})
    [IsAffineHom (pullback.diagonal (terminal.from Z))] : QuasiSeparatedSpace Z :=
  have : QuasiSeparated (terminal.from Z) := ⟨inferInstance⟩
  quasiSeparatedSpace_of_quasiSeparated (terminal.from Z)

end AlgebraicGeometry
