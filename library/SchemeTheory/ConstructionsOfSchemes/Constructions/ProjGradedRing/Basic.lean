/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjGradedRing/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# The projective spectrum is a scheme

The projective spectrum of a graded ring is a scheme and its positive-degree homogeneous standard
opens are affine. Both are theorems of Mathlib.

## Main results

* `AlgebraicGeometry.Proj`: the scheme structure on the projective spectrum.
* `AlgebraicGeometry.Proj.basicOpenIsoSpec`: a homogeneous standard open is the spectrum of the
  degree-zero homogeneous localization.
* `AlgebraicGeometry.Proj.isAffineOpen_basicOpen`: these standard opens are affine.

## References

* [Stacks Project, Tag 01MB](https://stacks.math.columbia.edu/tag/01MB)
* For `AlgebraicGeometry.Proj`: [EGA, II 3.1.3], [EGA, II 7.4.14], [EGA, II 8.3.1],
  [EGA, III 3.3.1]
* For `AlgebraicGeometry.Proj.basicOpenIsoSpec`: [SGA, 6 VI 2.3.2], [EGA, II 2.3.6],
  [EGA, II 3.1.4], [EGA, II 7.4.14]
* For `AlgebraicGeometry.Proj.isAffineOpen_basicOpen`: [EGA, II 5.5.7]
-/

@[expose] public section

add_to_stacks 01MB "the projective spectrum is a scheme" AlgebraicGeometry.Proj
add_to_ega "II 2.4.1" "(f)" AlgebraicGeometry.Proj
add_to_ega "II 3.1.1" AlgebraicGeometry.Proj
add_to_ega "III 4.3.13" AlgebraicGeometry.Proj
add_to_ega "IV 18.12.17" AlgebraicGeometry.Proj
add_to_stacks 01MB "canonical standard-open identification" AlgebraicGeometry.Proj.basicOpenIsoSpec
add_to_ega "II 2.3.5" AlgebraicGeometry.Proj.basicOpenIsoSpec
add_to_ega "II 2.4.1" AlgebraicGeometry.Proj.basicOpenIsoSpec
add_to_stacks 01MB "standard opens are affine" AlgebraicGeometry.Proj.isAffineOpen_basicOpen
add_to_sga "6 VI 2.3.2" "affineness of D₊(f)" AlgebraicGeometry.Proj.isAffineOpen_basicOpen
add_to_ega "II 2.4.1" "(f)" AlgebraicGeometry.Proj.isAffineOpen_basicOpen
add_to_ega "II 3.1.4" "affineness of X_f over Y" AlgebraicGeometry.Proj.isAffineOpen_basicOpen
