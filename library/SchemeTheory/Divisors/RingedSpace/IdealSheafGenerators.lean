/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RingedSpace/IdealSheafGenerators.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.DegreeOne
public import Preliminaries.Tags.StacksAttribute

/-!
# Local generators of an ideal sheaf on a locally ringed space

Let `X` be a locally ringed space and let `J ⊆ O_X` be an ideal subsheaf of its structure
sheaf. This file compares two descriptions of `J` near a point `x` of the support of `O_X / J`:
a lift `f_1, …, f_r ∈ J_x` of a basis of the cotangent fibre `J_x / 𝔪_x J_x`, and a sequence
`g_1, …, g_s` of sections of `O_X` on a neighbourhood of `x` which generates `J` stalkwise and
is quasi-regular at every point. The two have the same length, and after shrinking the
neighbourhood the `f_i` are sections of `J` obtained from the `g_j` by an invertible matrix of
sections of `O_X`. This is the content of the first part of Stacks 067N.

## Main definitions

* `DCAG.RingedSpace.structureSheafModule`: the structure sheaf of a ringed space as a
  rank-one sheaf of modules over itself, so that ideal sheaves are its submodules.

## Implementation notes

Generation and quasi-regularity on an open set are expressed stalkwise, which avoids choosing a
restricted locally ringed space while keeping exactly the local meaning of both conditions. An
invertible matrix is expressed by `IsUnit` in the square matrix ring.

`stalkIdeal` is the ideal *generated* by the germs of sections of `J`; because `J` is a
submodule subsheaf those germs are already closed under addition and under multiplication by
germs of `O_X`, which is `stalkIdeal_eq_germIdeal`. That identity is what lets a germ lying in
`J_x` be realised by an honest section of `J` after shrinking.

The length comparison `r = s` rests on the degree-one part of quasi-regularity
(`RingTheory.Sequence.IsQuasiRegular.coeff_mem_Jid`): it gives linear independence of the
classes of the `g_j` in `J_x / 𝔪_x J_x`, while generation gives that they span, so they form a
second basis and the two index sets have the same cardinality. Invertibility of the comparison
matrix is then invertibility of a change-of-basis matrix over the residue field, which is
lifted to the stalk because a local ring detects units modulo its maximal ideal, and from the
stalk to a neighbourhood by `AlgebraicGeometry.RingedSpace.basicOpen` of the determinant. The
residue field is `X.presheaf.stalk x ⧸ IsLocalRing.maximalIdeal _`, whose `Field` instance is
supplied explicitly since it is found through `Ideal.Quotient.field` rather than through
`IsLocalRing.ResidueField`.

The universe is the one forced by `LocallyRingedSpace.{u}`: sections, stalks and the index sets
of the two generating sequences all live in it, and nothing here is universe-polymorphic beyond
that.

## References

* [Stacks Project, Tag 067N](https://stacks.math.columbia.edu/tag/067N), part (1).
* [Stacks Project, Tag 063H](https://stacks.math.columbia.edu/tag/063H), the characterisation of
  quasi-regular ideal sheaves whose proof this comparison feeds.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry RingTheory.Sequence

universe u

namespace DCAG.RingedSpace

/-- The structure sheaf as a rank-one sheaf of modules over itself. -/
noncomputable abbrev structureSheafModule (X : RingedSpace.{u}) : SheafOfModules.{u}
    ((sheafCompose (Opens.grothendieckTopology X)
      (forget₂ CommRingCat.{u} RingCat.{u})).obj X.sheaf) :=
  SheafOfModules.unit _

end DCAG.RingedSpace
