/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjFlat/GradedPieces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.AwayFlatOverBase
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.Basic
public import SchemeTheory.MorphismsOfSchemes.Flat.QuasicoherentCriteria

/-!
# Flatness of the graded pieces of a quasi-coherent graded algebra over the base

Let `A` be a quasi-coherent graded `𝒪_S`-algebra, in the sheaf-level form of Situation 01NN. Its
homogeneous piece `A_n` is a quasi-coherent `𝒪_S`-module, and the assertion that it is a flat
`𝒪_S`-module is `AlgebraicGeometry.IsFlatOver` for the identity of the base. This file translates
that assertion into commutative algebra: over an affine open `U` of the base, the degree-`n`
summand of the graded ring of sections `A(U)` is a flat module over `Γ(S, U)`, and consequently
the degree-zero localization of `A(U)` at a homogeneous element of positive degree is a flat
`Γ(S, U)`-algebra as soon as the pieces of all large degrees are flat.

The second statement is the local form of Stacks tag 0D4C.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.toGradeZero_eq`: the two
  descriptions of the structure map into the degree-zero summand agree.

## Implementation notes

The `Γ(S, U)`-algebra structure on the graded ring of sections is the one its structure map
`DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.strHom` defines, and it is
introduced by `let` rather than globally: the ring of sections is a direct sum, so a global
instance keyed on it would apply to direct sums generally. Everything below that mentions it
carries the `let` in its statement for the same reason.

The degree-`n` summand of the ring of sections is an `AddSubgroup`, namely the range of the
inclusion of the summand, and `GradedRing.toSubmodules` is what makes it a `Γ(S, U)`-submodule;
the identification with `Γ(A_n, U)` is the range restriction of that inclusion.

## References

* [Stacks Project, Tag 0D4C](https://stacks.math.columbia.edu/tag/0D4C)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01U4](https://stacks.math.columbia.edu/tag/01U4)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra

open DCAG.AlgebraicGeometry.RelativeProjBridge

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (U : S.Opens)

/-- The `Γ(S, U)`-algebra structure on the graded ring of sections over an open, defined by the
structure map of the graded algebra. -/
@[instance_reducible]
public def sectionRingAlgebra : Algebra Γ(S, U) (A.sectionRing U) :=
  (A.strHom U).toAlgebra

include A in
/-- **The corestriction of the structure map to degree zero is the degree-zero projection of the
structure map.** -/
public theorem toGradeZero_eq :
    letI := A.sectionRingAlgebra U
    GradedRing.toGradeZero (A.grading U) (A.strHom_mem U) =
      (GradedRing.projZeroRingHom' (A.grading U)).comp (A.strHom U) :=
  let := A.sectionRingAlgebra U
  RingHom.ext fun r =>
    (GradedRing.projZeroRingHom'_apply_coe _ ⟨_, A.strHom_mem U r⟩).symm

end DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra

end
