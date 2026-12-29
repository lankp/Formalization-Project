/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjSituation/SituationBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.ChartsCartesian
public import SchemeTheory.Schemes.AffineOpenSectionsBaseChange.Basic

/-!
# The irrelevant ideal and the degree-zero square of a relative `Proj` situation

Let `s` be a relative `Proj` situation with graded algebra `𝒜` on the base `S`, and let `U ≤ V`
be affine opens of `S`. Quasi-coherence of the homogeneous pieces `𝒜ₙ` gives
`𝒜ₙ(U) = Γ(S, U) ⊗_{Γ(S, V)} 𝒜ₙ(V)`. From it, the irrelevant ideal of `𝒜(U)` is covered by that
of `𝒜(V)`, and `Spec (𝒜(U)₀)` is the base change of `Spec (𝒜(V)₀)` along `U ⟶ V`. Consequently
Tag 01NO for `s` follows from the chart condition `DCAG.Proj.IsBaseChangeOnCharts` alone.

## Main definitions

* `DCAG.RelativeProj.Situation.pieceNat` is the homogeneous piece of nonnegative degree `n` as a
  module over the structure sheaf, so that `Γ(s.pieceNat n, U)` is
  `DCAG.RelativeProj.Situation.sectionPieces`.
* `DCAG.RelativeProj.Situation.onePiece` is the unit of the graded algebra over an open.
* `DCAG.RelativeProj.Situation.gradeZeroAlgebra` is the `Γ(S, U)`-algebra structure on `𝒜(U)₀`
  given by the degree-zero identification `DCAG.RelativeProj.Situation.baseHom`.
* `DCAG.RelativeProj.Situation.gradeZeroLinearEquiv`: **the degree-zero summand of the graded
  ring of sections is the sections of `𝒜₀`,** `Γ(S, U)`-linearly.

## Main results

* `DCAG.RelativeProj.Situation.of_smul`: the inclusion of a homogeneous summand turns the action
  of `Γ(S, U)` into multiplication by its image under the degree-zero identification.

## Implementation notes

`DCAG.RelativeProj.Situation.of_smul` is stated with the scalar multiplied on the right.
`DirectSum.of_mul_of` in degrees `(n, 0)` produces a summand in degree `n + 0`, which is
definitionally `n`; in degrees `(0, n)` it produces one in degree `0 + n`, which is not
definitionally `n` for a variable `n`.

The `Γ(S, U)`-algebra structure on `𝒜(U)₀` is an instance here, unlike the restriction-of-scalars
structures used inside the proofs: it depends only on `s` and `U`, both of which appear in its
type, and it is the only such structure on that carrier. The structures that compare two different
opens depend on the inclusion `U ≤ V`, which does not appear in the type of an `Algebra` or
`Module`, so they are local to the proofs that build them.

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite DirectSum
open HomogeneousIdeal

universe u

namespace DCAG.RelativeProj.Situation

variable (s : Situation.{u})

/-! ### The homogeneous pieces in nonnegative degrees -/

/-- The homogeneous piece of degree `n ≥ 0` of the graded algebra, as a module over the structure
sheaf of the base. Its sections `Γ(s.pieceNat n, U)` are
`DCAG.RelativeProj.Situation.sectionPieces`. -/
public def pieceNat (n : ℕ) : s.base.Modules := s.algebra.piece (n : ℤ)

/-- The homogeneous pieces of nonnegative degree are quasi-coherent. -/
public instance isQuasicoherent_pieceNat (n : ℕ) : (s.pieceNat n).IsQuasicoherent :=
  s.isQuasicoherent n

/-- The unit of the graded algebra, as a degree-zero section over an open. -/
public def onePiece (U : s.base.Opens) : ↥Γ(s.pieceNat 0, U) := s.algebra.one.eval (op U)

/-- The unit is a right identity for the homogeneous multiplication. -/
public theorem mul_onePiece (U : s.base.Opens) (n : ℕ) (a : ↥Γ(s.pieceNat n, U)) :
    (s.algebra.mul (n : ℤ) 0).app (op U) a (s.onePiece U) = a :=
  eq_of_heq (s.algebra.mul_one (n : ℤ) (op U) a)

/-- Multiplying a homogeneous section by a multiple of the unit is the action of the scalar. -/
public theorem gmul_onePiece_smul (U : s.base.Opens) (n : ℕ) (r : ↥Γ(s.base, U))
    (a : ↥Γ(s.pieceNat n, U)) :
    (GradedMonoid.GMul.mul (A := s.sectionPieces U) (i := n) (j := 0) a (r • s.onePiece U)
      : s.sectionPieces U (n + 0)) = r • a := by
  rw [eq_of_heq ((sectionRingStructure s).mul_homogeneous U n 0 a (r • s.onePiece U))]
  rw (transparency := .default) [(s.algebra.mul (n : ℤ) 0).map_smul_right]
  rw [s.mul_onePiece U n a]
  rfl

/-- The degree-zero identification, read inside the section ring: `Γ(S, U) ⟶ 𝒜(U)₀` sends `r` to
the degree-zero summand of `r` times the unit. -/
public theorem coe_baseHom (U : s.base.Opens) (r : ↥Γ(s.base, U)) :
    ((s.baseHom U) r : s.sectionRing U)
      = DirectSum.of (s.sectionPieces U) 0 (r • s.onePiece U) := by
  rw [baseHom_apply_coe]
  exact (sectionRingStructure s).baseMap_apply U r

/-- **The inclusion of a homogeneous summand carries the action of `Γ(S, U)` to multiplication by
its degree-zero image.** -/
public theorem of_smul (U : s.base.Opens) (n : ℕ) (r : ↥Γ(s.base, U))
    (a : ↥Γ(s.pieceNat n, U)) :
    DirectSum.of (s.sectionPieces U) n (r • a)
      = DirectSum.of (s.sectionPieces U) n a * ((s.baseHom U) r : s.sectionRing U) := by
  rw [coe_baseHom]
  rw (transparency := .default) [DirectSum.of_mul_of]
  exact (congrArg (DirectSum.of (s.sectionPieces U) (n + 0)) (s.gmul_onePiece_smul U n r a)).symm

/-! ### The degree-zero part as an algebra over the base -/

/-- The `Γ(S, U)`-algebra structure on the degree-zero part of the graded ring of sections, given
by the degree-zero identification `DCAG.RelativeProj.Situation.baseHom`. -/
public instance gradeZeroAlgebra (U : s.base.Opens) :
    Algebra ↥Γ(s.base, U) ↥(s.sectionRingGrading U 0) := (s.baseHom U).hom.toAlgebra

/-- **The degree-zero summand of the graded ring of sections is the sections of `𝒜₀`,** and
`Γ(S, U)`-linearly so. -/
public def gradeZeroLinearEquiv (U : s.base.Opens) :
    ↥Γ(s.pieceNat 0, U) ≃ₗ[↥Γ(s.base, U)] ↥(s.sectionRingGrading U 0) where
  __ := AddMonoidHom.ofInjective (DirectSum.of_injective (β := s.sectionPieces U) 0)
  map_smul' r a := Subtype.ext ((s.of_smul U 0 r a).trans (_root_.mul_comm _ _))

/-- `DCAG.RelativeProj.Situation.gradeZeroLinearEquiv` sends a section of `𝒜₀` to its
degree-zero summand in the section ring. -/
@[simp] public theorem coe_gradeZeroLinearEquiv (U : s.base.Opens) (a : ↥Γ(s.pieceNat 0, U)) :
    ((s.gradeZeroLinearEquiv U a : ↥(s.sectionRingGrading U 0)) : s.sectionRing U)
      = DirectSum.of (s.sectionPieces U) 0 a :=
  AddMonoidHom.ofInjective_apply (DirectSum.of_injective (β := s.sectionPieces U) 0)

end DCAG.RelativeProj.Situation

end
