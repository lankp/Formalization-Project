/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjSituation/SituationBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.SituationData

/-!
# The degree-zero part of the ring of sections as an algebra over the base

Let `𝒜` be a quasi-coherent graded algebra over a scheme `S` and `U` an open of `S`. The part of
degree zero of the ring of sections `𝒜(U)` is an algebra over `Γ(S, U)`, isomorphic to `Γ(𝒜₀, U)` as
a module, and the inclusion of each homogeneous part is linear over it.

## Main definitions

* `pieceNat`: the homogeneous part of degree `n ≥ 0` of the graded algebra, as an `𝒪_S`-module.
* `onePiece`: the unit of the graded algebra, as a section of degree zero over an open.
* `gradeZeroLinearEquiv`: the degree-zero part of the ring of sections is `Γ(𝒜₀, U)`, linearly over
  `Γ(S, U)`.

## Main results

* `gradeZeroAlgebra`: the `Γ(S, U)`-algebra structure on the degree-zero part of the ring of
  sections.
* `of_smul`: the inclusion of a homogeneous part into the ring of sections carries the action of `r
  : Γ(S, U)` to multiplication by its image.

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

/-- The homogeneous part of degree `n ≥ 0` of the graded algebra, as an `𝒪_S`-module. -/
def pieceNat (n : ℕ) : s.base.Modules := s.algebra.piece (n : ℤ)

/-- The homogeneous parts of nonnegative degree are quasi-coherent. -/
instance isQuasicoherent_pieceNat (n : ℕ) : (s.pieceNat n).IsQuasicoherent :=
  s.isQuasicoherent n

/-- The unit of the graded algebra, as a section of degree zero over an open. -/
def onePiece (U : s.base.Opens) : ↥Γ(s.pieceNat 0, U) := s.algebra.one.eval (op U)

/-- The unit is a right identity for the multiplication of homogeneous sections. -/
theorem mul_onePiece (U : s.base.Opens) (n : ℕ) (a : ↥Γ(s.pieceNat n, U)) :
    (s.algebra.mul (n : ℤ) 0).app (op U) a (s.onePiece U) = a :=
  eq_of_heq (s.algebra.mul_one (n : ℤ) (op U) a)

/-- Multiplying a homogeneous section by a multiple of the unit is the action of the scalar. -/
theorem gmul_onePiece_smul (U : s.base.Opens) (n : ℕ) (r : ↥Γ(s.base, U))
    (a : ↥Γ(s.pieceNat n, U)) :
    (GradedMonoid.GMul.mul (A := s.sectionPieces U) (i := n) (j := 0) a (r • s.onePiece U)
      : s.sectionPieces U (n + 0)) = r • a := by
  rw [eq_of_heq ((sectionRingStructure s).mul_homogeneous U n 0 a (r • s.onePiece U))]
  rw (transparency := .default) [(s.algebra.mul (n : ℤ) 0).map_smul_right]
  exact congrArg (fun x : ↥Γ(s.pieceNat n, U) ↦ r • x) (s.mul_onePiece U n a)

/-- The homomorphism `Γ(S, U) ⟶ 𝒜(U)₀` sends `r` to `r` times the unit. -/
theorem coe_baseHom (U : s.base.Opens) (r : ↥Γ(s.base, U)) :
    ((s.baseHom U) r : s.sectionRing U)
      = DirectSum.of (s.sectionPieces U) 0 (r • s.onePiece U) := by
  rw [baseHom_apply_coe]
  exact (sectionRingStructure s).baseMap_apply U r

/-- The inclusion of a homogeneous part into the ring of sections carries the action of `r : Γ(S,
U)` to multiplication by its image. -/
theorem of_smul (U : s.base.Opens) (n : ℕ) (r : ↥Γ(s.base, U))
    (a : ↥Γ(s.pieceNat n, U)) :
    DirectSum.of (s.sectionPieces U) n (r • a)
      = DirectSum.of (s.sectionPieces U) n a * ((s.baseHom U) r : s.sectionRing U) := by
  rw [coe_baseHom]
  rw (transparency := .default) [DirectSum.of_mul_of]
  exact (congrArg (DirectSum.of (s.sectionPieces U) (n + 0)) (s.gmul_onePiece_smul U n r a)).symm

/-! ### The degree-zero part as an algebra over the base -/

/-- The `Γ(S, U)`-algebra structure on the degree-zero part of the ring of sections. -/
instance gradeZeroAlgebra (U : s.base.Opens) :
    Algebra ↥Γ(s.base, U) ↥(s.sectionRingGrading U 0) := (s.baseHom U).hom.toAlgebra

/-- The degree-zero part of the ring of sections is `Γ(𝒜₀, U)`, linearly over `Γ(S, U)`. -/
def gradeZeroLinearEquiv (U : s.base.Opens) :
    ↥Γ(s.pieceNat 0, U) ≃ₗ[↥Γ(s.base, U)] ↥(s.sectionRingGrading U 0) where
  __ := AddMonoidHom.ofInjective (DirectSum.of_injective (β := s.sectionPieces U) 0)
  map_smul' r a := Subtype.ext ((s.of_smul U 0 r a).trans (_root_.mul_comm _ _))

/-- The isomorphism `gradeZeroLinearEquiv` is the inclusion of the summand of degree zero. -/
@[simp] theorem coe_gradeZeroLinearEquiv (U : s.base.Opens) (a : ↥Γ(s.pieceNat 0, U)) :
    ((s.gradeZeroLinearEquiv U a : ↥(s.sectionRingGrading U 0)) : s.sectionRing U)
      = DirectSum.of (s.sectionPieces U) 0 a :=
  AddMonoidHom.ofInjective_apply (DirectSum.of_injective (β := s.sectionPieces U) 0)

end DCAG.RelativeProj.Situation

end
