/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/Bridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.Algebra

/-!
# Commutative sheaves of graded algebras on a scheme

A sheaf of `ℤ`-graded algebras on a scheme `S` which is commutative, vanishes in negative degrees
and has quasi-coherent homogeneous parts is a quasi-coherent graded `𝒪_S`-algebra,
`DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra`, from which the relative `Proj` is
constructed ([Stacks, Tag 01NN]).

## Main definitions

* `IsCommutative`: the products `a * b` and `b * a` of homogeneous local sections are equal; the
  equality is heterogeneous since their degrees are `i + j` and `j + i`.
* `VanishesInNegativeDegrees`: every local section of negative degree is zero.
* `toSheafGradedAlgebra`: the quasi-coherent graded `𝒪_S`-algebra of a commutative sheaf of graded
  algebras which vanishes in negative degrees and has quasi-coherent homogeneous parts.

## Main results

* `isZero_piece_of_neg`: if the algebra vanishes in negative degrees, its homogeneous parts of
  negative degree are zero objects.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge

namespace DCAG.AlgebraicGeometry.SheafSymmetricAlgebra

universe u

variable {S : Scheme.{u}} (A : SheafOfModules.GradedAlgebra.{u, u} S.ringCatSheaf)

/-- The products `a * b` and `b * a` of homogeneous local sections are equal; the equality is
heterogeneous since their degrees are `i + j` and `j + i`. -/
def IsCommutative : Prop :=
  ∀ (i j : ℤ) (U : (S.Opens)ᵒᵖ) (a : (A.piece i).val.obj U) (b : (A.piece j).val.obj U),
    HEq ((A.mul i j).app U a b) ((A.mul j i).app U b a)

/-- Every local section of negative degree is zero. -/
def VanishesInNegativeDegrees : Prop :=
  ∀ (n : ℤ), n < 0 → ∀ (U : (S.Opens)ᵒᵖ) (x : (A.piece n).val.obj U), x = 0

/-- A sheaf of modules whose local sections all vanish is a zero object. -/
theorem isZero_of_forall_eq_zero (M : S.Modules)
    (h : ∀ (U : S.Opens) (x : Γ(M, U)), x = 0) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  ext U x
  exact (h U x).trans (by rfl)

/-- If the algebra vanishes in negative degrees, its homogeneous parts of negative degree are zero
objects. -/
theorem isZero_piece_of_neg (hneg : VanishesInNegativeDegrees A) (n : ℤ) (hn : n < 0) :
    IsZero (A.piece n : S.Modules) :=
  isZero_of_forall_eq_zero _ fun U x ↦ hneg n hn (op U) x

/-- The quasi-coherent graded `𝒪_S`-algebra of a commutative sheaf of graded algebras which vanishes
in negative degrees and has quasi-coherent homogeneous parts. -/
def toSheafGradedAlgebra (hcomm : IsCommutative A)
    (hneg : VanishesInNegativeDegrees A)
    (hqc : ∀ n : ℤ, ((A.piece n : S.Modules)).IsQuasicoherent) :
    SheafGradedAlgebra S where
  piece n := A.piece n
  mul i j :=
    { app U := (A.mul i j).app (op U)
      map_smul_left U r x y := (A.mul i j).map_smul_left (op U) r x y
      map_smul_right U r x y := (A.mul i j).map_smul_right (op U) r x y
      naturality h x y := (A.mul i j).naturality (homOfLE h).op x y }
  one U := A.one.eval (op U)
  one_res h := PresheafOfModules.sections_property A.one (homOfLE h).op
  mul_assoc i j k U a b c := A.mul_assoc i j k (op U) a b c
  one_mul i U a := A.one_mul i (op U) a
  mul_one i U a := A.mul_one i (op U) a
  mul_comm i j U a b := hcomm i j (op U) a b
  negative_isZero n hn := isZero_piece_of_neg A hneg n hn
  isQuasicoherent n := hqc n

end DCAG.AlgebraicGeometry.SheafSymmetricAlgebra

end
