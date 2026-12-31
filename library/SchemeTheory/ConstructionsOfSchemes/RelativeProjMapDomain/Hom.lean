/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjMapDomain/Hom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Homomorphisms of quasi-coherent graded algebras

A homomorphism `ψ : A ⟶ B` of quasi-coherent graded `𝒪_S`-algebras is a morphism of modules in each
degree, compatible with the products and the units. It induces homomorphisms of the graded rings of
sections, compatible with restriction. It is the datum from which the morphism of relative `Proj`s
is constructed ([Stacks, Tag 07ZG]).

## Main definitions

* `SheafGradedAlgebraHom`: a homomorphism of quasi-coherent graded `𝒪_S`-algebras: a morphism of
  modules in each degree, compatible with the products of local sections and with the units.
* `sectionHom`: the homomorphism of the graded rings of sections over an open.

## Main results

* `res_comp_sectionHom`: the homomorphisms of the graded rings of sections commute with restriction.

## References

* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge

namespace DCAG.AlgebraicGeometry.RelativeProjMapDomain

universe u

variable {S : Scheme.{u}}

/-- A homomorphism of quasi-coherent graded `𝒪_S`-algebras: a morphism of modules in each degree,
compatible with the products of local sections and with the units. -/
@[ega "II 3.5.6" "special case"]
structure SheafGradedAlgebraHom (A B : SheafGradedAlgebra S) where
  /-- The morphism of homogeneous pieces in each degree. -/
  app (n : ℤ) : A.piece n ⟶ B.piece n
  /-- The morphisms preserve products of local sections. -/
  app_mul (i j : ℤ) (U : S.Opens) (a : Γ(A.piece i, U)) (b : Γ(A.piece j, U)) :
    (app (i + j)).app U ((A.mul i j).app U a b) =
      (B.mul i j).app U ((app i).app U a) ((app j).app U b)
  /-- The morphisms preserve the unit. -/
  app_one (U : S.Opens) : (app 0).app U (A.one U) = B.one U

namespace SheafGradedAlgebraHom

variable {A B : SheafGradedAlgebra S} (ψ : SheafGradedAlgebraHom A B)

/-- The map on homogeneous sections of degree `n` over an open. -/
noncomputable def sectionPieceHom (U : S.Opens) (n : ℕ) :
    A.sectionPieces U n →+ B.sectionPieces U n where
  toFun := (ψ.app (n : ℤ)).app U
  map_zero' := map_zero _
  map_add' := map_add _

/-- The map `sectionPieceHom` is the degree-`n` component of `ψ` on sections. -/
theorem sectionPieceHom_apply (U : S.Opens) (n : ℕ) (a : A.sectionPieces U n) :
    ψ.sectionPieceHom U n a = (ψ.app (n : ℤ)).app U a := rfl

/-- The map on homogeneous sections of degree zero preserves the unit. -/
theorem sectionPieceHom_one (U : S.Opens) :
    ψ.sectionPieceHom U 0 (A.one U) = B.one U := ψ.app_one U

/-- The maps on homogeneous sections preserve products. -/
theorem sectionPieceHom_mul (U : S.Opens) (i j : ℕ) (a : A.sectionPieces U i)
    (b : A.sectionPieces U j) :
    ψ.sectionPieceHom U (i + j) ((A.mul (i : ℤ) (j : ℤ)).app U a b) =
      (B.mul (i : ℤ) (j : ℤ)).app U (ψ.sectionPieceHom U i a) (ψ.sectionPieceHom U j b) :=
  ψ.app_mul (i : ℤ) (j : ℤ) U a b

/-- The homomorphism of the rings of sections over an open. -/
noncomputable def sectionRingHom (U : S.Opens) :
    A.sectionRing U →+* B.sectionRing U :=
  DirectSum.toSemiring
    (fun n ↦ (DirectSum.of (B.sectionPieces U) n).comp (ψ.sectionPieceHom U n))
    ((congrArg (DirectSum.of (B.sectionPieces U) 0) (ψ.sectionPieceHom_one U)).trans
      (DirectSum.one_def _).symm)
    (fun {i j} a b ↦ by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply]
      rw [DirectSum.of_mul_of]
      exact congrArg (DirectSum.of (B.sectionPieces U) (i + j))
        (ψ.sectionPieceHom_mul U i j a b))

/-- On homogeneous sections, the homomorphism of the rings of sections is `sectionPieceHom`. -/
theorem sectionRingHom_of (U : S.Opens) {n : ℕ} (a : A.sectionPieces U n) :
    ψ.sectionRingHom U (DirectSum.of (A.sectionPieces U) n a) =
      DirectSum.of (B.sectionPieces U) n (ψ.sectionPieceHom U n a) :=
  DirectSum.toSemiring_of _ _ _ n a

/-- The homomorphism of the graded rings of sections over an open. -/
noncomputable def sectionHom (U : S.Opens) : A.grading U →+*ᵍ B.grading U where
  __ := ψ.sectionRingHom U
  map_mem := fun {_ _} hx ↦ by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨_, (ψ.sectionRingHom_of U y).symm⟩

/-- On homogeneous sections, the homomorphism of the graded rings of sections is `sectionPieceHom`.
-/
theorem sectionHom_of (U : S.Opens) {n : ℕ} (a : A.sectionPieces U n) :
    ψ.sectionHom U (DirectSum.of (A.sectionPieces U) n a) =
      DirectSum.of (B.sectionPieces U) n (ψ.sectionPieceHom U n a) :=
  ψ.sectionRingHom_of U a

/-- The maps on homogeneous sections commute with restriction. -/
theorem sectionPieceHom_resPiece {U V : S.Opens} (h : U ≤ V) (n : ℕ)
    (a : A.sectionPieces V n) :
    ψ.sectionPieceHom U n (A.resPiece h n a) =
      B.resPiece h n (ψ.sectionPieceHom V n a) :=
  PresheafOfModules.naturality_apply (ψ.app (n : ℤ)).val (homOfLE h).op a

/-- The homomorphisms of the graded rings of sections commute with restriction. -/
theorem res_comp_sectionHom {U V : S.Opens} (h : U ≤ V) :
    (B.res h).comp (ψ.sectionHom V) = (ψ.sectionHom U).comp (A.res h) := by
  refine GradedRingHom.ext fun x ↦ ?_
  change (B.resRingHom h) (ψ.sectionRingHom V x) = ψ.sectionRingHom U (A.resRingHom h x)
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | of n y =>
    rw [ψ.sectionRingHom_of, B.resRingHom_of, A.resRingHom_of, ψ.sectionRingHom_of]
    exact congrArg (DirectSum.of (B.sectionPieces U) n)
      (ψ.sectionPieceHom_resPiece h n y).symm
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end SheafGradedAlgebraHom

end DCAG.AlgebraicGeometry.RelativeProjMapDomain

end
