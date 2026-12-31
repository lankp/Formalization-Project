/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjBridge/SituationComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechOfSheavesOfModules.ModuleValuedComplex
public import Preliminaries.CommutativeAlgebra.DirectSum.GradedRingEquiv
public import SchemeTheory.ConstructionsOfSchemes.Constructions.RelativeProjSectionRings
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.Basic
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Bridge

/-!
# Two graded rings of sections of a sheaf of graded algebras

Let `A` be a commutative sheaf of graded algebras on a scheme `S`, zero in negative degrees and with
quasi-coherent homogeneous parts. The graded rings of sections of `A` as a `SheafGradedAlgebra` and
as a `RelativeProj.Situation` are isomorphic, compatibly with the functions on the base and with
restriction.

## Main definitions

* `situationOfGradedAlgebra`: the sheaf of graded algebras `A`, as a `RelativeProj.Situation`.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.SheafSymmetricAlgebra
open scoped DirectSum

namespace DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

variable {S : Scheme.{u}} (A : SheafOfModules.GradedAlgebra.{u, u} S.ringCatSheaf)
  (hcomm : IsCommutative A) (hneg : VanishesInNegativeDegrees A)
  (hqc : ∀ n : ℤ, ((A.piece n : S.Modules)).IsQuasicoherent)

/-! ### The situation on the same data -/

/-- The sheaf of graded algebras `A`, as a `RelativeProj.Situation`. -/
def situationOfGradedAlgebra : DCAG.RelativeProj.Situation.{u} where
  base := S
  algebra := A
  mul_comm := hcomm
  negative_isZero n hn := isZero_piece_of_neg A hneg n hn
  isQuasicoherent := hqc

/-- The homogeneous sections over an open of `S` form a commutative graded ring. -/
instance gcommRingSituationOfGradedAlgebra (U : S.Opens) :
    DirectSum.GCommRing ((situationOfGradedAlgebra A hcomm hneg hqc).sectionPieces U) :=
  DCAG.RelativeProj.Situation.sectionRingGradedRing
    (situationOfGradedAlgebra A hcomm hneg hqc) U

/-! ### The comparison -/

/-- The two products of homogeneous sections are equal. -/
theorem gMul_situationOfGradedAlgebra (U : S.Opens) (i j : ℕ)
    (a : (toSheafGradedAlgebra A hcomm hneg hqc).sectionPieces U i)
    (b : (toSheafGradedAlgebra A hcomm hneg hqc).sectionPieces U j) :
    (GradedMonoid.GMul.mul a b :
        (toSheafGradedAlgebra A hcomm hneg hqc).sectionPieces U (i + j)) =
      (GradedMonoid.GMul.mul
          (a : (situationOfGradedAlgebra A hcomm hneg hqc).sectionPieces U i)
          (b : (situationOfGradedAlgebra A hcomm hneg hqc).sectionPieces U j) :
        (situationOfGradedAlgebra A hcomm hneg hqc).sectionPieces U (i + j)) :=
  ((toSheafGradedAlgebra A hcomm hneg hqc).gMul_def U a b).trans
    (eq_of_heq ((DCAG.RelativeProj.Situation.sectionRingStructure
      (situationOfGradedAlgebra A hcomm hneg hqc)).mul_homogeneous U i j a b)).symm

/-- The isomorphism of the two rings of sections over an open; it is the identity on homogeneous
sections. -/
def situationSectionRingEquiv (U : S.Opens) :
    (toSheafGradedAlgebra A hcomm hneg hqc).sectionRing U ≃+*
      (situationOfGradedAlgebra A hcomm hneg hqc).sectionRing U :=
  DirectSum.gradedCongrRingEquiv
    (A := fun k : ℕ ↦ (toSheafGradedAlgebra A hcomm hneg hqc).sectionPieces U k)
    (B := fun k : ℕ ↦ (situationOfGradedAlgebra A hcomm hneg hqc).sectionPieces U k)
    (fun _ ↦ AddEquiv.refl _)
    (fun i j a b ↦ gMul_situationOfGradedAlgebra A hcomm hneg hqc U i j a b)

/-- The isomorphism of the two rings of sections is the identity on homogeneous sections. -/
theorem situationSectionRingEquiv_of (U : S.Opens) (k : ℕ)
    (y : (toSheafGradedAlgebra A hcomm hneg hqc).sectionPieces U k) :
    situationSectionRingEquiv A hcomm hneg hqc U (DirectSum.of _ k y) =
      DirectSum.of ((situationOfGradedAlgebra A hcomm hneg hqc).sectionPieces U) k y :=
  DirectSum.gradedCongr_of
    (A := fun k : ℕ ↦ (toSheafGradedAlgebra A hcomm hneg hqc).sectionPieces U k)
    (B := fun k : ℕ ↦ (situationOfGradedAlgebra A hcomm hneg hqc).sectionPieces U k)
    (fun _ ↦ AddEquiv.refl _) k y

/-- The inverse of the isomorphism of the two rings of sections is the identity on homogeneous
sections. -/
theorem situationSectionRingEquiv_symm_of (U : S.Opens) (k : ℕ)
    (y : (toSheafGradedAlgebra A hcomm hneg hqc).sectionPieces U k) :
    (situationSectionRingEquiv A hcomm hneg hqc U).symm
        (DirectSum.of ((situationOfGradedAlgebra A hcomm hneg hqc).sectionPieces U) k y) =
      DirectSum.of ((toSheafGradedAlgebra A hcomm hneg hqc).sectionPieces U) k y :=
  (situationSectionRingEquiv A hcomm hneg hqc U).symm_apply_eq.mpr
    (situationSectionRingEquiv_of A hcomm hneg hqc U k y).symm

/-! ### Compatibility with the gradings -/

/-- The isomorphism of the two rings of sections preserves degrees. -/
theorem situationSectionRingEquiv_mem_grading (U : S.Opens) (k : ℕ)
    {x : (toSheafGradedAlgebra A hcomm hneg hqc).sectionRing U}
    (hx : x ∈ (toSheafGradedAlgebra A hcomm hneg hqc).grading U k) :
    situationSectionRingEquiv A hcomm hneg hqc U x ∈
      (situationOfGradedAlgebra A hcomm hneg hqc).sectionRingGrading U k := by
  obtain ⟨y, rfl⟩ := hx
  rw [situationSectionRingEquiv_of]
  exact ⟨y, rfl⟩

/-- The inverse of the isomorphism of the two rings of sections preserves degrees. -/
theorem situationSectionRingEquiv_symm_mem (U : S.Opens) (k : ℕ)
    {x : (situationOfGradedAlgebra A hcomm hneg hqc).sectionRing U}
    (hx : x ∈ (situationOfGradedAlgebra A hcomm hneg hqc).sectionRingGrading U k) :
    (situationSectionRingEquiv A hcomm hneg hqc U).symm x ∈
      (toSheafGradedAlgebra A hcomm hneg hqc).grading U k := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨y, (situationSectionRingEquiv_symm_of A hcomm hneg hqc U k y).symm⟩

/-- The isomorphism of the two rings of sections, as a homomorphism of graded rings. -/
def situationSectionGradedHom (U : S.Opens) :
    (toSheafGradedAlgebra A hcomm hneg hqc).grading U →+*ᵍ
      (situationOfGradedAlgebra A hcomm hneg hqc).sectionRingGrading U where
  toRingHom := (situationSectionRingEquiv A hcomm hneg hqc U).toRingHom
  map_mem hx := situationSectionRingEquiv_mem_grading A hcomm hneg hqc U _ hx

/-- The inverse of the isomorphism of the two rings of sections, as a homomorphism of graded rings.
-/
def situationSectionGradedInv (U : S.Opens) :
    (situationOfGradedAlgebra A hcomm hneg hqc).sectionRingGrading U →+*ᵍ
      (toSheafGradedAlgebra A hcomm hneg hqc).grading U where
  toRingHom := (situationSectionRingEquiv A hcomm hneg hqc U).symm.toRingHom
  map_mem hx := situationSectionRingEquiv_symm_mem A hcomm hneg hqc U _ hx

/-- The composite of `situationSectionGradedInv` followed by `situationSectionGradedHom` is the
identity. -/
theorem situationSectionGradedHom_comp_inv (U : S.Opens) :
    (situationSectionGradedHom A hcomm hneg hqc U).comp
        (situationSectionGradedInv A hcomm hneg hqc U) =
      GradedRingHom.id
        ((situationOfGradedAlgebra A hcomm hneg hqc).sectionRingGrading U) :=
  GradedRingHom.ext fun x ↦
    (situationSectionRingEquiv A hcomm hneg hqc U).apply_symm_apply x

/-- The composite of `situationSectionGradedHom` followed by `situationSectionGradedInv` is the
identity. -/
theorem situationSectionGradedInv_comp_hom (U : S.Opens) :
    (situationSectionGradedInv A hcomm hneg hqc U).comp
        (situationSectionGradedHom A hcomm hneg hqc U) =
      GradedRingHom.id ((toSheafGradedAlgebra A hcomm hneg hqc).grading U) :=
  GradedRingHom.ext fun x ↦
    (situationSectionRingEquiv A hcomm hneg hqc U).symm_apply_apply x

/-! ### The structure map, and naturality in the open -/

/-- The isomorphism of the two rings of sections is compatible with the homomorphisms from the
functions on the base. -/
theorem situationSectionRingEquiv_strHom (U : S.Opens) (r : Γ(S, U)) :
    situationSectionRingEquiv A hcomm hneg hqc U
        ((toSheafGradedAlgebra A hcomm hneg hqc).strHom U r) =
      (situationOfGradedAlgebra A hcomm hneg hqc).sectionRingBaseMap U r :=
  (situationSectionRingEquiv_of A hcomm hneg hqc U 0 _).trans
    ((DCAG.RelativeProj.Situation.sectionRingStructure
      (situationOfGradedAlgebra A hcomm hneg hqc)).baseMap_apply U r).symm

/-- The isomorphisms of the two rings of sections commute with restriction. -/
theorem situationSectionRingEquiv_resRingHom {U V : S.Opens} (h : U ≤ V)
    (x : (toSheafGradedAlgebra A hcomm hneg hqc).sectionRing V) :
    situationSectionRingEquiv A hcomm hneg hqc U
        ((toSheafGradedAlgebra A hcomm hneg hqc).resRingHom h x) =
      (situationOfGradedAlgebra A hcomm hneg hqc).sectionRingRestrict U V h
        (situationSectionRingEquiv A hcomm hneg hqc V x) := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | of k y =>
      rw [SheafGradedAlgebra.resRingHom_of, situationSectionRingEquiv_of,
        situationSectionRingEquiv_of]
      exact ((DCAG.RelativeProj.Situation.sectionRingStructure
        (situationOfGradedAlgebra A hcomm hneg hqc)).restrict_of U V h k y).symm
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end DCAG.AlgebraicGeometry.RelativeProjBridge

end
