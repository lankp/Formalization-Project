/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjPresentationCompare/SymSectionRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjPresentationCompare.HomogeneousProduct
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.Basic

/-!
# The two graded rings of sections of `Sym(E)` are isomorphic

The graded rings `⨁ Symⁿ(E)(U)` formed by
`DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra` and by `DCAG.RelativeProj.Situation`
are isomorphic by the identity on the summands.

## Main definitions

* `DCAG.SymGraded.situationSectionRingHom`: the ring map from the first to the second.
* `DCAG.SymGraded.situationSectionRingHomInv`: its inverse.
* `DCAG.SymGraded.situationGradedHom`: the first map, as a map of graded rings.

## Main results

* `DCAG.SymGraded.situationGradedHom_res`: it is compatible with restriction.
* `DCAG.SymGraded.situationSectionRingHom_strHom`: it is compatible with the maps from the structure
  sheaf.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace DCAG.SymGraded

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (hqc : IsQuasicoherentPieces E)
  (U : X.Opens)

/-- The ring map between the two graded rings of sections of `Sym(E)` that is the identity on each
summand. -/
def situationSectionRingHom :
    (situationSheafGradedAlgebra E hqc).sectionRing U →+* (symSituation E).sectionRing U :=
  DirectSum.toSemiring (fun n ↦ DirectSum.of ((symSituation E).sectionPieces U) n)
    (DCAG.RelativeProj.Situation.one_eq (symSituation E) U).symm
    (fun {i j} a b ↦
      (DCAG.RelativeProj.Situation.of_mul_of (symSituation E) U i j a b).symm)

/-- The inverse of `situationSectionRingHom`, also the identity on each summand. -/
def situationSectionRingHomInv :
    (symSituation E).sectionRing U →+* (situationSheafGradedAlgebra E hqc).sectionRing U :=
  DirectSum.toSemiring
    (fun n ↦ DirectSum.of ((situationSheafGradedAlgebra E hqc).sectionPieces U) n)
    ((congrArg (DirectSum.of ((situationSheafGradedAlgebra E hqc).sectionPieces U) 0)
      ((DCAG.RelativeProj.Situation.sectionRingStructure (symSituation E)).one_homogeneous
        U)).trans ((situationSheafGradedAlgebra E hqc).one_eq U).symm)
    (fun {i j} a b ↦
      (congrArg (DirectSum.of ((situationSheafGradedAlgebra E hqc).sectionPieces U) (i + j))
        (eq_of_heq ((DCAG.RelativeProj.Situation.sectionRingStructure
          (symSituation E)).mul_homogeneous U i j a b))).trans
            ((situationSheafGradedAlgebra E hqc).of_mul_of U a b).symm)

/-- The map `situationSectionRingHom` is the identity on each summand. -/
theorem situationSectionRingHom_of {i : ℕ}
    (a : (situationSheafGradedAlgebra E hqc).sectionPieces U i) :
    situationSectionRingHom E hqc U
        (DirectSum.of ((situationSheafGradedAlgebra E hqc).sectionPieces U) i a) =
      DirectSum.of ((symSituation E).sectionPieces U) i a :=
  DirectSum.toSemiring_of _ _ _ i a

/-- The map `situationSectionRingHomInv` is the identity on each summand. -/
theorem situationSectionRingHomInv_of {i : ℕ}
    (a : (symSituation E).sectionPieces U i) :
    situationSectionRingHomInv E hqc U (DirectSum.of ((symSituation E).sectionPieces U) i a) =
      DirectSum.of ((situationSheafGradedAlgebra E hqc).sectionPieces U) i a :=
  DirectSum.toSemiring_of _ _ _ i a

/-- Two additive maps between direct sums compose to the identity if they do so on each summand. -/
private theorem comp_apply_eq_of_forall_of {ι : Type*} [DecidableEq ι] {A B : ι → Type*}
    [∀ i, AddCommMonoid (A i)] [∀ i, AddCommMonoid (B i)]
    (f : DirectSum ι A →+ DirectSum ι B) (g : DirectSum ι B →+ DirectSum ι A)
    (h : ∀ i a, g (f (DirectSum.of A i a)) = DirectSum.of A i a) (x : DirectSum ι A) :
    g (f x) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i a => exact h i a
  | add z w hz hw => simp [hz, hw]

/-- The map `situationSectionRingHomInv` is a left inverse of `situationSectionRingHom`. -/
theorem situationSectionRingHomInv_hom
    (x : (situationSheafGradedAlgebra E hqc).sectionRing U) :
    situationSectionRingHomInv E hqc U (situationSectionRingHom E hqc U x) = x :=
  comp_apply_eq_of_forall_of (situationSectionRingHom E hqc U).toAddMonoidHom
    (situationSectionRingHomInv E hqc U).toAddMonoidHom
    (fun _ a ↦ (congrArg (situationSectionRingHomInv E hqc U)
      (situationSectionRingHom_of E hqc U a)).trans (situationSectionRingHomInv_of E hqc U a)) x

/-- The map `situationSectionRingHomInv` is a right inverse of `situationSectionRingHom`. -/
theorem situationSectionRingHom_inv (y : (symSituation E).sectionRing U) :
    situationSectionRingHom E hqc U (situationSectionRingHomInv E hqc U y) = y :=
  comp_apply_eq_of_forall_of (situationSectionRingHomInv E hqc U).toAddMonoidHom
    (situationSectionRingHom E hqc U).toAddMonoidHom
    (fun _ a ↦ (congrArg (situationSectionRingHom E hqc U)
      (situationSectionRingHomInv_of E hqc U a)).trans (situationSectionRingHom_of E hqc U a)) y

/-- The map `situationSectionRingHom`, as a map of graded rings. -/
def situationGradedHom :
    (situationSheafGradedAlgebra E hqc).grading U →+*ᵍ (symSituation E).sectionRingGrading U where
  __ := situationSectionRingHom E hqc U
  map_mem := by
    rintro i x ⟨a, rfl⟩
    exact ⟨a, (situationSectionRingHom_of E hqc U a).symm⟩

/-- The map `situationGradedHom` is compatible with restriction of sections. -/
theorem situationGradedHom_res (U V : X.Opens) (h : U ≤ V) :
    (situationGradedHom E hqc U).comp ((situationSheafGradedAlgebra E hqc).res h) =
      (DCAG.RelativeProj.Situation.gradedSectionRestriction (symSituation E) U V h).comp
        (situationGradedHom E hqc V) := by
  refine GradedRingHom.ext fun x ↦ ?_
  induction x using DirectSum.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | of n y =>
    have h1 : ((situationSheafGradedAlgebra E hqc).res h)
        (DirectSum.of ((situationSheafGradedAlgebra E hqc).sectionPieces V) n y) =
        DirectSum.of ((situationSheafGradedAlgebra E hqc).sectionPieces U) n
          ((situationSheafGradedAlgebra E hqc).resPiece h n y) :=
      (situationSheafGradedAlgebra E hqc).resRingHom_of h y
    have h2 := DCAG.RelativeProj.Situation.gradedSectionRestriction_of (symSituation E) U V h n y
    exact ((congrArg (situationSectionRingHom E hqc U) h1).trans
      (situationSectionRingHom_of E hqc U _)).trans
        ((congrArg
          (DCAG.RelativeProj.Situation.gradedSectionRestriction (symSituation E) U V h)
            (situationSectionRingHom_of E hqc V y)).trans h2).symm
  | add z w hz hw =>
    exact (map_add _ z w).trans
      ((congrArg₂ (fun p q : (symSituation E).sectionRing U ↦ p + q) hz hw).trans
        (map_add _ z w).symm)

/-- The map `situationSectionRingHom` is compatible with the maps from `Γ(X, U)`. -/
theorem situationSectionRingHom_strHom (r : Γ(X, U)) :
    situationSectionRingHom E hqc U ((situationSheafGradedAlgebra E hqc).strHom U r) =
      (symSituation E).sectionRingBaseMap U r :=
  (congrArg (situationSectionRingHom E hqc U)
    ((situationSheafGradedAlgebra E hqc).strHom_apply U r)).trans
      ((situationSectionRingHom_of E hqc U _).trans
        ((DCAG.RelativeProj.Situation.sectionRingStructure
          (symSituation E)).baseMap_apply U r).symm)

/-- The map `situationSectionRingHomInv` respects the gradings. -/
theorem situationSectionRingHomInv_mem (i : ℕ) (y : (symSituation E).sectionRing U)
    (hy : y ∈ (symSituation E).sectionRingGrading U i) :
    situationSectionRingHomInv E hqc U y ∈ (situationSheafGradedAlgebra E hqc).grading U i := by
  obtain ⟨a, rfl⟩ := hy
  exact ⟨a, (situationSectionRingHomInv_of E hqc U a).symm⟩

end DCAG.SymGraded
