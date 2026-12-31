/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StructureSheafGeometricStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportGeometricStalkCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocalRingDimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace

/-!
# The geometric stalks of the structure sheaf

## Main definitions

* `AlgebraicGeometry.Space.structureSheafModule`: the structure sheaf of an algebraic space as a
  module.
* `AlgebraicGeometry.Space.structureSheafGeometricStalkEquiv`: its stalk at a geometric point is the
  étale local ring.

## Main results

* `AlgebraicGeometry.Space.supportOfSheaf_structureSheafModule`: the support of the structure sheaf
  is the whole space.

## References

* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
* [Stacks Project, Tag 04KG](https://stacks.math.columbia.edu/tag/04KG)
* [Stacks Project, Tag 05VQ](https://stacks.math.columbia.edu/tag/05VQ)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The structure sheaf of an algebraic space as a module over itself. -/
abbrev structureSheafModule (X : AlgebraicSpaces B S hS) : Modules.{u, u} B S hS X.1 X.2 :=
  SheafOfModules.unit
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))

section Stalk

variable (X : AlgebraicSpaces B S hS) (x : GeometricPoint B S hS X.1)

/-- The isomorphism of additive groups from the étale local ring at a geometric point to the stalk
of the module `𝒪_X`. -/
def etaleLocalRingToStructureSheafStalkAddEquiv :
    (etaleLocalRing B S hS X.1 x) ≃+
      (geometricModuleStalk B S hS X x (structureSheafModule B S hS X) : Type (u + 1)) :=
  ((pointStalkRingEquiv B S hS X x).symm.toAddEquiv.trans
      (DCAG.unitModuleStalkLargeEquiv (etaleSitePoint B S hS X.1 x X.2)
        (smallEtaleRingedTopos B S hS X).O).toAddEquiv.symm).trans
    (geometricModuleStalkAddEquiv B S hS X x (structureSheafModule B S hS X))

/-- The isomorphism `etaleLocalRingToStructureSheafStalkAddEquiv` as a composite. -/
theorem etaleLocalRingToStructureSheafStalkAddEquiv_apply (a : etaleLocalRing B S hS X.1 x) :
    etaleLocalRingToStructureSheafStalkAddEquiv B S hS X x a =
      geometricModuleStalkAddEquiv B S hS X x (structureSheafModule B S hS X)
        ((DCAG.unitModuleStalkLargeEquiv (etaleSitePoint B S hS X.1 x X.2)
            (smallEtaleRingedTopos B S hS X).O).symm
          ((pointStalkRingEquiv B S hS X x).symm a)) :=
  rfl

/-- The isomorphism `etaleLocalRingToStructureSheafStalkAddEquiv` is linear over the étale local
ring. -/
theorem etaleLocalRingToStructureSheafStalkAddEquiv_smul
    (a b : etaleLocalRing B S hS X.1 x) :
    etaleLocalRingToStructureSheafStalkAddEquiv B S hS X x (a • b) =
      a • etaleLocalRingToStructureSheafStalkAddEquiv B S hS X x b := by
  refine Eq.trans (etaleLocalRingToStructureSheafStalkAddEquiv_apply B S hS X x (a • b)) ?_
  refine Eq.trans ?_ (congrArg (fun w ↦ a • w)
    (etaleLocalRingToStructureSheafStalkAddEquiv_apply B S hS X x b)).symm
  refine Eq.trans (congrArg (fun r ↦
      geometricModuleStalkAddEquiv B S hS X x (structureSheafModule B S hS X)
        ((DCAG.unitModuleStalkLargeEquiv (etaleSitePoint B S hS X.1 x X.2)
            (smallEtaleRingedTopos B S hS X).O).symm r))
      (map_mul (pointStalkRingEquiv B S hS X x).symm a b)) ?_
  refine Eq.trans
    (congrArg (geometricModuleStalkAddEquiv B S hS X x (structureSheafModule B S hS X))
      (map_smul (DCAG.unitModuleStalkLargeEquiv (etaleSitePoint B S hS X.1 x X.2)
          (smallEtaleRingedTopos B S hS X).O).symm
        ((pointStalkRingEquiv B S hS X x).symm a)
        ((pointStalkRingEquiv B S hS X x).symm b))) ?_
  refine Eq.trans (geometricModuleStalkAddEquiv_smul B S hS X x
    (structureSheafModule B S hS X) ((pointStalkRingEquiv B S hS X x).symm a) _) ?_
  exact congrArg (fun c ↦ c •
      geometricModuleStalkAddEquiv B S hS X x (structureSheafModule B S hS X)
        ((DCAG.unitModuleStalkLargeEquiv (etaleSitePoint B S hS X.1 x X.2)
            (smallEtaleRingedTopos B S hS X).O).symm
          ((pointStalkRingEquiv B S hS X x).symm b)))
    ((pointStalkRingEquiv B S hS X x).apply_symm_apply a)

/-- The stalk of the module `𝒪_X` at a geometric point is the étale local ring, as a module over
this ring. -/
def structureSheafGeometricStalkEquiv :
    (geometricModuleStalk B S hS X x (structureSheafModule B S hS X) : Type (u + 1)) ≃ₗ[
        etaleLocalRing B S hS X.1 x] (etaleLocalRing B S hS X.1 x) :=
  ((etaleLocalRingToStructureSheafStalkAddEquiv B S hS X x).toLinearEquiv
    (etaleLocalRingToStructureSheafStalkAddEquiv_smul B S hS X x)).symm

/-- The stalk of the module `𝒪_X` at a geometric point is nonzero. -/
theorem nontrivial_geometricModuleStalk_structureSheafModule :
    Nontrivial (geometricModuleStalk B S hS X x (structureSheafModule B S hS X)) := by
  let _ := isLocalRing_etaleLocalRing B S hS X.1 X.2 x
  exact (etaleLocalRingToStructureSheafStalkAddEquiv B S hS X x).toEquiv.nontrivial_congr.mp
    inferInstance

end Stalk

/-- The support of the structure sheaf of an algebraic space is the whole space. -/
theorem supportOfSheaf_structureSheafModule (X : AlgebraicSpaces B S hS) :
    supportOfSheaf B S hS X.1
        ((SheafOfModules.toSheaf _).obj (structureSheafModule B S hS X)) = Set.univ := by
  refine Set.eq_univ_of_forall fun pt ↦ ?_
  obtain ⟨xbar, hxbar⟩ := exists_geometricRepresentative B S hS X.1 pt
  subst hxbar
  exact (mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk_of_liesOver B S hS X
      (structureSheafModule B S hS X) xbar _ rfl).2
    (nontrivial_geometricModuleStalk_structureSheafModule B S hS X xbar)

end AlgebraicGeometry.Space
