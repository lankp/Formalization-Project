/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.FreeGradedModule
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedForgetRightAdjoint
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedRelativeTensorUnitor

/-!
# Homomorphisms out of a shifted regular graded module

For a sheaf of graded algebras `A` and a right graded `A`-module `N`, a global section `x` of `N`
of degree `d` defines a homomorphism `A(-d) ⟶ N`, `a ↦ x · a`, and every homomorphism
`A(-d) ⟶ N` arises in this way from the image of the unit.

## Main definitions

* `SheafOfModules.GradedModule.shiftedRegularHom`: the homomorphism `A(-d) ⟶ N` attached to a
  global section of `N` of degree `d`.
* `SheafOfModules.GradedModule.sectionOfShiftedRegularHom`: the image of the unit under a
  homomorphism `A(-d) ⟶ N`.

## Main results

* `SheafOfModules.GradedModule.shiftedRegularHom_sectionOfShiftedRegularHom`: every homomorphism
  `A(-d) ⟶ N` is attached to the image of the unit.

## Implementation notes

Graded algebras, graded modules, the regular module and the shift are AxiomMath's
(`SheafOfModules.GradedModule.regularModule`, `SheafOfModules.GradedModule.shift`); `A(-d)` is
`(regularModule A).shift (-d)`.

## Tags

graded module, shift, sheaf of modules
-/

@[expose] public section

universe u

open CategoryTheory Opposite

namespace SheafOfModules.GradedModule
variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {A : GradedAlgebra.{u, u} R} (N : GradedModule.{u, u, u} A) {d : ℤ}
  (x : (N.piece d).sections)

/-- The component of `shiftedRegularHom` on sections: `a ↦ x · a`. -/
def shiftedRegularHomApp (p : ℤ) (U : Cᵒᵖ) :
    (A.piece (p + -d)).val.obj U →ₗ[R.obj.obj U] (N.piece p).val.obj U where
  toFun y := castHom N.piece (by lia : d + (p + -d) = p) U (N.smul d (p + -d) U (x.eval U) y)
  map_add' y y' := by simp only [map_add]
  map_smul' r y := by rw [N.smul_smul_right, castHom_smul, RingHom.id_apply]

/-- The component of `shiftedRegularHom` sends `y` to `x · y`, transported from degree
`d + (p - d)` to degree `p`. -/
theorem shiftedRegularHomApp_apply (p : ℤ) (U : Cᵒᵖ) (y : (A.piece (p + -d)).val.obj U) :
    shiftedRegularHomApp N x p U y =
      castHom N.piece (by lia : d + (p + -d) = p) U (N.smul d (p + -d) U (x.eval U) y) :=
  rfl

/-- The components of `shiftedRegularHom` commute with restriction. -/
theorem shiftedRegularHomApp_naturality (p : ℤ) {U V : Cᵒᵖ} (f : U ⟶ V)
    (y : (A.piece (p + -d)).val.obj U) (y' : (A.piece (p + -d)).val.obj V)
    (hy : y' = (A.piece (p + -d)).val.map f y) :
    shiftedRegularHomApp N x p V y' = (N.piece p).val.map f (shiftedRegularHomApp N x p U y) := by
  rw [shiftedRegularHomApp_apply, shiftedRegularHomApp_apply, castHom_naturality,
    N.smul_naturality, hy]
  congr 3
  exact (x.property f).symm

/-- The components of `shiftedRegularHom` commute with the action of `A`. -/
theorem shiftedRegularHomApp_smul (p i : ℤ) (U : Cᵒᵖ) (y : (A.piece (p + -d)).val.obj U)
    (b : (A.piece i).val.obj U) (z : (A.piece (p + i + -d)).val.obj U)
    (hz : HEq z ((A.mul (p + -d) i).app U y b)) :
    shiftedRegularHomApp N x (p + i) U z = N.smul p i U (shiftedRegularHomApp N x p U y) b := by
  rw [shiftedRegularHomApp_apply, shiftedRegularHomApp_apply, Cofree.smul_castHom_left]
  apply eq_of_heq
  refine (heq_castHom _ _ _ _).trans (HEq.trans ?_ (heq_castHom _ _ _ _).symm)
  refine HEq.trans ?_ (N.smul_mul d (p + -d) i U _ y b).symm
  have hdeg : p + -d + i = p + i + -d := by lia
  rw [show z = castHom A.piece hdeg U ((A.mul (p + -d) i).app U y b) from
    eq_of_heq (hz.trans (heq_castHom _ _ _ _).symm), Cofree.smul_castHom_right]
  exact heq_castHom _ _ _ _

/-- The homomorphism `A(-d) ⟶ N` of graded modules attached to a global section `x` of `N` of
degree `d`: `a ↦ x · a`. -/
def shiftedRegularHom : (regularModule A).shift (-d) ⟶ N where
  app p := ⟨{ app U := ModuleCat.ofHom (shiftedRegularHomApp N x p U)
              naturality := fun f ↦ by
                ext y
                exact shiftedRegularHomApp_naturality N x p f y _ rfl }⟩
  map_smul p i U y b := shiftedRegularHomApp_smul N x p i U y b _ (heq_castHom _ _ _ _)

/-- On sections, `shiftedRegularHom` is `shiftedRegularHomApp`. -/
theorem shiftedRegularHom_app_apply (p : ℤ) (U : Cᵒᵖ) (y : (A.piece (p + -d)).val.obj U) :
    ((shiftedRegularHom N x).app p).val.app U y = shiftedRegularHomApp N x p U y :=
  rfl

variable (A) in
/-- The unit of `A`, as a global section of degree `d` of `A(-d)`.  Its value on an object `U` is
AxiomMath's `DCAG.Coherent.shiftedOne A d U`, which is defined for a graded algebra on a scheme
as a section over one open. -/
def shiftedOne (d : ℤ) : (((regularModule A).shift (-d)).piece d).sections :=
  PresheafOfModules.sectionsMk
    (fun U ↦ castHom A.piece (by lia : (0 : ℤ) = d + -d) U (A.one.eval U))
    fun {U V} f ↦ (castHom_naturality A.piece _ f _).trans (congrArg _ (A.one.property f))

/-- The global section of `N` of degree `d` attached to a homomorphism `A(-d) ⟶ N`: the image
of the unit. -/
def sectionOfShiftedRegularHom (φ : (regularModule A).shift (-d) ⟶ N) : (N.piece d).sections :=
  SheafOfModules.sectionsMap (φ.app d) (shiftedOne A d)

/-- Every homomorphism `A(-d) ⟶ N` of graded modules is the one attached to the image of the
unit: homomorphisms `A(-d) ⟶ N` are the global sections of `N` of degree `d`. -/
theorem shiftedRegularHom_sectionOfShiftedRegularHom
    (φ : (regularModule A).shift (-d) ⟶ N) :
    shiftedRegularHom N (sectionOfShiftedRegularHom N φ) = φ := by
  refine Hom.ext fun k ↦ ?_
  ext U y
  have h := φ.map_smul d (k + -d) U ((shiftedOne A d).eval U) y
  have hdeg : d + (k + -d) = k := by lia
  have hy : castHom ((regularModule A).shift (-d)).piece hdeg U
      (((regularModule A).shift (-d)).smul d (k + -d) U ((shiftedOne A d).eval U) y) = y := by
    apply eq_of_heq
    refine (heq_castHom _ _ _ _).trans ?_
    refine HEq.trans (heq_castHom A.piece (by lia : d + -d + (k + -d) = d + (k + -d) + -d) U
      ((A.mul (d + -d) (k + -d)).app U
        (castHom A.piece (by lia : (0 : ℤ) = d + -d) U (A.one.eval U)) y)) ?_
    refine HEq.trans ?_ (A.one_mul (k + -d) U y)
    exact heq_of_eq_of_heq (Cofree.smul_castHom_left (regularModule A)
      (by lia : (0 : ℤ) = d + -d) U (A.one.eval U) y) (heq_castHom _ _ _ _)
  change castHom N.piece hdeg U (N.smul d (k + -d) U
    ((φ.app d).val.app U ((shiftedOne A d).eval U)) y) = (φ.app k).val.app U y
  rw [← h, ← app_castHom φ hdeg, hy]

end SheafOfModules.GradedModule
