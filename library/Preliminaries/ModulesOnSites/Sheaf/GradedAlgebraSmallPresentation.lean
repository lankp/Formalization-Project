/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraSmallPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.EssentiallySmallInternalHom
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SitesAndSheaves.GlobalSections

/-!
# Sheaves of graded algebras with small sections
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe t a b w v u

namespace SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- Isomorphisms of the sections of a family `p` of sheaves of modules with those of the pieces of
`A`, compatible with restriction. -/
structure PieceEquiv (A : GradedAlgebra.{t, a} R) (p : ℤ → SheafOfModules.{b} R) where
  /-- The identification of the sections in degree `n` over `U`. -/
  equiv (n : ℤ) (U : Cᵒᵖ) : (p n).val.obj U ≃ₗ[R.obj.obj U] (A.piece n).val.obj U
  /-- The identifications commute with restriction. -/
  naturality (n : ℤ) {U V : Cᵒᵖ} (f : U ⟶ V) (x : (p n).val.obj U) :
    equiv n V ((p n).val.map f x) = (A.piece n).val.map f (equiv n U x)

namespace PieceEquiv

variable {A : GradedAlgebra.{t, a} R} {p : ℤ → SheafOfModules.{b} R} (e : PieceEquiv A p)

/-- The inverse isomorphisms commute with restriction. -/
theorem map_symm (n : ℤ) {U V : Cᵒᵖ} (f : U ⟶ V) (z : (A.piece n).val.obj U) :
    (p n).val.map f ((e.equiv n U).symm z) = (e.equiv n V).symm ((A.piece n).val.map f z) := by
  have h := e.naturality n f ((e.equiv n U).symm z)
  rw [LinearEquiv.apply_symm_apply] at h
  exact (e.equiv n V).eq_symm_apply.mpr h

/-- The inverse isomorphisms respect equal degrees. -/
theorem heq_symm (U : Cᵒᵖ) {i j : ℤ} (hij : i = j) {x : (A.piece i).val.obj U}
    {y : (A.piece j).val.obj U} (h : HEq x y) :
    HEq ((e.equiv i U).symm x) ((e.equiv j U).symm y) := by
  subst hij
  rw [eq_of_heq h]

/-- The multiplication of `A` on the sections of `p` over an object. -/
def mulApp (i j : ℤ) (U : Cᵒᵖ) :
    (p i).val.obj U →+ (p j).val.obj U →+ (p (i + j)).val.obj U :=
  AddMonoidHom.mk'
    (fun x ↦ AddMonoidHom.mk'
      (fun y ↦ (e.equiv (i + j) U).symm ((A.mul i j).app U (e.equiv i U x) (e.equiv j U y)))
      (fun y₁ y₂ ↦ by simp))
    (fun x₁ x₂ ↦ by ext y; simp)

/-- `e.mulApp i j U x y` corresponds to the product in `A`. -/
@[simp]
theorem mulApp_apply (i j : ℤ) (U : Cᵒᵖ) (x : (p i).val.obj U) (y : (p j).val.obj U) :
    e.mulApp i j U x y =
      (e.equiv (i + j) U).symm ((A.mul i j).app U (e.equiv i U x) (e.equiv j U y)) :=
  rfl

/-- The multiplication on `p` commutes with restriction. -/
theorem mulApp_naturality (i j : ℤ) {U V : Cᵒᵖ} (f : U ⟶ V) (x : (p i).val.obj U)
    (y : (p j).val.obj U) :
    (p (i + j)).val.map f (e.mulApp i j U x y) =
      e.mulApp i j V ((p i).val.map f x) ((p j).val.map f y) := by
  change (p (i + j)).val.map f
        ((e.equiv (i + j) U).symm ((A.mul i j).app U (e.equiv i U x) (e.equiv j U y))) =
      (e.equiv (i + j) V).symm ((A.mul i j).app V (e.equiv i V ((p i).val.map f x))
        (e.equiv j V ((p j).val.map f y)))
  rw [e.map_symm, DCAG.BilinearMap.naturality, e.naturality, e.naturality]

/-- The multiplication of `A` on `p`. -/
def mul (i j : ℤ) : BilinearMap (p i) (p j) (p (i + j)) where
  app U := e.mulApp i j U
  map_smul_left U r x y := by
    simp only [mulApp_apply, _root_.map_smul, DCAG.BilinearMap.map_smul_left]
  map_smul_right U r x y := by
    simp only [mulApp_apply, _root_.map_smul, DCAG.BilinearMap.map_smul_right]
  naturality f x y := e.mulApp_naturality _ _ f x y

/-- The product of `x` and `y` in `p` corresponds to that in `A`. -/
@[simp]
theorem mul_app (i j : ℤ) (U : Cᵒᵖ) (x : (p i).val.obj U) (y : (p j).val.obj U) :
    (e.mul i j).app U x y =
      (e.equiv (i + j) U).symm ((A.mul i j).app U (e.equiv i U x) (e.equiv j U y)) :=
  rfl

/-- The unit of `A` as a section of `p 0`. -/
def one : (p 0).sections :=
  PresheafOfModules.sectionsMk (fun U ↦ (e.equiv 0 U).symm (A.one.eval U))
    (fun {_ _} f ↦ by
      rw [e.map_symm]
      exact congrArg (e.equiv 0 _).symm (PresheafOfModules.sections_property A.one f))

/-- `e.one` corresponds to the unit of `A`. -/
@[simp]
theorem one_eval (U : Cᵒᵖ) : e.one.eval U = (e.equiv 0 U).symm (A.one.eval U) :=
  rfl

end PieceEquiv

/-- The sheaf of graded algebras with the pieces `p` and the multiplication of `A`. -/
def ofPieceEquiv {A : GradedAlgebra.{t, a} R} {p : ℤ → SheafOfModules.{b} R}
    (e : PieceEquiv A p) : GradedAlgebra.{t, b} R where
  piece := p
  mul := e.mul
  one := e.one
  mul_assoc i j k U x y z := by
    simp only [PieceEquiv.mul_app, LinearEquiv.apply_symm_apply]
    exact e.heq_symm U (add_assoc i j k) (A.mul_assoc i j k U _ _ _)
  one_mul i U x := by
    simp only [PieceEquiv.mul_app, PieceEquiv.one_eval, LinearEquiv.apply_symm_apply]
    exact (e.heq_symm U (zero_add i) (A.one_mul i U (e.equiv i U x))).trans
      (heq_of_eq ((e.equiv i U).symm_apply_apply x))
  mul_one i U x := by
    simp only [PieceEquiv.mul_app, PieceEquiv.one_eval, LinearEquiv.apply_symm_apply]
    exact (e.heq_symm U (add_zero i) (A.mul_one i U (e.equiv i U x))).trans
      (heq_of_eq ((e.equiv i U).symm_apply_apply x))

/-- The isomorphism of `ofPieceEquiv e` with `A` is multiplicative. -/
theorem ofPieceEquiv_equiv_mul_app {A : GradedAlgebra.{t, a} R}
    {p : ℤ → SheafOfModules.{b} R} (e : PieceEquiv A p) (i j : ℤ) (U : Cᵒᵖ)
    (x : (p i).val.obj U) (y : (p j).val.obj U) :
    e.equiv (i + j) U (((ofPieceEquiv e).mul i j).app U x y) =
      (A.mul i j).app U (e.equiv i U x) (e.equiv j U y) :=
  (e.equiv (i + j) U).apply_symm_apply _

/-- The isomorphism of `ofPieceEquiv e` with `A` respects the units. -/
theorem ofPieceEquiv_equiv_one_eval {A : GradedAlgebra.{t, a} R}
    {p : ℤ → SheafOfModules.{b} R} (e : PieceEquiv A p) (U : Cᵒᵖ) :
    e.equiv 0 U ((ofPieceEquiv e).one.eval U) = A.one.eval U :=
  (e.equiv 0 U).apply_symm_apply _

section Small

/-- The lift of a sheaf of modules with small sections has small sections. -/
instance small_moduleULift_obj (M : SheafOfModules.{a} R) (U : Cᵒᵖ)
    [Small.{w} (M.val.obj U)] :
    Small.{w} (((DCAG.SheafOfModules.moduleULift.{w} R).obj M).val.obj U) :=
  inferInstanceAs (Small.{w} (ULift.{w} (M.val.obj U)))

variable (A : GradedAlgebra.{t, a} R)
  [∀ (n : ℤ) (U : Cᵒᵖ), Small.{w} ((A.piece n).val.obj U)]

/-- The degree-`n` piece of `A`, lifted to a larger universe. -/
abbrev piecePreShrink (n : ℤ) : SheafOfModules.{max a w} R :=
  (DCAG.SheafOfModules.moduleULift.{w} R).obj (A.piece n)

/-- The sections of the lifted piece are those of `A`. -/
def piecePreShrinkEquiv (n : ℤ) (U : Cᵒᵖ) :
    (piecePreShrink A n).val.obj U ≃ₗ[R.obj.obj U] (A.piece n).val.obj U :=
  ULift.moduleEquiv (R := R.obj.obj U) (M := (A.piece n).val.obj U)

/-- The degree-`n` piece of `A`, with sections in the universe `w`. -/
abbrev smallPiece (n : ℤ) : SheafOfModules.{w} R :=
  DCAG.SheafOfModules.sheafShrink.{w, a} R (piecePreShrink A n)

/-- The sections of `smallPiece A n` are those of the degree-`n` piece of `A`. -/
def smallPieceEquiv (n : ℤ) (U : Cᵒᵖ) :
    (smallPiece A n).val.obj U ≃ₗ[R.obj.obj U] (A.piece n).val.obj U :=
  (Shrink.linearEquiv (R.obj.obj U) ((piecePreShrink A n).val.obj U)).trans
    (piecePreShrinkEquiv A n U)

/-- `smallPieceEquiv` commutes with restriction. -/
theorem smallPieceEquiv_naturality (n : ℤ) {U V : Cᵒᵖ} (f : U ⟶ V)
    (x : (smallPiece A n).val.obj U) :
    smallPieceEquiv A n V ((smallPiece A n).val.map f x) =
      (A.piece n).val.map f (smallPieceEquiv A n U x) :=
  congrArg (piecePreShrinkEquiv A n V)
    (DCAG.shrinkPresheaf_map_apply (piecePreShrink A n).val.presheaf f x)

/-- The isomorphisms `smallPieceEquiv` in all degrees. -/
def smallPresentationEquiv : PieceEquiv A (smallPiece A) where
  equiv := smallPieceEquiv A
  naturality := smallPieceEquiv_naturality A

/-- The sheaf of graded algebras `A` with sections in the universe `w`, if those of `A` are small.
-/
def smallPresentation : GradedAlgebra.{t, w} R :=
  ofPieceEquiv (smallPresentationEquiv A)

/-- The isomorphism of `smallPresentation A` with `A` is multiplicative. -/
theorem smallPresentation_equiv_mul_app (i j : ℤ) (U : Cᵒᵖ)
    (x : (smallPiece A i).val.obj U) (y : (smallPiece A j).val.obj U) :
    smallPieceEquiv A (i + j) U
        (((smallPresentation A).mul i j).app U x y) =
      (A.mul i j).app U (smallPieceEquiv A i U x)
        (smallPieceEquiv A j U y) :=
  ofPieceEquiv_equiv_mul_app (smallPresentationEquiv A) i j U x y

/-- The isomorphism of `smallPresentation A` with `A` respects the units. -/
theorem smallPresentation_equiv_one_eval (U : Cᵒᵖ) :
    smallPieceEquiv A 0 U ((smallPresentation A).one.eval U) =
      A.one.eval U :=
  ofPieceEquiv_equiv_one_eval (smallPresentationEquiv A) U

/-- The degree-`n` pieces of `smallPresentation A` and `A` are isomorphic in a common universe. -/
def smallPresentationPieceIso (n : ℤ) :
    (DCAG.SheafOfModules.moduleULift.{a} R).obj ((smallPresentation A).piece n) ≅
      (DCAG.SheafOfModules.moduleULift.{w} R).obj (A.piece n) :=
  DCAG.SheafOfModules.sheafShrinkIso.{w, a} R (piecePreShrink A n)

end Small

end SheafOfModules.GradedAlgebra
