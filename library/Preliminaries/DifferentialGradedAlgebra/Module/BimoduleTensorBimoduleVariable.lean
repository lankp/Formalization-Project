/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorBimoduleVariable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorAdmissible
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorBimoduleMap

/-!
# The functor `W ⊗_B -` on bimodules

Let `W` be a right differential graded `B`-module. Differential graded `(B, C)`-bimodules are right
differential graded modules over `Bᵒᵖ ⊗_R C`, so `W ⊗_B -` is a functor from these modules to
differential graded `C`-modules.

## Main definitions

* `DifferentialGraded.Bimodule.tensorBimoduleFunctor`: the functor `W ⊗_B -`.
* `DifferentialGraded.Bimodule.tensorBimoduleNatTrans`: the morphism `W ⊗_B - ⟶ W' ⊗_B -` of a
  homomorphism `W ⟶ W'`.

## Main results

* `DifferentialGraded.Bimodule.isAdmissibleShortExact_tensorBimoduleFunctor_map`: the functor
  `W ⊗_B -` preserves admissible short exact sequences.

## References

* [Stacks Project, Tag 0FQJ](https://stacks.math.columbia.edu/tag/0FQJ)
* [Stacks Project, Tag 0BZ5](https://stacks.math.columbia.edu/tag/0BZ5)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule DifferentialGradedAlgebra

variable {R : Type u} [CommRing R] (B C : DifferentialGradedAlgebra.{u, u} R)

/-- A homomorphism of right modules that commutes with the left action of `B` is a homomorphism of
bimodules. -/
def homOfLeftActionTotal {N N' : Bimodule B C}
    (u : DifferentialGradedModule.Hom N.rightModule N'.rightModule)
    (hu : ∀ (b : B.A) (y : N.rightModule.M),
      u.toFun (leftActionTotal B C N.rightModule N.leftAction.1 b y) =
        leftActionTotal B C N'.rightModule N'.leftAction.1 b (u.toFun y)) :
    N ⟶ N' where
  rightHom := u
  map_left n q b y := by
    rw [← leftActionTotal_apply_coe B C N.rightModule N.leftAction.1 b y,
      ← leftActionTotal_apply_coe B C N'.rightModule N'.leftAction.1 b (u.gradedMap q y)]
    exact hu (b : B.A) (y : N.rightModule.M)

/-- An isomorphism of right modules that commutes with the left action of `B` is an isomorphism of
bimodules. -/
def isoOfRightIso {N N' : Bimodule B C} (e : N.rightModule ≅ N'.rightModule)
    (he : ∀ (b : B.A) (y : N.rightModule.M),
      e.hom.toFun (leftActionTotal B C N.rightModule N.leftAction.1 b y) =
        leftActionTotal B C N'.rightModule N'.leftAction.1 b (e.hom.toFun y)) :
    N ≅ N' where
  hom := homOfLeftActionTotal B C e.hom he
  inv := homOfLeftActionTotal B C e.inv (fun b y' ↦ by
    have hhi (z : N'.rightModule.M) : e.hom.toFun (e.inv.toFun z) = z :=
      congrArg (fun f : N'.rightModule ⟶ N'.rightModule ↦ f.toFun z) e.inv_hom_id
    have hih (z : N.rightModule.M) : e.inv.toFun (e.hom.toFun z) = z :=
      congrArg (fun f : N.rightModule ⟶ N.rightModule ↦ f.toFun z) e.hom_inv_id
    have h := he b (e.inv.toFun y')
    rw [hhi] at h
    rw [← h, hih])
  hom_inv_id := Bimodule.Hom.ext e.hom_inv_id
  inv_hom_id := Bimodule.Hom.ext e.inv_hom_id

/-- A homomorphism of right modules over `Bᵒᵖ ⊗_R C` as a homomorphism of `(B, C)`-bimodules. -/
def ofTensorHom {Y Y' : DifferentialGradedModule.{u, u, u} (tensorAlgebra B C)} (g : Y ⟶ Y') :
    ofTensorModule B C Y ⟶ ofTensorModule B C Y' :=
  tensorMapPreimage B C ((toTensorModuleOfTensorModuleIso B C Y).hom ≫ g ≫
    (toTensorModuleOfTensorModuleIso B C Y').inv)

/-- Reading the identity as a map of bimodules gives the identity. -/
theorem ofTensorHom_id (Y : DifferentialGradedModule.{u, u, u} (tensorAlgebra B C)) :
    ofTensorHom B C (𝟙 Y) = 𝟙 (ofTensorModule B C Y) := rfl

/-- Reading a composite as a map of bimodules gives the composite. -/
theorem ofTensorHom_comp {Y Y' Y'' : DifferentialGradedModule.{u, u, u} (tensorAlgebra B C)}
    (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    ofTensorHom B C (g ≫ h) = ofTensorHom B C g ≫ ofTensorHom B C h := rfl

/-- The bimodule of the module over `Bᵒᵖ ⊗_R C` of a bimodule `P` is `P`. -/
def ofTensorModuleToTensorModuleIso (P : Bimodule B C) :
    ofTensorModule B C (toTensorModule B C P) ≅ P :=
  (tensorFunctorFullyFaithful B C).preimageIso
    (toTensorModuleOfTensorModuleIso B C (toTensorModule B C P))

/-- A graded homomorphism of right differential graded `Bᵒᵖ ⊗_R C`-modules, read as a graded
homomorphism of the attached differential graded `(B, C)`-bimodules. -/
def ofTensorGradedHom {Y Y' : DifferentialGradedModule.{u, u, u} (tensorAlgebra B C)}
    (u : DifferentialGradedModule.GradedHom Y Y') :
    Bimodule.GradedHom B C (ofTensorModule B C Y) (ofTensorModule B C Y') :=
  tensorGradedPreimage B C
    { toFun := u.toFun
      map_smul := fun x t ↦ by
        change u.toFun (tensorActionApply B C (ofTensorModule B C Y) t x) =
          tensorActionApply B C (ofTensorModule B C Y') t (u.toFun x)
        rw [tensorActionApply_ofTensorModule, tensorActionApply_ofTensorModule]
        exact u.map_smul x t
      map_grading := u.map_grading }

/-- An admissible short exact sequence of right modules over `Bᵒᵖ ⊗_R C` is one of
`(B, C)`-bimodules. -/
theorem isAdmissibleShortExact_ofTensorHom
    {X Y Z : DifferentialGradedModule.{u, u, u} (tensorAlgebra B C)} (i : X ⟶ Y) (p : Y ⟶ Z)
    (h : DifferentialGradedModule.IsAdmissibleShortExact i p) :
    Bimodule.IsAdmissibleShortExact B C (ofTensorHom B C i) (ofTensorHom B C p) where
  injective := h.injective
  surjective := h.surjective
  exact := h.exact
  splitMono := ⟨ofTensorGradedHom B C h.admissibleMono.choose, h.admissibleMono.choose_spec⟩
  splitEpi := ⟨ofTensorGradedHom B C h.admissibleEpi.choose, h.admissibleEpi.choose_spec⟩

/-- The functor `W ⊗_B -` from right differential graded modules over `Bᵒᵖ ⊗_R C` to differential
graded `C`-modules. -/
def tensorBimoduleFunctor (W : DifferentialGradedModule.{u, u, u} B) :
    DifferentialGradedModule.{u, u, u} (tensorAlgebra B C) ⥤
      DifferentialGradedModule.{u, u, u} C where
  obj Y := tensorObj (ofTensorModule B C Y) W
  map g := tensorHomOfBimoduleHom (ofTensorHom B C g) W
  map_id Y := by
    rw [ofTensorHom_id]
    exact tensorHomOfBimoduleHom_id (ofTensorModule B C Y) W
  map_comp g h := by
    rw [ofTensorHom_comp]
    exact tensorHomOfBimoduleHom_comp (ofTensorHom B C g) (ofTensorHom B C h) W

/-- The functor `W ⊗_B -` on objects. -/
@[simp] theorem tensorBimoduleFunctor_obj (W : DifferentialGradedModule.{u, u, u} B)
    (Y : DifferentialGradedModule.{u, u, u} (tensorAlgebra B C)) :
    (tensorBimoduleFunctor B C W).obj Y = tensorObj (ofTensorModule B C Y) W := rfl

/-- The functor `W ⊗_B -` on morphisms. -/
@[simp] theorem tensorBimoduleFunctor_map (W : DifferentialGradedModule.{u, u, u} B)
    {Y Y' : DifferentialGradedModule.{u, u, u} (tensorAlgebra B C)} (g : Y ⟶ Y') :
    (tensorBimoduleFunctor B C W).map g = tensorHomOfBimoduleHom (ofTensorHom B C g) W := rfl

/-- The functor `W ⊗_B -` on a pure tensor. -/
theorem tensorBimoduleFunctor_map_pure (W : DifferentialGradedModule.{u, u, u} B)
    {Y Y' : DifferentialGradedModule.{u, u, u} (tensorAlgebra B C)} (g : Y ⟶ Y')
    (x : W.M) (y : Y.M) :
    ((tensorBimoduleFunctor B C W).map g).toFun
        ((tensorPure (ofTensorModule B C Y) W).toLinearMap x y) =
      (tensorPure (ofTensorModule B C Y') W).toLinearMap x (g.toFun y) :=
  tensorHomOfBimoduleHom_pure (ofTensorHom B C g) W x y

/-- The functor `W ⊗_B -` preserves admissible short exact sequences. -/
theorem isAdmissibleShortExact_tensorBimoduleFunctor_map
    (W : DifferentialGradedModule.{u, u, u} B)
    {X Y Z : DifferentialGradedModule.{u, u, u} (tensorAlgebra B C)} (i : X ⟶ Y) (p : Y ⟶ Z)
    (h : DifferentialGradedModule.IsAdmissibleShortExact i p) :
    DifferentialGradedModule.IsAdmissibleShortExact
      ((tensorBimoduleFunctor B C W).map i) ((tensorBimoduleFunctor B C W).map p) :=
  isAdmissibleShortExact_tensorHomOfBimoduleHom (isAdmissibleShortExact_ofTensorHom B C i p h) W

/-- The morphism `W ⊗_B - ⟶ W' ⊗_B -` of a homomorphism `ρ : W ⟶ W'`. -/
def tensorBimoduleNatTrans {W W' : DifferentialGradedModule.{u, u, u} B} (ρ : W ⟶ W') :
    tensorBimoduleFunctor B C W ⟶ tensorBimoduleFunctor B C W' where
  app Y := (tensorCompFunctor (ofTensorModule B C Y)).map ρ
  naturality _ _ g := ((tensorModuleNatTrans (ofTensorHom B C g)).naturality ρ).symm

/-- The component of `W ⊗_B - ⟶ W' ⊗_B -` at `Y` is `ρ` tensored with `Y`. -/
@[simp] theorem tensorBimoduleNatTrans_app
    {W W' : DifferentialGradedModule.{u, u, u} B} (ρ : W ⟶ W')
    (Y : DifferentialGradedModule.{u, u, u} (tensorAlgebra B C)) :
    (tensorBimoduleNatTrans B C ρ).app Y =
      (tensorCompFunctor (ofTensorModule B C Y)).map ρ := rfl

end DifferentialGraded.Bimodule

end
