/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/HasShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Shift.Basic
public import Preliminaries.DifferentialGradedAlgebra.Module.Shift
public import Preliminaries.Tags.StacksAttribute

/-!
# The shift on the category of differential graded modules

The shift functors `M ↦ M[k]` of right differential graded modules form an action of `ℤ`. The
comparison isomorphisms `M[0] ≅ M` and `M[a + b] ≅ M[a][b]` are the identity of the underlying
module.

## Main definitions

* `DifferentialGradedModule.shiftMkCore`: the shift functors with their comparison isomorphisms.
* `DifferentialGradedModule.instHasShift`: the shift by `ℤ` on the category of differential graded
  modules.

## References

* [Stacks Project, Tag 09K6](https://stacks.math.columbia.edu/tag/09K6)
-/

@[expose] public section

open CategoryTheory

namespace DifferentialGradedModule

universe u v w

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra.{u, v} R)

/-- The comparison `M[0] ⟶ M`, the identity on underlying modules. -/
noncomputable def shiftZeroHom (M : DifferentialGradedModule A) : shift M 0 ⟶ M where
  toFun := LinearMap.id
  map_smul := by intros; rfl
  map_grading := by intro n x hx; simpa using hx
  map_d := by ext x; simp [shift_d]

/-- The comparison `M ⟶ M[0]`, the identity on underlying modules. -/
noncomputable def shiftZeroInv (M : DifferentialGradedModule A) : M ⟶ shift M 0 where
  toFun := LinearMap.id
  map_smul := by intros; rfl
  map_grading := by intro n x hx; simpa using hx
  map_d := by ext x; simp [shift_d]

/-- The comparison `M[a + b] ⟶ (M[a])[b]`, the identity on underlying modules. -/
noncomputable def shiftAddHom (M : DifferentialGradedModule A) (a b : ℤ) :
    shift M (a + b) ⟶ shift (shift M a) b where
  toFun := LinearMap.id
  map_smul := by intros; rfl
  map_grading := by
    intro n x hx
    have hx' : x ∈ M.grading (n + (a + b)) := hx
    change x ∈ M.grading (n + b + a)
    rwa [show n + b + a = n + (a + b) from by lia]
  map_d := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, shift_d, LinearMap.smul_apply]
    rw [Int.negOnePow_add, mul_comm a.negOnePow b.negOnePow]
    simp [smul_smul]

/-- The comparison `(M[a])[b] ⟶ M[a + b]`, the identity on underlying modules. -/
noncomputable def shiftAddInv (M : DifferentialGradedModule A) (a b : ℤ) :
    shift (shift M a) b ⟶ shift M (a + b) where
  toFun := LinearMap.id
  map_smul := by intros; rfl
  map_grading := by
    intro n x hx
    have hx' : x ∈ M.grading (n + b + a) := hx
    change x ∈ M.grading (n + (a + b))
    rwa [show n + (a + b) = n + b + a from by lia]
  map_d := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, shift_d, LinearMap.smul_apply]
    rw [Int.negOnePow_add, mul_comm a.negOnePow b.negOnePow]
    simp [smul_smul]

/-- Shifting by `0` is the identity functor. -/
noncomputable def shiftZeroIso : shiftFunctor A 0 ≅ 𝟭 _ where
  hom := { app := shiftZeroHom A, naturality := by intros; apply Hom.ext; rfl }
  inv := { app := shiftZeroInv A, naturality := by intros; apply Hom.ext; rfl }
  hom_inv_id := by ext M; apply Hom.ext; rfl
  inv_hom_id := by ext M; apply Hom.ext; rfl

/-- Shifting by `a + b` is shifting by `a` and then by `b`. -/
noncomputable def shiftAddIso (a b : ℤ) :
    shiftFunctor A (a + b) ≅ shiftFunctor A a ⋙ shiftFunctor A b where
  hom := { app := fun M ↦ shiftAddHom A M a b, naturality := by intros; apply Hom.ext; rfl }
  inv := { app := fun M ↦ shiftAddInv A M a b, naturality := by intros; apply Hom.ext; rfl }
  hom_inv_id := by ext M; apply Hom.ext; rfl
  inv_hom_id := by ext M; apply Hom.ext; rfl

private theorem eqToHom_toFun {M N : DifferentialGradedModule A} (h : M = N) (x : M.M) :
    (eqToHom h).toFun x = cast (congrArg DifferentialGradedModule.M h) x := by
  cases h
  rfl

private theorem eqToHom_shift_apply (X : DifferentialGradedModule A) (a b : ℤ)
    (h : shift X a = shift X b) (x : X.M) : (eqToHom h).toFun x = x := by
  rw [eqToHom_toFun]
  have he : congrArg DifferentialGradedModule.M h = (rfl : X.M = X.M) := Subsingleton.elim _ _
  rfl

/-- The shift functors on differential graded modules, together with the comparison isomorphisms
making them an action of the additive monoid `ℤ`. -/
@[implicit_reducible]
noncomputable def shiftMkCore : ShiftMkCore (DifferentialGradedModule.{u, v, w} A) ℤ where
  F := shiftFunctor A
  zero := shiftZeroIso A
  add := shiftAddIso A
  assoc_hom_app := by
    intro m₁ m₂ m₃ X
    apply Hom.ext
    ext x
    simp [shiftAddIso, shiftAddHom, Hom.comp_toFun_apply, eqToHom_shift_apply]
  zero_add_hom_app := by
    intro n X
    apply Hom.ext
    ext x
    simp [shiftAddIso, shiftAddHom, shiftZeroIso, shiftZeroInv, Hom.comp_toFun_apply,
      eqToHom_shift_apply]
  add_zero_hom_app := by
    intro n X
    apply Hom.ext
    ext x
    simp [shiftAddIso, shiftAddHom, shiftZeroIso, shiftZeroInv, Hom.comp_toFun_apply,
      eqToHom_shift_apply]

/-- The shift functors make the category of right differential graded modules a category with a
`ℤ`-shift. -/
noncomputable instance instHasShift : HasShift (DifferentialGradedModule.{u, v, w} A) ℤ :=
  hasShiftMk _ _ (shiftMkCore.{u, v, w} A)

/-- Shifting a homomorphism leaves its underlying linear map unchanged. -/
@[simp] theorem shiftFunctor_int_map_toFun (k : ℤ) {M N : DifferentialGradedModule A}
    (f : M ⟶ N) :
    ((CategoryTheory.shiftFunctor (DifferentialGradedModule A) k).map f).toFun = f.toFun := rfl

/-- The shift functors on differential graded modules are additive. -/
instance instShiftFunctorAdditive (k : ℤ) :
    (CategoryTheory.shiftFunctor (DifferentialGradedModule A) k).Additive where
  map_add := by intros; apply Hom.ext; rfl

section Apply

variable {A} (M : DifferentialGradedModule.{u, v, w} A)

/-- The isomorphism `M[0] ≅ M` is the identity on elements. -/
theorem shiftFunctorZero_hom_toFun (x : M.M) :
    ((shiftFunctorZero (DifferentialGradedModule.{u, v, w} A) ℤ).hom.app M).toFun x = x := by
  rfl

/-- The inverse of the isomorphism `M[0] ≅ M` is the identity on elements. -/
theorem shiftFunctorZero_inv_toFun (x : M.M) :
    ((shiftFunctorZero (DifferentialGradedModule.{u, v, w} A) ℤ).inv.app M).toFun x = x := by
  rfl

/-- The isomorphism `M[a + b] ≅ M[a][b]` is the identity on elements. -/
theorem shiftFunctorAdd_hom_toFun (a b : ℤ) (x : M.M) :
    ((shiftFunctorAdd (DifferentialGradedModule.{u, v, w} A) a b).hom.app M).toFun x = x := by
  rfl

/-- The inverse of the isomorphism `M[a + b] ≅ M[a][b]` is the identity on elements. -/
theorem shiftFunctorAdd_inv_toFun (a b : ℤ) (x : M.M) :
    ((shiftFunctorAdd (DifferentialGradedModule.{u, v, w} A) a b).inv.app M).toFun x = x := by
  rfl

/-- The isomorphism `M[k] ≅ M[a][b]` for `a + b = k` is the identity on elements. -/
theorem shiftFunctorAdd'_hom_toFun (a b k : ℤ) (h : a + b = k) (x : M.M) :
    ((shiftFunctorAdd' (DifferentialGradedModule.{u, v, w} A) a b k h).hom.app M).toFun x = x := by
  subst h
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd]
  exact shiftFunctorAdd_hom_toFun M a b x

/-- The inverse of the isomorphism `M[k] ≅ M[a][b]` for `a + b = k` is the identity on elements. -/
theorem shiftFunctorAdd'_inv_toFun (a b k : ℤ) (h : a + b = k) (x : M.M) :
    ((shiftFunctorAdd' (DifferentialGradedModule.{u, v, w} A) a b k h).inv.app M).toFun x = x := by
  subst h
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd]
  exact shiftFunctorAdd_inv_toFun M a b x

/-- The isomorphism `M[a][b] ≅ M` for `a + b = 0` is the identity on elements. -/
theorem shiftFunctorCompIsoId_hom_toFun (a b : ℤ) (h : a + b = 0) (x : M.M) :
    ((shiftFunctorCompIsoId (DifferentialGradedModule.{u, v, w} A) a b h).hom.app M).toFun x = x :=
  (shiftFunctorZero_hom_toFun M _).trans (shiftFunctorAdd'_inv_toFun M a b 0 h x)

/-- The inverse of the isomorphism `M[a][b] ≅ M` for `a + b = 0` is the identity on elements. -/
theorem shiftFunctorCompIsoId_inv_toFun (a b : ℤ) (h : a + b = 0) (x : M.M) :
    ((shiftFunctorCompIsoId (DifferentialGradedModule.{u, v, w} A) a b h).inv.app M).toFun x = x :=
  (shiftFunctorAdd'_hom_toFun M a b 0 h _).trans (shiftFunctorZero_inv_toFun M x)

/-- The isomorphism `M[a][b] ≅ M[b][a]` is the identity on elements. -/
theorem shiftFunctorComm_hom_toFun (a b : ℤ) (x : M.M) :
    ((shiftFunctorComm (DifferentialGradedModule.{u, v, w} A) a b).hom.app M).toFun x = x :=
  (shiftFunctorAdd'_hom_toFun M b a (a + b) (add_comm b a) _).trans
    (shiftFunctorAdd_inv_toFun M a b x)

/-- A sign times a homomorphism is that sign times the homomorphism on elements. -/
theorem Hom.units_smul_toFun_apply {N : DifferentialGradedModule.{u, v, w} A} (k : ℤˣ) (f : M ⟶ N)
    (x : M.M) :
    (k • f).toFun x = k • f.toFun x :=
  map_zsmul (AddMonoidHom.mk' (fun f : M ⟶ N ↦ f.toFun x) fun _ _ ↦ rfl) (k : ℤ) f

end Apply

end DifferentialGradedModule
