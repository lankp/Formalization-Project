/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; shorter proofs; the commutation of
the tensor functor with the shift is added.
-/
module

public import Mathlib.CategoryTheory.Shift.CommShift
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensor
public import Preliminaries.DifferentialGradedAlgebra.Module.HasShift
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The tensor product with a bimodule commutes with the shift

Let `M` be a right differential graded `A`-module and `N` a differential graded
`(A, B)`-bimodule.  The isomorphism `(M ⊗_A N)[k] ≅ M[k] ⊗_A N` is the identity on pure tensors,
without a sign.

## Main definitions

* `DifferentialGraded.Bimodule.tensorObj`, `DifferentialGraded.Bimodule.tensorPure`: the module
  `M ⊗_A N` and its pure tensors.
* `DifferentialGraded.Bimodule.tensorShiftIso`: the isomorphism `(M ⊗_A N)[k] ≅ M[k] ⊗_A N`.
* `DifferentialGraded.Bimodule.tensorCompFunctorCommShift`: the functor `M ↦ M ⊗_A N` commutes
  with the shift.

## Main results

* `DifferentialGraded.Bimodule.tensorObj_hom_ext`: homomorphisms out of `M ⊗_A N` that agree on
  pure tensors are equal.

## References

* [Stacks Project, Tag 0FQN](https://stacks.math.columbia.edu/tag/0FQN)
-/

@[expose] public section

open CategoryTheory

namespace DifferentialGraded.Bimodule

universe u

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra.{u, u} R}

open DifferentialGradedModule

/-- The right differential graded `B`-module `M ⊗_A N`. Reducible, so that the lemmas on
`tensorDGFunctor` apply. -/
noncomputable abbrev tensorObj (N : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A) :
    DifferentialGradedModule.{u, u, u} B :=
  (tensorDGFunctor N).functor.obj M

/-- The bilinear map `(x, y) ↦ x ⊗ y` with values in `M ⊗_A N`. Reducible, as `tensorObj` is. -/
noncomputable abbrev tensorPure (N : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A) :
    BalancedBilinearMap M N (tensorObj N M) :=
  (tensorDGFunctor N).pure M

/-- The composite of a balanced bilinear map with a homomorphism of its target. -/
noncomputable def BalancedBilinearMap.postcomp {M : DifferentialGradedModule.{u, u, u} A}
    {N : Bimodule A B} {P Q : DifferentialGradedModule.{u, u, u} B}
    (t : BalancedBilinearMap M N P) (g : P ⟶ Q) : BalancedBilinearMap M N Q where
  toLinearMap := t.toLinearMap.compr₂ g.toFun
  map_grading p q x y := g.map_grading _ _ (t.map_grading p q x y)
  map_d p x y := by
    have hg (z : P.M) : Q.d (g.toFun z) = g.toFun (P.d z) := (LinearMap.congr_fun g.map_d z).symm
    simp only [LinearMap.compr₂_apply, hg, t.map_d p x y, map_add, map_zsmul]
  balance p q n x y a := congrArg g.toFun (t.balance p q n x y a)
  map_right x y b := by
    simp only [LinearMap.compr₂_apply, t.map_right x y b, g.map_smul]

/-- Two homomorphisms out of `M ⊗_A N` that agree on pure tensors are equal. -/
theorem tensorObj_hom_ext (N : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A)
    {P : DifferentialGradedModule.{u, u, u} B} (g h : tensorObj N M ⟶ P)
    (H : ∀ (x : M.M) (y : N.rightModule.M), g.toFun ((tensorPure N M).toLinearMap x y) =
      h.toFun ((tensorPure N M).toLinearMap x y)) : g = h :=
  ((tensorDGFunctor N).universal M P ((tensorPure N M).postcomp g)).unique (fun _ _ ↦ rfl)
    fun x y ↦ (H x y).symm

/-- The homomorphism `g ⊗ 1` sends `x ⊗ y` to `g x ⊗ y`. -/
theorem tensorCompFunctor_map_pure (N : Bimodule A B)
    {M P : DifferentialGradedModule.{u, u, u} A} (g : M ⟶ P) (x : M.M) (y : N.rightModule.M) :
    ((tensorCompFunctor N).map g).toFun ((tensorPure N M).toLinearMap x y) =
      (tensorPure N P).toLinearMap (g.toFun x) y :=
  (tensorDGFunctor N).map_pure (cocycleOfHom A g).1 x y

section Shift

variable (N : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A) (k : ℤ)

/-- Two homomorphisms out of `(M ⊗_A N)[k]` that agree on pure tensors are equal. -/
private theorem shift_tensorObj_hom_ext {P : DifferentialGradedModule.{u, u, u} B}
    (g h : shift (tensorObj N M) k ⟶ P)
    (H : ∀ (x : M.M) (y : N.rightModule.M), g.toFun ((tensorPure N M).toLinearMap x y) =
      h.toFun ((tensorPure N M).toLinearMap x y)) : g = h := by
  let e := (shiftFunctorCompIsoId (DifferentialGradedModule.{u, u, u} B) k (-k)
    (add_neg_cancel k)).inv.app (tensorObj N M)
  have he (z) : e.toFun z = z := shiftFunctorCompIsoId_inv_toFun _ k (-k) _ z
  have h' : e ≫ shiftMap g (-k) = e ≫ shiftMap h (-k) :=
    tensorObj_hom_ext N M _ _ fun x y ↦ by
      change g.toFun (e.toFun _) = h.toFun (e.toFun _)
      rw [he, H]
  refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦ ?_)
  have hz : g.toFun (e.toFun z) = h.toFun (e.toFun z) :=
    LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun h') z
  rwa [he] at hz

/-- A balanced bilinear map on `M` and `N` with values in `P`, as one on `M[k]` and `N` with values
in `P[k]`. -/
private noncomputable def BalancedBilinearMap.shift {M : DifferentialGradedModule.{u, u, u} A}
    {N : Bimodule A B} {P : DifferentialGradedModule.{u, u, u} B}
    (t : BalancedBilinearMap M N P) (k : ℤ) :
    BalancedBilinearMap (shift M k) N (shift P k) where
  toLinearMap := t.toLinearMap
  map_grading p q x y := by
    have h := t.map_grading (p + k) q x y
    rwa [add_right_comm] at h
  map_d p x y := by
    refine (congrArg (k.negOnePow • ·) (t.map_d (p + k) x y)).trans ?_
    have h : k.negOnePow * (p + k).negOnePow = p.negOnePow := by
      rw [Int.negOnePow_add, mul_left_comm, Int.units_mul_self, mul_one]
    have h' : t.toLinearMap ((k.negOnePow : ℤ) • M.d x.1) y =
        (k.negOnePow : ℤ) • t.toLinearMap (M.d x.1) y :=
      LinearMap.congr_fun (map_zsmul t.toLinearMap (k.negOnePow : ℤ) (M.d x.1)) y
    rw [smul_add, ← Units.smul_def, smul_smul, h]
    exact congrArg (· + _) h'.symm
  balance p q n x y a := t.balance (p + k) q n x y a
  map_right := t.map_right

/-- A balanced bilinear map composed with a homomorphism in its first variable. -/
private noncomputable def BalancedBilinearMap.precomp {M M' : DifferentialGradedModule.{u, u, u} A}
    {N : Bimodule A B} {P : DifferentialGradedModule.{u, u, u} B}
    (t : BalancedBilinearMap M N P) (g : M' ⟶ M) : BalancedBilinearMap M' N P where
  toLinearMap := t.toLinearMap ∘ₗ g.toFun
  map_grading p q x y := t.map_grading p q ⟨_, g.map_grading p x x.2⟩ y
  map_d p x y := by
    have hg : M.d (g.toFun x) = g.toFun (M'.d x) := (LinearMap.congr_fun g.map_d _).symm
    exact (t.map_d p ⟨_, g.map_grading p x x.2⟩ y).trans (by rw [hg]; rfl)
  balance p q n x y a := (congrArg (t.toLinearMap · (y : N.rightModule.M)) (g.map_smul _ _)).trans
    (t.balance p q n ⟨_, g.map_grading p x x.2⟩ y a)
  map_right x y b := t.map_right (g.toFun x) y b

private theorem exists_tensorShift :
    ∃ e : shift (tensorObj N M) k ≅ tensorObj N (shift M k),
      ∀ (x : M.M) (y : N.rightModule.M), e.hom.toFun ((tensorPure N M).toLinearMap x y) =
        (tensorPure N (shift M k)).toLinearMap x y := by
  let i := (shiftFunctorCompIsoId (DifferentialGradedModule.{u, u, u} A) k (-k)
    (add_neg_cancel k)).inv.app M
  let j := (shiftFunctorCompIsoId (DifferentialGradedModule.{u, u, u} B) (-k) k
    (neg_add_cancel k)).hom.app (tensorObj N (shift M k))
  obtain ⟨p, hp, -⟩ := (tensorDGFunctor N).universal (shift M k) _ ((tensorPure N M).shift k)
  obtain ⟨q, hq, -⟩ := (tensorDGFunctor N).universal M _
    (((tensorPure N (shift M k)).shift (-k)).precomp i)
  have hq' (x : M.M) (y : N.rightModule.M) :
      j.toFun (q.toFun ((tensorPure N M).toLinearMap x y)) =
        (tensorPure N (shift M k)).toLinearMap x y := by
    refine (shiftFunctorCompIsoId_hom_toFun _ (-k) k _ _).trans ((hq x y).trans ?_)
    exact congrArg ((tensorPure N (shift M k)).toLinearMap · y)
      (shiftFunctorCompIsoId_inv_toFun M k (-k) _ x)
  refine ⟨⟨shiftMap q k ≫ j, p, ?_, ?_⟩, hq'⟩
  · exact shift_tensorObj_hom_ext N M k _ _ fun x y ↦ (congrArg p.toFun (hq' x y)).trans (hp x y)
  · exact tensorObj_hom_ext N _ _ _ fun x y ↦
      (congrArg (fun z ↦ j.toFun (q.toFun z)) (hp x y)).trans (hq' x y)

/-- The isomorphism `(M ⊗_A N)[k] ≅ M[k] ⊗_A N` that is the identity on pure tensors. -/
@[stacks 0FQN, no_expose]
noncomputable def tensorShiftIso : shift (tensorObj N M) k ≅ tensorObj N (shift M k) :=
  (exists_tensorShift N M k).choose

/-- The isomorphism `(M ⊗_A N)[k] ≅ M[k] ⊗_A N` is the identity on pure tensors. -/
theorem tensorShiftIso_hom_pure (x : M.M) (y : N.rightModule.M) :
    (tensorShiftIso N M k).hom.toFun ((tensorPure N M).toLinearMap x y) =
      (tensorPure N (shift M k)).toLinearMap x y :=
  (exists_tensorShift N M k).choose_spec x y

/-- The isomorphism `M[k] ⊗_A N ≅ (M ⊗_A N)[k]` is the identity on pure tensors. -/
theorem tensorShiftIso_inv_pure (x : M.M) (y : N.rightModule.M) :
    (tensorShiftIso N M k).inv.toFun ((tensorPure N (shift M k)).toLinearMap x y) =
      (tensorPure N M).toLinearMap x y := by
  rw [← tensorShiftIso_hom_pure]
  exact LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun
    (tensorShiftIso N M k).hom_inv_id) _

end Shift

/-- The isomorphism `M[k] ⊗_A N ≅ (M ⊗_A N)[k]`, natural in `M`. -/
noncomputable def tensorCompCommShiftIso (N : Bimodule A B) (k : ℤ) :
    CategoryTheory.shiftFunctor (DifferentialGradedModule A) k ⋙ tensorCompFunctor N ≅
      tensorCompFunctor N ⋙ CategoryTheory.shiftFunctor (DifferentialGradedModule B) k :=
  NatIso.ofComponents (fun M ↦ (tensorShiftIso N M k).symm) fun {M P} g ↦
    tensorObj_hom_ext N (shift M k) _ _ fun x y ↦
      ((congrArg (tensorShiftIso N P k).inv.toFun
        (tensorCompFunctor_map_pure N (shiftMap g k) x y)).trans
          (tensorShiftIso_inv_pure N P k _ y)).trans
        ((congrArg ((tensorCompFunctor N).map g).toFun (tensorShiftIso_inv_pure N M k x y)).trans
          (tensorCompFunctor_map_pure N g x y)).symm

/-- The functor `M ↦ M ⊗_A N` commutes with the shift. -/
@[instance_reducible, ega "II 2.1.2" "special case"]
noncomputable instance tensorCompFunctorCommShift (N : Bimodule A B) :
    (tensorCompFunctor N).CommShift ℤ where
  commShiftIso := tensorCompCommShiftIso N
  commShiftIso_zero := by
    ext M
    rw [Functor.CommShift.isoZero_hom_app]
    refine tensorObj_hom_ext N (shift M 0) _ _ fun x y ↦ ?_
    refine (tensorShiftIso_inv_pure N M 0 x y).trans (Eq.symm ?_)
    refine (shiftFunctorZero_inv_toFun (tensorObj N M) _).trans ?_
    refine (tensorCompFunctor_map_pure N _ x y).trans ?_
    exact congrArg ((tensorPure N M).toLinearMap · y) (shiftFunctorZero_hom_toFun M x)
  commShiftIso_add a b := by
    ext M
    rw [Functor.CommShift.isoAdd_hom_app]
    refine tensorObj_hom_ext N (shift M (a + b)) _ _ fun x y ↦ ?_
    refine (tensorShiftIso_inv_pure N M (a + b) x y).trans (Eq.symm ?_)
    refine (shiftFunctorAdd_inv_toFun (tensorObj N M) a b _).trans ?_
    have h := (tensorCompFunctor_map_pure N
      ((shiftFunctorAdd (DifferentialGradedModule A) a b).hom.app M) x y).trans
        (congrArg ((tensorPure N (shift (shift M a) b)).toLinearMap · y)
          (shiftFunctorAdd_hom_toFun M a b x))
    refine (congrArg (fun z ↦ (tensorShiftIso N M a).inv.toFun
      ((tensorShiftIso N (shift M a) b).inv.toFun z)) h).trans ?_
    exact (congrArg (tensorShiftIso N M a).inv.toFun
      (tensorShiftIso_inv_pure N (shift M a) b x y)).trans (tensorShiftIso_inv_pure N M a x y)

end DifferentialGraded.Bimodule
