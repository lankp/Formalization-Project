/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DGA/BimoduleTensorExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Functor
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorShift
public import Preliminaries.DifferentialGradedAlgebra.Pretriangulated

/-!
# Tensoring with a bimodule is exact on homotopy categories

Let `A` and `B` be differential graded algebras over a commutative ring `R` and let `N` be a
differential graded `(A, B)`-bimodule. The functor `M ↦ M ⊗_A N` on homotopy categories of
Tag 09LM commutes with the translation and carries distinguished triangles to distinguished
triangles, so it is an exact functor of triangulated categories.

## Main results

* `DifferentialGraded.Bimodule.tensorObj_hom_ext`: two homomorphisms out of `M ⊗_A N` that agree
  on pure tensors are equal.
* `DifferentialGraded.Bimodule.tensorCompFunctorCommShift`: tensoring with `N` commutes with the
  shift, through the comparison of Tag 0FQN.

## Implementation notes

*Everything is read off the universal property.* The value `M ⊗_A N` of the tensor functor is
specified by `DifferentialGraded.Bimodule.TensorDGFunctorData` and not by a presentation, so the
only available handle is the universal property. `tensorObj_hom_ext` turns its uniqueness half
into the extensionality principle used throughout: two homomorphisms out of `M ⊗_A N` agreeing
on pure tensors are equal. It applies to homomorphisms into *any* right differential graded
`B`-module, and that is what makes the two off-diagonal computations below available.

*The commutation with the shift is the sign-free comparison of Tag 0FQN.* The component of
`Functor.CommShift.commShiftIso` is the inverse of
`DifferentialGraded.Bimodule.tensorShiftIso`, and its three axioms are all proved by
extensionality on pure tensors: the comparison isomorphisms of
`DifferentialGradedModule.shiftMkCore` are the identity on underlying modules, so each side of
each axiom sends a pure tensor to the same pure tensor.

*The cone is compared through a degree `-1` homogeneous morphism.* The forward comparison
`(cone f) ⊗_A N ⟶ cone (f ⊗_A N)` is the lift of the balanced bilinear map
`(l, k) ⊗ y ↦ (l ⊗ y, k ⊗ y)`. Its inverse is assembled from the image of the inclusion of `L`
and the image of the *graded* section `k ↦ (0, k)` of the cone, which is a homogeneous morphism
of degree `-1` and not a homomorphism of differential graded modules. That the two composites
are the identity is proved by extensionality in both directions: the second off-diagonal
identity is an equality of degree `-1` homogeneous maps, which becomes an equality of
homomorphisms into the shift `(-1)` of the target, because the differential of a shift by `-1`
carries the sign `-1` and the defect of each of the two maps from being a chain map is the same.

*Universes are collapsed to one, inherited and not chosen here.*
`DifferentialGraded.Bimodule.TensorDGFunctorData` — and with it `tensorCompFunctor`,
`tensorHomotopyFunctor` and `tensorShiftIso` of Tags 09LM and 0FQN — is stated for
`DifferentialGradedAlgebra.{u, u} R` and `DifferentialGradedModule.{u, u, u}`, so this file is
too. The statement of Tag 09LR has independent universes for `R`, for `A`, for `B` and for the
modules; the narrowing comes down the chain from `TensorDGFunctorData` and is not decided here.

## References

* [Stacks Project, Tag 09LR](https://stacks.math.columbia.edu/tag/09LR)
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated

namespace DifferentialGraded.Bimodule

universe u

variable {R : Type u} [CommRing R]
variable {A B : DifferentialGradedAlgebra.{u, u} R}

open DifferentialGradedModule

/-! ### Extensionality for homomorphisms out of a relative tensor product -/

/-- The value `M ⊗_A N` of the tensor functor, with its type read as a right differential graded
`B`-module rather than as an object of the differential graded category. The two are the same by
unfolding, but only this spelling lets the category notation `⟶` resolve. -/
noncomputable abbrev tensorObj (N : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A) :
    DifferentialGradedModule.{u, u, u} B :=
  (tensorDGFunctor N).functor.obj M

/-- The universal pure tensors into `M ⊗_A N`. -/
noncomputable abbrev tensorPure (N : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A) :
    BalancedBilinearMap M N (tensorObj N M) :=
  (tensorDGFunctor N).pure M

/-- A balanced bilinear map composed with a homomorphism of its target. -/
noncomputable def BalancedBilinearMap.postcomp {M : DifferentialGradedModule.{u, u, u} A}
    {N : Bimodule A B} {P Q : DifferentialGradedModule.{u, u, u} B}
    (t : BalancedBilinearMap M N P) (g : P ⟶ Q) : BalancedBilinearMap M N Q where
  toLinearMap := t.toLinearMap.compr₂ g.toFun
  map_grading p q x y := g.map_grading _ _ (t.map_grading p q x y)
  map_d p x y := by
    have hg (z : P.M) : g.toFun (P.d z) = Q.d (g.toFun z) := LinearMap.congr_fun g.map_d z
    change Q.d (g.toFun (t.toLinearMap x y)) =
      g.toFun (t.toLinearMap (M.d x) y) + (p.negOnePow : ℤ) • g.toFun (t.toLinearMap x _)
    rw [← hg, t.map_d p x y, map_add, map_zsmul]
  balance p q n x y a := congrArg g.toFun (t.balance p q n x y a)
  map_right x y b := by
    change g.toFun (t.toLinearMap x (MulOpposite.op b • y)) =
      MulOpposite.op b • g.toFun (t.toLinearMap x y)
    rw [t.map_right x y b, g.map_smul]

/-- **Extensionality.** Two homomorphisms out of `M ⊗_A N` that agree on the pure tensors are
equal: both are the unique lift of the balanced bilinear map obtained by composing the universal
pure tensors with either of them. -/
theorem tensorObj_hom_ext (N : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A)
    {P : DifferentialGradedModule.{u, u, u} B}
    (g h : tensorObj N M ⟶ P)
    (H : ∀ (x : M.M) (y : N.rightModule.M),
      g.toFun ((tensorPure N M).toLinearMap x y) =
        h.toFun ((tensorPure N M).toLinearMap x y)) :
    g = h := by
  obtain ⟨_, _, huniq⟩ :=
    (tensorDGFunctor N).universal M P ((tensorPure N M).postcomp g)
  exact (huniq g fun _ _ => rfl).trans (huniq h fun x y => (H x y).symm).symm

/-- Equal homomorphisms of differential graded modules have equal underlying functions. -/
private theorem hom_toFun_congr {C : DifferentialGradedAlgebra.{u, u} R}
    {P Q : DifferentialGradedModule.{u, u, u} C} {g h : P ⟶ Q} (e : g = h) (x : P.M) :
    g.toFun x = h.toFun x :=
  e ▸ rfl

/-- The ordinary tensor functor on a homomorphism, evaluated at a pure tensor. -/
theorem tensorCompFunctor_map_pure (N : Bimodule A B)
    {M P : DifferentialGradedModule.{u, u, u} A} (g : M ⟶ P) (x : M.M) (y : N.rightModule.M) :
    ((tensorCompFunctor N).map g).toFun ((tensorPure N M).toLinearMap x y) =
      (tensorPure N P).toLinearMap (g.toFun x) y :=
  (tensorDGFunctor N).map_pure (cocycleOfHom A g).1 x y

/-! ### The tensor functor commutes with the shift -/

/-- The comparison `M[k] ⊗_A N ⟶ (M ⊗_A N)[k]`, the inverse of the sign-free isomorphism of
Tag 0FQN. -/
noncomputable def tensorShiftBack (N : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A)
    (k : ℤ) :
    tensorObj N (shift M k) ⟶ shift (tensorObj N M) k :=
  (tensorShiftIso N M k).1.inv

/-- The comparison `M[k] ⊗_A N ⟶ (M ⊗_A N)[k]` is the identity on pure tensors. -/
theorem tensorShiftBack_pure (N : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A)
    (k : ℤ) (x : M.M) (y : N.rightModule.M) :
    (tensorShiftBack N M k).toFun
        ((tensorPure N (shift M k)).toLinearMap x y) =
      (tensorPure N M).toLinearMap x y := by
  rw [← (tensorShiftIso N M k).2 x y]
  exact hom_toFun_congr (tensorShiftIso N M k).1.hom_inv_id _

/-- The naturality square of the comparison of Tag 0FQN, with both sides written as
homomorphisms out of `M[k] ⊗_A N`. -/
theorem tensorShiftBack_naturality (N : Bimodule A B)
    {M P : DifferentialGradedModule.{u, u, u} A} (g : M ⟶ P) (k : ℤ) :
    ((tensorCompFunctor N).map (shiftMap g k) ≫ tensorShiftBack N P k :
      tensorObj N (shift M k) ⟶ shift (tensorObj N P) k) =
      tensorShiftBack N M k ≫ shiftMap ((tensorCompFunctor N).map g) k := by
  refine tensorObj_hom_ext N (shift M k) _ _ fun x y => ?_
  change (tensorShiftBack N P k).toFun
      (((tensorCompFunctor N).map (shiftMap g k)).toFun
        ((tensorPure N (shift M k)).toLinearMap x y)) =
    ((tensorCompFunctor N).map g).toFun
      ((tensorShiftBack N M k).toFun ((tensorPure N (shift M k)).toLinearMap x y))
  rw [tensorCompFunctor_map_pure, tensorShiftBack_pure, tensorShiftBack_pure,
    tensorCompFunctor_map_pure]
  rfl

/-- Tensoring with `N` commutes with the shift: the comparison is the one of Tag 0FQN. -/
noncomputable def tensorCompCommShiftIso (N : Bimodule A B) (k : ℤ) :
    CategoryTheory.shiftFunctor (DifferentialGradedModule.{u, u, u} A) k ⋙ tensorCompFunctor N ≅
      tensorCompFunctor N ⋙
        CategoryTheory.shiftFunctor (DifferentialGradedModule.{u, u, u} B) k :=
  NatIso.ofComponents (fun M => (tensorShiftIso N M k).1.symm)
    (fun g => tensorShiftBack_naturality N g k)

/-- The component at `M` of the shift isomorphism of the tensor functor is the comparison of
Tag 0FQN. -/
@[simp] theorem tensorCompCommShiftIso_hom_app (N : Bimodule A B) (k : ℤ)
    (M : DifferentialGradedModule.{u, u, u} A) :
    (tensorCompCommShiftIso N k).hom.app M = tensorShiftBack N M k := rfl

/-- The comparison for the shift by `0` agrees with the one built from
`CategoryTheory.shiftFunctorZero`: both are the identity on pure tensors. -/
theorem tensorShiftBack_zero (N : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A) :
    (tensorShiftBack N M 0 : tensorObj N (shift M 0) ⟶ shift (tensorObj N M) 0) =
      (tensorCompFunctor N).map
          ((CategoryTheory.shiftFunctorZero
            (DifferentialGradedModule.{u, u, u} A) ℤ).hom.app M) ≫
        (CategoryTheory.shiftFunctorZero
          (DifferentialGradedModule.{u, u, u} B) ℤ).inv.app (tensorObj N M) := by
  refine tensorObj_hom_ext N (shift M 0) _ _ fun x y => ?_
  have h : ((tensorCompFunctor N).map
        ((CategoryTheory.shiftFunctorZero
          (DifferentialGradedModule.{u, u, u} A) ℤ).hom.app M)).toFun
      ((tensorPure N (shift M 0)).toLinearMap x y) = (tensorPure N M).toLinearMap x y :=
    tensorCompFunctor_map_pure N _ x y
  exact (tensorShiftBack_pure N M 0 x y).trans h.symm

/-- The comparison for the shift by `a + b` is the composite of the comparisons for `a` and for
`b`: both are the identity on pure tensors. -/
theorem tensorShiftBack_add (N : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A)
    (a b : ℤ) :
    (tensorShiftBack N M (a + b) :
        tensorObj N (shift M (a + b)) ⟶ shift (tensorObj N M) (a + b)) =
      (tensorCompFunctor N).map
          ((CategoryTheory.shiftFunctorAdd
            (DifferentialGradedModule.{u, u, u} A) a b).hom.app M) ≫
        tensorShiftBack N (shift M a) b ≫
          shiftMap (tensorShiftBack N M a) b ≫
            (CategoryTheory.shiftFunctorAdd
              (DifferentialGradedModule.{u, u, u} B) a b).inv.app (tensorObj N M) := by
  refine tensorObj_hom_ext N (shift M (a + b)) _ _ fun x y => ?_
  have h : ((tensorCompFunctor N).map
        ((CategoryTheory.shiftFunctorAdd
          (DifferentialGradedModule.{u, u, u} A) a b).hom.app M)).toFun
      ((tensorPure N (shift M (a + b))).toLinearMap x y) =
      (tensorPure N (shift (shift M a) b)).toLinearMap x y :=
    tensorCompFunctor_map_pure N _ x y
  have h' : (tensorShiftBack N M a).toFun
      ((tensorShiftBack N (shift M a) b).toFun
        ((tensorPure N (shift (shift M a) b)).toLinearMap x y)) =
      (tensorPure N M).toLinearMap x y := by
    rw [tensorShiftBack_pure, tensorShiftBack_pure]
  exact (tensorShiftBack_pure N M (a + b) x y).trans
    (h'.symm.trans (congrArg
      (fun z : (tensorObj N (shift (shift M a) b)).M =>
        (tensorShiftBack N M a).toFun ((tensorShiftBack N (shift M a) b).toFun z)) h.symm))

/-- The ordinary tensor functor, as a functor commuting with the shift by `ℤ`, with the shift
isomorphism `tensorCompCommShiftIso`.

Deliberately not an instance. `DifferentialGraded.Bimodule.tensorCompFunctorCommShift'`
(`library/Preliminaries/DifferentialGradedAlgebra/Module/BimoduleTensorTriangulated.lean`) is a
`CommShift ℤ` on the same functor built instead from `tensorCompCommShiftIso'`, and 54 modules
have both files in their import closure. `CommShift` carries data, so two instances there would
leave which shift isomorphism a proof sees to the order of instance resolution. The two
isomorphisms are expected to agree, but that is unproved, so the one declared downstream is the
instance and this one is available by name for the proofs of this file. -/
@[instance_reducible]
noncomputable def tensorCompFunctorCommShift (N : Bimodule A B) :
    (tensorCompFunctor N).CommShift ℤ where
  commShiftIso := tensorCompCommShiftIso N
  commShiftIso_zero := by
    ext M
    rw [tensorCompCommShiftIso_hom_app, Functor.CommShift.isoZero_hom_app]
    exact tensorShiftBack_zero N M
  commShiftIso_add a b := by
    ext M
    rw [tensorCompCommShiftIso_hom_app, Functor.CommShift.isoAdd_hom_app,
      tensorCompCommShiftIso_hom_app, tensorCompCommShiftIso_hom_app]
    exact tensorShiftBack_add N M a b

-- an instance in this file only: see the docstring above for why it is not a global one
attribute [local instance] tensorCompFunctorCommShift

/-- The shift isomorphism of the tensor functor, for the local `CommShift` instance of this file,
is `tensorCompCommShiftIso`. -/
@[simp] theorem commShiftIso_tensorCompFunctor (N : Bimodule A B) (k : ℤ) :
    Functor.commShiftIso (tensorCompFunctor N) k = tensorCompCommShiftIso N k := rfl

end DifferentialGraded.Bimodule
