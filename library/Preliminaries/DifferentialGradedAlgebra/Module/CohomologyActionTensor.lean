/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/CohomologyActionTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorUnit
public import Preliminaries.DifferentialGradedAlgebra.Module.CohomologyEndomorphism
public import Preliminaries.DifferentialGradedAlgebra.Module.RegularModuleRepresents

/-!
# Tensoring the action of a cocycle with a bimodule

Let `(A, d)` and `(B, d)` be differential graded algebras and `N` a differential graded
`(A, B)`-bimodule. A cocycle `a` of `A` of degree `k` acts by left multiplication on the regular
module, `A ⟶ A[k]`, and on the bimodule, `N ⟶ N[k]`. Under `A ⊗_A N ≅ N` the second map is the first
tensored with `N`. Hence `- ⊗_A^𝐋 N` carries the map $$H^k(A) \longrightarrow
\operatorname{Hom}_{D(A, d)}(A, A[k])$$ to the map $$H^k(A) \longrightarrow \operatorname{Hom}_{D(B,
d)}(N, N[k]).$$ The first is bijective. So the second is bijective if and only if `- ⊗_A^𝐋 N` is
bijective on the morphisms from `A` to `A[k]`. If this holds for all `k` and `N` is compact, then
`- ⊗_A^𝐋 N` is fully faithful (`DifferentialGraded.Bimodule.derivedTensorFunctorFullyFaithful`).

## Main definitions

* `DifferentialGraded.Bimodule.derivedTensorIsoOfLeftOrthogonal`: the isomorphism
  `M ⊗_A^𝐋 N ≅ M ⊗_A N` for `M` left orthogonal to the acyclic modules

## Main results

* `DifferentialGraded.Bimodule.tensorCompFunctor_map_regularCocycleHom`: tensoring left
  multiplication by `a` with `N`
* `DifferentialGraded.Bimodule.derivedTensorFunctor_map_cohomologyToDerivedCategory`: the same in
  `D(B, d)`
* `DifferentialGraded.Bimodule.bijective_cohomologyEndomorphismComparison_iff_shift`: the criterion
  for the second map to be bijective

## References

* [Stacks Project, Tag 09R9](https://stacks.math.columbia.edu/tag/09R9)
* [Stacks Project, Tag 09LM](https://stacks.math.columbia.edu/tag/09LM)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGraded

open DifferentialGradedModule

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra R}

/-- The left action is associative: `(a b) x = a (b x)`. -/
theorem leftActionTotal_mul_apply (M : DifferentialGradedModule B)
    (L : A.LeftAction M.toCochainComplex) (a b : A.A) (x : M.M) :
    leftActionTotal A B M L (a * b) x =
      leftActionTotal A B M L a (leftActionTotal A B M L b x) :=
  congrArg (fun f : Module.End R M.M ↦ f x) (map_mul (leftActionAlgHom A B M L) a b)

namespace Bimodule

/-- Left multiplication by a homogeneous element of `A` on a bimodule is the left action of that
element. -/
theorem leftMultiplication_eq_leftActionTotal (N : Bimodule A B) (k : ℤ) (a : A.grading k)
    (x : N.rightModule.M) :
    (N.leftMultiplication k a).1 x =
      leftActionTotal A B N.rightModule N.leftAction.1 (a : A.A) x := by
  induction x using DirectSum.Decomposition.inductionOn N.rightModule.grading with
  | zero => simp
  | @homogeneous p x =>
    rw [leftMultiplication_apply, leftActionTotal_apply A B N.rightModule N.leftAction.1 k a,
      totalizeCochain_apply B N.rightModule k p (N.leftAction.1.action k a) x]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Let `a` be a cocycle of `A` of degree `k`. Under the isomorphisms `A ⊗_A N ≅ N` and
`A[k] ⊗_A N ≅ N[k]`, the homomorphism `A ⊗_A N ⟶ A[k] ⊗_A N` induced by left multiplication with `a`
is the action of `a` on `N`. -/
theorem tensorCompFunctor_map_regularCocycleHom (N : Bimodule A B) (k : ℤ) (a : A.Cocycle k) :
    (tensorCompFunctor N).map (regularCocycleHom A k a) ≫ (tensorShiftRegularIso N k).hom =
      (tensorRegularIso N).hom ≫ N.cocycleAction k a := by
  refine tensorObj_hom_ext N (regularModule A) _ _ fun x y ↦ ?_
  have h : (tensorShiftRegularIso N k).hom.toFun
        (((tensorCompFunctor N).map (regularCocycleHom A k a)).toFun
          (((tensorDGFunctor N).pure (regularModule A)).toLinearMap x y)) =
      (N.cocycleAction k a).toFun ((tensorRegularIso N).hom.toFun
        (((tensorDGFunctor N).pure (regularModule A)).toLinearMap x y)) := by
    rw [tensorCompFunctor_map_pure, tensorShiftRegularIso_hom_pure, tensorRegularIso_hom_pure N,
      regularCocycleHom_toFun, cocycleAction_toFun, regularHomogeneousMul_val_apply,
      leftMultiplication_eq_leftActionTotal, leftActionTotal_mul_apply]
  exact h

/-- The isomorphism `M ⊗_A^𝐋 N ≅ P` for a module `M` left orthogonal to the acyclic modules and an
isomorphism `M ⊗_A N ≅ P` of differential graded modules. -/
def derivedTensorIsoOfLeftOrthogonal (N : Bimodule A B) (M : DifferentialGradedModule A)
    (hM : (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj M))
    {P : DifferentialGradedModule B} (e : (tensorCompFunctor N).obj M ≅ P) :
    (derivedTensorFunctor N).obj ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).obj M) ≅
      (toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q).obj P :=
  haveI := isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal N
    ((toHomotopyCategory A).obj M) hM
  asIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj M)) ≪≫
    (quasiIsomorphisms B).Q.mapIso
      ((Iso.app (tensorCompFunctorQuotientIso N) M).symm ≪≫ (toHomotopyCategory B).mapIso e)

/-- The isomorphism `derivedTensorIsoOfLeftOrthogonal` is the canonical map `M ⊗_A^𝐋 N → M ⊗_A N`
followed by the given isomorphism. -/
theorem derivedTensorIsoOfLeftOrthogonal_hom (N : Bimodule A B) (M : DifferentialGradedModule A)
    (hM : (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj M))
    {P : DifferentialGradedModule B} (e : (tensorCompFunctor N).obj M ≅ P) :
    (derivedTensorIsoOfLeftOrthogonal N M hM e).hom =
      (derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj M) ≫
        (quasiIsomorphisms B).Q.map ((tensorCompFunctorQuotientIso N).inv.app M ≫
          (toHomotopyCategory B).map e.hom) :=
  rfl

/-- Let `φ : M ⟶ M'` be a homomorphism of modules left orthogonal to the acyclic modules, let
`M ⊗_A N ≅ P` and `M' ⊗_A N ≅ P'`, and let `ψ : P ⟶ P'` correspond to `φ ⊗ N`. Then `φ ⊗^𝐋 N`
corresponds to `ψ`. -/
theorem derivedTensorIsoOfLeftOrthogonal_hom_naturality (N : Bimodule A B)
    {M M' : DifferentialGradedModule A} (φ : M ⟶ M')
    (hM : (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj M))
    (hM' : (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj M'))
    {P P' : DifferentialGradedModule B} (e : (tensorCompFunctor N).obj M ≅ P)
    (e' : (tensorCompFunctor N).obj M' ≅ P') (ψ : P ⟶ P')
    (hψ : (tensorCompFunctor N).map φ ≫ e'.hom = e.hom ≫ ψ) :
    (derivedTensorFunctor N).map ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).map φ) ≫
        (derivedTensorIsoOfLeftOrthogonal N M' hM' e').hom =
      (derivedTensorIsoOfLeftOrthogonal N M hM e).hom ≫
        (toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q).map ψ := by
  have hcounit : (derivedTensorFunctor N).map
          ((quasiIsomorphisms A).Q.map ((toHomotopyCategory A).map φ)) ≫
        (derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj M') =
      (derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj M) ≫
        (quasiIsomorphisms B).Q.map
          ((tensorHomotopyFunctor N).map ((toHomotopyCategory A).map φ)) :=
    (derivedTensorFunctorCounit N).naturality ((toHomotopyCategory A).map φ)
  have hquot : (tensorHomotopyFunctor N).map ((toHomotopyCategory A).map φ) ≫
        (tensorCompFunctorQuotientIso N).inv.app M' =
      (tensorCompFunctorQuotientIso N).inv.app M ≫
        (toHomotopyCategory B).map ((tensorCompFunctor N).map φ) :=
    (tensorCompFunctorQuotientIso N).inv.naturality φ
  have hmid : (tensorHomotopyFunctor N).map ((toHomotopyCategory A).map φ) ≫
        ((tensorCompFunctorQuotientIso N).inv.app M' ≫ (toHomotopyCategory B).map e'.hom) =
      (tensorCompFunctorQuotientIso N).inv.app M ≫
        ((toHomotopyCategory B).map e.hom ≫ (toHomotopyCategory B).map ψ) := by
    rw [← Category.assoc, hquot, Category.assoc, ← Functor.map_comp, hψ, Functor.map_comp]
  rw [derivedTensorIsoOfLeftOrthogonal_hom, derivedTensorIsoOfLeftOrthogonal_hom]
  simp only [Functor.comp_map]
  rw [← Category.assoc, hcounit, Category.assoc, ← Functor.map_comp, hmid]
  simp only [Functor.map_comp, Category.assoc]

/-- Let `a` be a cocycle of `A` of degree `k`. Under `A ⊗_A^𝐋 N ≅ N` and `A[k] ⊗_A^𝐋 N ≅ N[k]`, the
functor `- ⊗_A^𝐋 N` sends left multiplication by `a` on the regular module to the action of `a` on
`N`. -/
theorem derivedTensorFunctor_map_regularCocycleHom (N : Bimodule A B) (k : ℤ) (a : A.Cocycle k) :
    (derivedTensorFunctor N).map
          ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).map (regularCocycleHom A k a)) ≫
        (derivedTensorIsoOfLeftOrthogonal N ((regularModule A).shift k)
          (leftOrthogonal_acyclic_shift_regularModule A k)
          (tensorShiftRegularIso N k)).hom =
      (derivedTensorIsoOfLeftOrthogonal N (regularModule A)
          (leftOrthogonal_acyclic_toHomotopyCategory_regularModule A)
          (tensorRegularIso N)).hom ≫
        (toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q).map (N.cocycleAction k a) :=
  derivedTensorIsoOfLeftOrthogonal_hom_naturality N (regularCocycleHom A k a) _ _ _ _ _
    (tensorCompFunctor_map_regularCocycleHom N k a)

/-- The map `H^k(A) → Hom(A, A[k])` followed by `- ⊗_A^𝐋 N` is the map `H^k(A) → Hom(N, N[k])`, up
to the isomorphisms `A ⊗_A^𝐋 N ≅ N` and `A[k] ⊗_A^𝐋 N ≅ N[k]`. -/
theorem derivedTensorFunctor_map_cohomologyToDerivedCategory (N : Bimodule A B) (k : ℤ)
    (x : A.Cohomology k) :
    (derivedTensorFunctor N).map (cohomologyToDerivedCategory A k x) ≫
        (derivedTensorIsoOfLeftOrthogonal N ((regularModule A).shift k)
          (leftOrthogonal_acyclic_shift_regularModule A k)
          (tensorShiftRegularIso N k)).hom =
      (derivedTensorIsoOfLeftOrthogonal N (regularModule A)
          (leftOrthogonal_acyclic_toHomotopyCategory_regularModule A)
          (tensorRegularIso N)).hom ≫ N.cohomologyEndomorphismComparison k x := by
  induction x using Quotient.inductionOn with
  | h a => exact derivedTensorFunctor_map_regularCocycleHom N k a

/-- A map that is `g` composed with equivalences on both sides is bijective iff `g` is. -/
private theorem bijective_iff_of_eq_equiv_comp {α β γ δ : Type*} (f : α → δ) (g : β → γ)
    (e : γ ≃ δ) (e' : α ≃ β) (h : f = e ∘ g ∘ e') :
    Function.Bijective f ↔ Function.Bijective g := by
  rw [h, Equiv.comp_bijective, Equiv.bijective_comp]

/-- The map `H^k(A) → Hom(N, N[k])` in `D(B, d)` is bijective if and only if `- ⊗_A^𝐋 N` is
bijective on the morphisms from `A` to `A[k]`. -/
theorem bijective_cohomologyEndomorphismComparison_iff (N : Bimodule A B) (k : ℤ) :
    Function.Bijective (N.cohomologyEndomorphismComparison k) ↔
      Function.Bijective ((derivedTensorFunctor N).map :
        ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).obj (regularModule A) ⟶
            (toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).obj ((regularModule A).shift k)) →
          _) := by
  refine bijective_iff_of_eq_equiv_comp _ _
    (Iso.homCongr
        (derivedTensorIsoOfLeftOrthogonal N (regularModule A)
          (leftOrthogonal_acyclic_toHomotopyCategory_regularModule A) (tensorRegularIso N))
        (derivedTensorIsoOfLeftOrthogonal N ((regularModule A).shift k)
          (leftOrthogonal_acyclic_shift_regularModule A k)
          (tensorShiftRegularIso N k))) (cohomologyEquivDerivedHom A k) ?_
  funext x
  rw [Function.comp_apply, Function.comp_apply, Iso.homCongr_apply,
    cohomologyEquivDerivedHom_apply, derivedTensorFunctor_map_cohomologyToDerivedCategory,
    Iso.inv_hom_id_assoc]

/-- The same criterion with the shift of `D(A, d)`: the map `H^k(A) → Hom(N, N[k])` is bijective if
and only if `- ⊗_A^𝐋 N` is bijective on the morphisms from `A` to `A[k]`. -/
theorem bijective_cohomologyEndomorphismComparison_iff_shift (N : Bimodule A B) (k : ℤ) :
    Function.Bijective (N.cohomologyEndomorphismComparison k) ↔
      Function.Bijective ((derivedTensorFunctor N).map :
        ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).obj (regularModule A) ⟶
            ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).obj (regularModule A))⟦k⟧) →
          _) := by
  rw [bijective_cohomologyEndomorphismComparison_iff]
  refine (bijective_iff_of_eq_equiv_comp _ _
    (Iso.homCongr
      ((derivedTensorFunctor N).mapIso (Iso.refl
        ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).obj (regularModule A))))
      ((derivedTensorFunctor N).mapIso (regularShiftCompare A k)))
    (Iso.homCongr (Iso.refl ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).obj
      (regularModule A))) (regularShiftCompare A k)).symm ?_).symm
  funext f
  rw [Function.comp_apply, Function.comp_apply, ← Functor.map_homCongr, Equiv.apply_symm_apply]

end Bimodule

end DifferentialGraded

end
