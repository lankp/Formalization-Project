/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/DifferentialGraded/RepresentableFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.DifferentialGraded.Representable
public import Preliminaries.DifferentialGradedAlgebra.Module.DGCategory

/-!
# The functor `Hom(x, -)`

Let `A` be a differential graded category over a commutative ring `R` and let `x` be an object of
`A`. The modules `Hom(x, y)` form a functor of differential graded categories from `A` to the right
differential graded modules over the endomorphism algebra of `x`. It maps `f : y ⟶ z` to
`g ↦ f ∘ g`.

## Main definitions

* `DGCategory.repPostcompHomogeneousMap`: the homogeneous map `Hom(x, y) → Hom(x, z)` of a
  homogeneous morphism
* `DGCategory.representableDGFunctor`: the functor `Hom(x, -)`

## References

* [Stacks Project, Tag 09LE](https://stacks.math.columbia.edu/tag/09LE)
-/

@[expose] public section

open CategoryTheory

namespace DGCategory

universe w v u

variable {R : Type u} [CommRing R] (A : DGCategory.{w, v, u} R) (x : A.Obj)

/-! ### Postcomposition -/

/-- Postcomposition with a fixed homogeneous morphism `f : y ⟶ z`, on degree-`n` morphisms out of
`x`. -/
def repPostcompComponent {y z : A.Obj} {m : ℤ} (f : A.Hom y z m) (n : ℤ) :
    A.Hom x y n →ₗ[R] A.Hom x z (m + n) where
  toFun g := A.comp rfl f g
  map_add' g h := A.comp_add_right rfl f g h
  map_smul' r g := A.comp_smul_right rfl r f g

/-- Postcomposition with a fixed homogeneous morphism `f : y ⟶ z`, on all of `Hom(x, -)`. -/
def repPostcomp {y z : A.Obj} {m : ℤ} (f : A.Hom y z m) : repTotal A x y →ₗ[R] repTotal A x z :=
  DirectSum.toModule R ℤ (repTotal A x z) fun n ↦
    (DirectSum.lof R ℤ (Hom A x z) (m + n)).comp (repPostcompComponent A x f n)

/-- Postcomposition with `f` sends the summand of `g` to the summand of `f ∘ g`. -/
@[simp]
theorem repPostcomp_of {y z : A.Obj} {m n : ℤ} (f : A.Hom y z m) (g : A.Hom x y n) :
    repPostcomp A x f (DirectSum.of (Hom A x y) n g) =
      DirectSum.of (Hom A x z) (m + n) (A.comp rfl f g) := by
  rw [← DirectSum.lof_eq_of R ℤ (Hom A x y) n g]
  simp only [repPostcomp, DirectSum.toModule_lof, LinearMap.comp_apply, repPostcompComponent]
  exact DirectSum.lof_eq_of R ℤ (Hom A x z) (m + n) (A.comp rfl f g)

/-- Associativity of composition `f ∘ (g ∘ a) = (f ∘ g) ∘ a`, as an equality of elements of the
direct sum `Hom(x, z)`. -/
theorem repOf_comp_assoc {y z : A.Obj} {m n i : ℤ}
    (f : A.Hom y z m) (g : A.Hom x y n) (a : A.Hom x x i) :
    DirectSum.of (Hom A x z) (m + (n + i)) (A.comp rfl f (A.comp rfl g a)) =
      DirectSum.of (Hom A x z) ((m + n) + i) (A.comp rfl (A.comp rfl f g) a) := by
  have hdeg : m + (n + i) = (m + n) + i := by lia
  have hleft : A.comp rfl f (A.comp rfl g a) ≍ A.comp hdeg f (A.comp rfl g a) :=
    comp_heq hdeg f (A.comp rfl g a)
  have hassoc : A.comp hdeg f (A.comp rfl g a) =
      A.comp (show (m + n) + i = (m + n) + i from rfl) (A.comp rfl f g) a :=
    A.assoc rfl hdeg rfl rfl f g a
  exact DirectSum.of_eq_of_heq hdeg (hleft.trans (heq_of_eq hassoc))

/-- Postcomposition commutes with the right action of `End(x)`. -/
theorem repPostcomp_repActionLinear {y z : A.Obj} {m : ℤ} (f : A.Hom y z m)
    (a : endTotal A x) (b : repTotal A x y) :
    repPostcomp A x f (repActionLinear A x y a b) =
      repActionLinear A x z a (repPostcomp A x f b) := by
  classical
  induction a using DirectSum.induction_on with
  | zero => simp [repActionLinear]
  | add a₁ a₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | of i g =>
    induction b using DirectSum.induction_on with
    | zero => simp [repActionLinear]
    | add b₁ b₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂]
    | of n h =>
      rw [repActionLinear_of, repPostcomp_of, repPostcomp_of, repActionLinear_of]
      exact repOf_comp_assoc A x f h g

/-! ### Postcomposition as a homogeneous morphism of differential graded modules -/

/-- Postcomposition with a degree-`m` morphism `f : y ⟶ z`, as a degree-`m` homogeneous morphism
`Hom(x, y) ⟶ Hom(x, z)` of differential graded `End(x)`-modules. -/
noncomputable def repPostcompHomogeneousMap {y z : A.Obj} {m : ℤ} (f : A.Hom y z m) :
    (DifferentialGradedModule.dgCategory (endAlgebra A x)).Hom
      (representableModule A x y) (representableModule A x z) m := by
  classical
  refine ⟨repPostcomp A x f, ?_, fun a b ↦ repPostcomp_repActionLinear A x f a b⟩
  rintro n b ⟨b, rfl⟩
  rw [DirectSum.lof_eq_of R ℤ (Hom A x y) n b, repPostcomp_of]
  refine ⟨(show m + n = n + m by lia) ▸ A.comp rfl f b, ?_⟩
  rw [DirectSum.lof_eq_of]
  exact DirectSum.of_eq_of_heq (show n + m = m + n by lia)
    (eqRec_heq (show m + n = n + m by lia) (A.comp rfl f b))

/-! ### The representable functor of differential graded categories -/

private theorem repPostcomp_add {y z : A.Obj} {n : ℤ} (f g : A.Hom y z n) :
    repPostcomp A x (f + g) = repPostcomp A x f + repPostcomp A x g := by
  refine DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun b ↦ ?_
  simp [DirectSum.lof_eq_of, A.comp_add_left]

private theorem repPostcomp_smul {y z : A.Obj} {n : ℤ} (r : R) (f : A.Hom y z n) :
    repPostcomp A x (r • f) = r • repPostcomp A x f := by
  refine DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun b ↦ ?_
  simp [DirectSum.lof_eq_of, A.comp_smul_left, DirectSum.of_smul]

/-- The Leibniz rule: postcomposition with `d f` is the graded commutator of postcomposition with
`f` and the differentials. -/
private theorem repPostcomp_d {y z : A.Obj} {n : ℤ} (f : A.Hom y z n) :
    repPostcomp A x (A.d f) = repDifferential A x z ∘ₗ repPostcomp A x f -
      DifferentialGraded.gradedSign R n • repPostcomp A x f ∘ₗ repDifferential A x y := by
  refine DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun b ↦ ?_
  have h₁ : (n + 1) + i = (n + i) + 1 := by lia
  have h₂ : n + (i + 1) = (n + i) + 1 := by lia
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    DirectSum.lof_eq_of, repDifferential_of, repPostcomp_of]
  rw [repOf_comp_degree A x rfl h₂ h₂ f (A.d b), repOf_comp_degree A x rfl h₁ h₁ (A.d f) b,
    ← DirectSum.of_sub_smul, DifferentialGraded.gradedSign, A.leibniz rfl f b,
    add_sub_cancel_right]

private theorem repPostcomp_comp {y z t : A.Obj} {m n k : ℤ} (h : m + n = k) (f : A.Hom z t m)
    (g : A.Hom y z n) :
    repPostcomp A x (A.comp h f g) = repPostcomp A x f ∘ₗ repPostcomp A x g := by
  refine DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun b ↦ ?_
  have hdeg : m + (n + i) = k + i := by lia
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, repPostcomp_of]
  exact (DirectSum.of_eq_of_heq hdeg
    ((comp_heq hdeg f _).trans (heq_of_eq (A.assoc rfl hdeg h rfl f g b)))).symm

private theorem repPostcomp_id (y : A.Obj) : repPostcomp A x (A.id y) = LinearMap.id := by
  refine DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun b ↦ ?_
  rw [LinearMap.comp_apply, DirectSum.lof_eq_of, repPostcomp_of]
  exact DirectSum.of_eq_of_heq (zero_add n)
    ((comp_heq (zero_add n) (A.id y) b).trans (heq_of_eq (A.id_comp b)))

/-- The representable functor of differential graded categories `Hom(x, -)`, from `A` to the
differential graded category of right differential graded modules over the endomorphism algebra
of `x`. -/
noncomputable def representableDGFunctor :
    DGCategory.DGFunctor A (DifferentialGradedModule.dgCategory (endAlgebra A x)) where
  obj := representableModule A x
  map f := repPostcompHomogeneousMap A x f
  map_add f g := Subtype.ext (by exact repPostcomp_add A x f g)
  map_smul r f := Subtype.ext (by exact repPostcomp_smul A x r f)
  map_d f := Subtype.ext (by exact repPostcomp_d A x f)
  map_comp h f g := Subtype.ext (by exact repPostcomp_comp A x h f g)
  map_id y := Subtype.ext (by exact repPostcomp_id A x y)

/-- The representable functor sends `y` to `Hom(x, y)`. -/
@[simp] theorem representableDGFunctor_obj (y : A.Obj) :
    (representableDGFunctor A x).obj y = representableModule A x y := rfl

/-- The representable functor sends a homogeneous morphism to postcomposition with it. -/
@[simp] theorem representableDGFunctor_map {y z : A.Obj} {m : ℤ} (f : A.Hom y z m) :
    (representableDGFunctor A x).map f = repPostcompHomogeneousMap A x f := rfl

/-- On underlying linear maps, the representable functor is postcomposition. -/
@[simp] theorem representableDGFunctor_map_val {y z : A.Obj} {m : ℤ} (f : A.Hom y z m) :
    ((representableDGFunctor A x).map f).1 = repPostcomp A x f := rfl

end DGCategory
