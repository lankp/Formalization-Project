/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/DifferentialGraded/HomRepresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.DifferentialGraded.RepresentableFunctor
public import Preliminaries.DifferentialGradedAlgebra.Module.DGCategoryComp
public import Preliminaries.DifferentialGradedAlgebra.Module.DGCategoryHomotopyCategory

/-!
# The representable differential graded module functor

Let `A` be a differential graded category over a commutative ring `R` and let `x` be an object of
`A`. The endomorphisms of `x` form a differential graded `R`-algebra `End(x)`, composition makes
every `Hom(x, y)` a right differential graded `End(x)`-module, and `y ↦ Hom(x, y)` is a functor of
differential graded categories. It therefore induces ordinary functors on closed degree-zero
morphisms and on homotopy classes, with values in the differential graded `End(x)`-modules and in
their homotopy category.

## Main definitions

* `DGCategory.HomRepresentation`: all of this data, together with the identifications that pin it
  down: degreewise linear equivalences of the algebra and of the modules with the original Hom
  groups, under which the multiplication, the right action and the functorial map are
  composition.
* `DGCategory.homRepresentation`: the construction of this data for any `A` and `x`.

## References

* [Stacks Project, Tag 09LE](https://stacks.math.columbia.edu/tag/09LE)
-/

@[expose] public section

open CategoryTheory

namespace DGCategory

universe w v u

variable {R : Type u} [CommRing R] (A : DGCategory.{w, v, u} R) (x : A.Obj)

/-- The canonical representable differential graded module functor `Hom(x, -)`, together with the
identifications that specify its endomorphism algebra and its action on objects and homogeneous
morphisms. -/
structure HomRepresentation where
  /-- The endomorphism differential graded algebra of `x`. -/
  algebra : DifferentialGradedAlgebra.{u, w} R
  /-- The functor of differential graded categories `Hom(x, -)`. -/
  functor : DGCategory.DGFunctor A (DifferentialGradedModule.dgCategory.{u, w, w} algebra)
  /-- The degree-`n` part of the algebra is the degree-`n` endomorphisms of `x`. -/
  algebraHom : ∀ n : ℤ, algebra.grading n ≃ₗ[R] A.Hom x x n
  /-- The degree-`n` part of `Hom(x, y)` is the degree-`n` morphisms `x ⟶ y`. -/
  moduleHom : ∀ (y : A.Obj) (n : ℤ), (functor.obj y).grading n ≃ₗ[R] A.Hom x y n
  /-- The differential of the algebra is the differential of `A`. -/
  algebra_d : ∀ (n : ℤ) (a : algebra.grading n),
    algebraHom (n + 1) ⟨algebra.d a, algebra.d_mem n a a.property⟩ = A.d (algebraHom n a)
  /-- The differential of each module is the differential of `A`. -/
  module_d : ∀ (y : A.Obj) (n : ℤ) (a : (functor.obj y).grading n),
    moduleHom y (n + 1) ⟨(functor.obj y).d a, (functor.obj y).d_mem n a a.property⟩ =
      A.d (moduleHom y n a)
  /-- Multiplication in the algebra is composition in `A`. -/
  algebra_mul : ∀ (m n k : ℤ) (h : m + n = k)
      (a : algebra.grading m) (b : algebra.grading n),
    ∃ c : algebra.grading k,
      (c.1 = (a.1 * b.1)) ∧ (algebraHom k c = A.comp h (algebraHom m a) (algebraHom n b))
  /-- The unit of the algebra is the identity of `x`. -/
  algebra_one : ∃ e : algebra.grading 0, (e.1 = 1) ∧ (algebraHom 0 e = A.id x)
  /-- The right action on each module is composition in `A`. -/
  module_action : ∀ (y : A.Obj) (m n k : ℤ) (h : m + n = k)
      (a : (functor.obj y).grading m) (b : algebra.grading n),
    ∃ c : (functor.obj y).grading k,
      (c.1 = MulOpposite.op (b.1) • a.1) ∧
        (moduleHom y k c = A.comp h (moduleHom y m a) (algebraHom n b))
  /-- The functorial map is composition in `A`. -/
  map_comp : ∀ (y z : A.Obj) (m n k : ℤ) (h : m + n = k)
      (f : A.Hom y z m) (a : (functor.obj y).grading n),
    ∃ c : (functor.obj z).grading k,
      (c.1 = (functor.map f).1 a.1) ∧ (moduleHom z k c = A.comp h f (moduleHom y n a))
  /-- The induced functor on closed degree-zero morphisms. -/
  complexesFunctor : A.Comp ⥤ DifferentialGradedModule.{u, w, w} algebra
  /-- The induced functor on closed degree-zero morphisms is the canonical one. -/
  complexesFunctor_eq : complexesFunctor =
    functor.onComp ⋙ (DifferentialGradedModule.dgCategoryCompEquivalence algebra).1.functor
  /-- The induced functor on homotopy classes. -/
  homotopyFunctor : A.K ⥤ DifferentialGradedModule.HomotopyCategory.{u, w, w} algebra
  /-- The induced functor on homotopy classes is the canonical one. -/
  homotopyFunctor_eq : homotopyFunctor =
    functor.onK ⋙ (DifferentialGradedModule.homotopyCategoryEquivalence algebra).inverse

/-- The element of degree `n` of a direct sum is that of its component. -/
private theorem of_rangeGradingEquiv {V : ℤ → Type w} [∀ i, AddCommGroup (V i)]
    [∀ i, Module R (V i)] (n : ℤ) (a : DirectSum.rangeGrading R V n) :
    DirectSum.of V n (DirectSum.rangeGradingEquiv R V n a) = a.1 := by
  obtain ⟨f, hf⟩ := (DirectSum.mem_rangeGrading R V n a.1).mp a.2
  rw [hf, DirectSum.rangeGradingEquiv_eq_of_coe_eq R V a f hf]

/-- An element of `V n` is the component of an element of degree `n` of the direct sum. -/
private theorem exists_rangeGradingEquiv_eq {V : ℤ → Type w} [∀ i, AddCommGroup (V i)]
    [∀ i, Module R (V i)] (n : ℤ) {z : DirectSum ℤ V} (f : V n) (hz : z = DirectSum.of V n f) :
    ∃ c : DirectSum.rangeGrading R V n, c.1 = z ∧ DirectSum.rangeGradingEquiv R V n c = f :=
  ⟨(DirectSum.rangeGradingEquiv R V n).symm f, by
    rw [← of_rangeGradingEquiv, LinearEquiv.apply_symm_apply, hz],
    LinearEquiv.apply_symm_apply _ f⟩

/-- A composite in degree `k = m + n`, as an element of the direct sum. -/
private theorem of_comp_eq {y z : A.Obj} {m n k : ℤ} (h : m + n = k) (f : A.Hom y z m)
    (g : A.Hom x y n) :
    DirectSum.of (Hom A x z) (m + n) (A.comp rfl f g) =
      DirectSum.of (Hom A x z) k (A.comp h f g) :=
  DirectSum.of_eq_of_heq h (comp_heq h f g)

/-- The endomorphism differential graded algebra and representable differential graded functor
`Hom(x, -)` of an object `x` of a differential graded category, with the induced functors on the
category of complexes and on the homotopy category. -/
@[stacks 09LE]
noncomputable def homRepresentation : HomRepresentation A x where
  algebra := endAlgebra A x
  functor := representableDGFunctor A x
  algebraHom n := DirectSum.rangeGradingEquiv R (endFamily A x) n
  moduleHom y n := DirectSum.rangeGradingEquiv R (Hom A x y) n
  algebra_d n a := DirectSum.rangeGradingEquiv_eq_of_coe_eq R (endFamily A x) _ _ (by
    exact (congrArg (endDifferential A x) (of_rangeGradingEquiv n a).symm).trans
      (endDifferential_of A x n _))
  module_d y n a := DirectSum.rangeGradingEquiv_eq_of_coe_eq R (Hom A x y) _ _ (by
    exact (congrArg (repDifferential A x y) (of_rangeGradingEquiv n a).symm).trans
      (repDifferential_of A x y n _))
  algebra_mul m n k h a b := by
    refine exists_rangeGradingEquiv_eq k _ ?_
    rw [← of_rangeGradingEquiv m a, ← of_rangeGradingEquiv n b]
    exact (endTotal_of_mul_of A x _ _).trans (of_comp_eq A x h _ _)
  algebra_one := by exact exists_rangeGradingEquiv_eq 0 _ (endTotal_one_eq A x)
  module_action y m n k h a b := by
    refine exists_rangeGradingEquiv_eq k _ ?_
    rw [← of_rangeGradingEquiv m a, ← of_rangeGradingEquiv n b]
    exact (repActionLinear_of A x n m _ _).trans (of_comp_eq A x h _ _)
  map_comp y z m n k h f a := by
    refine exists_rangeGradingEquiv_eq k _ ?_
    rw [← of_rangeGradingEquiv n a]
    exact (repPostcomp_of A x f _).trans (of_comp_eq A x h _ _)
  complexesFunctor := (representableDGFunctor A x).onComp ⋙
    (DifferentialGradedModule.dgCategoryCompEquivalence (endAlgebra A x)).1.functor
  complexesFunctor_eq := rfl
  homotopyFunctor := (representableDGFunctor A x).onK ⋙
    (DifferentialGradedModule.homotopyCategoryEquivalence (endAlgebra A x)).inverse
  homotopyFunctor_eq := rfl

end DGCategory
