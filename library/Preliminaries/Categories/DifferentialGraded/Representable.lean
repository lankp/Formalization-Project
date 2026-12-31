/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/DifferentialGraded/Representable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.DifferentialGraded.EndomorphismAlgebra
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The differential graded modules `Hom(x, y)`

Let `A` be a differential graded category over a commutative ring `R` and let `x` and `y` be objects
of `A`. The graded module `⨁ₙ Homⁿ(x, y)` is a right differential graded module over the
endomorphism algebra of `x`, on which an endomorphism acts by composition.

## Main definitions

* `DGCategory.representableModule`: the differential graded module `Hom(x, y)`
* `DGCategory.repTotal`: its underlying module
* `DGCategory.repActionLinear`: the action of the endomorphisms of `x`
* `DGCategory.repDifferential`: the differential

## Main results

* `DGCategory.repActionLinear_of`: the action on homogeneous elements is the composition
* `DGCategory.repDifferential_of`: the differential on homogeneous elements

## References

* [Stacks Project, Tag 09LE](https://stacks.math.columbia.edu/tag/09LE)
-/

@[expose] public section

open CategoryTheory

namespace DGCategory

universe w v u

variable {R : Type u} [CommRing R] (A : DGCategory.{w, v, u} R) (x : A.Obj)

/-- The underlying module of the representable differential graded module `Hom(x, y)`: the direct
sum of the homogeneous morphism modules. -/
abbrev repTotal (y : A.Obj) : Type w := DirectSum ℤ (Hom A x y)

/-- Composing two morphisms out of `x` and placing the result in two equal degrees gives the same
element of the direct sum. -/
theorem repOf_comp_degree {y z : A.Obj} {m n k k' : ℤ} (h : m + n = k) (h' : m + n = k')
    (e : k = k') (f : A.Hom y z m) (g : A.Hom x y n) :
    DirectSum.of (Hom A x z) k (A.comp h f g) =
      DirectSum.of (Hom A x z) k' (A.comp h' f g) :=
  DirectSum.of_eq_of_heq e (comp_heq e f g)

/-! ### The right action -/

/-- Precomposition with a fixed homogeneous endomorphism `a` of `x`, on degree-`n` morphisms out
of `x`. -/
def repRightMul {y : A.Obj} (i n : ℤ) (a : A.Hom x x i) :
    A.Hom x y n →ₗ[R] A.Hom x y (n + i) where
  toFun b := A.comp rfl b a
  map_add' b c := A.comp_add_left rfl b c a
  map_smul' r b := A.comp_smul_left rfl r b a

/-- The action of a fixed homogeneous endomorphism of `x` on all of `Hom(x, y)`. -/
def repActionComponent {y : A.Obj} (i : ℤ) (a : A.Hom x x i) :
    repTotal A x y →ₗ[R] repTotal A x y :=
  DirectSum.toModule R ℤ (repTotal A x y) fun n ↦
    (DirectSum.lof R ℤ (Hom A x y) (n + i)).comp (repRightMul A x (y := y) i n a)

/-- The right action of the endomorphisms of `x` on `Hom(x, y)`, as an `R`-linear map into the
endomorphisms of the direct sum. -/
noncomputable def repActionLinear (y : A.Obj) :
    endTotal A x →ₗ[R] (repTotal A x y →ₗ[R] repTotal A x y) :=
  DirectSum.toModule R ℤ _ fun i ↦
    { toFun := repActionComponent A x (y := y) i
      map_add' := by
        intro a b
        apply DirectSum.linearMap_ext
        intro n
        apply LinearMap.ext
        intro f
        simp only [LinearMap.comp_apply, repActionComponent, DirectSum.toModule_lof,
          repRightMul, LinearMap.add_apply]
        exact (congrArg (DirectSum.lof R ℤ (Hom A x y) (n + i))
            (A.comp_add_right rfl f a b)).trans
          (map_add (DirectSum.lof R ℤ (Hom A x y) (n + i)) _ _)
      map_smul' := by
        intro r a
        apply DirectSum.linearMap_ext
        intro n
        apply LinearMap.ext
        intro f
        simp only [LinearMap.comp_apply, repActionComponent, DirectSum.toModule_lof,
          repRightMul, LinearMap.smul_apply]
        exact (congrArg (DirectSum.lof R ℤ (Hom A x y) (n + i))
            (A.comp_smul_right rfl r f a)).trans
          (map_smul (DirectSum.lof R ℤ (Hom A x y) (n + i)) r _) }

/-- The action of a homogeneous endomorphism `a` of `x` of degree `i` on a homogeneous morphism
`b` of degree `n` out of `x` is the composite `b ∘ a`, placed in degree `n + i`. -/
@[simp]
theorem repActionLinear_of {y : A.Obj} (i n : ℤ) (a : A.Hom x x i) (b : A.Hom x y n) :
    repActionLinear A x y (DirectSum.of (endFamily A x) i a)
        (DirectSum.of (Hom A x y) n b) =
      DirectSum.of (Hom A x y) (n + i) (A.comp rfl b a) := by
  classical
  rw [← DirectSum.lof_eq_of R ℤ (endFamily A x) i a,
    ← DirectSum.lof_eq_of R ℤ (Hom A x y) n b]
  simp only [repActionLinear, DirectSum.toModule_lof]
  change DirectSum.toModule R ℤ (repTotal A x y) (fun j ↦
      (DirectSum.lof R ℤ (Hom A x y) (j + i)).comp (repRightMul A x (y := y) i j a))
      (DirectSum.lof R ℤ (Hom A x y) n b) = _
  rw [DirectSum.toModule_lof]
  exact DirectSum.lof_eq_of R ℤ (Hom A x y) (n + i) (A.comp rfl b a)

/-- The identity of `x` acts as the identity. -/
private theorem repActionLinear_one (y : A.Obj) :
    repActionLinear A x y (1 : endTotal A x) = LinearMap.id := by
  refine DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun b ↦ ?_
  rw [LinearMap.comp_apply, DirectSum.lof_eq_of, endTotal_one_eq, repActionLinear_of]
  exact DirectSum.of_eq_of_heq (add_zero n)
    ((comp_heq (h' := add_zero n) (add_zero n) b (A.id x)).trans (heq_of_eq (A.comp_id b)))

/-- A product acts as the composite of the actions, in the reverse order. -/
private theorem repActionLinear_mul (y : A.Obj) (a b : endTotal A x) :
    repActionLinear A x y (b * a) = repActionLinear A x y a ∘ₗ repActionLinear A x y b := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => rw [mul_add, map_add, map_add, h₁, h₂, LinearMap.add_comp]
  | of i f =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b₁ b₂ h₁ h₂ => rw [add_mul, map_add, map_add, h₁, h₂, LinearMap.comp_add]
    | of j g =>
      refine DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun h ↦ ?_
      have e : n + (j + i) = n + j + i := (add_assoc n j i).symm
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.lof_eq_of,
        endTotal_of_mul_of, repActionLinear_of, repActionLinear_of, repActionLinear_of]
      exact DirectSum.of_eq_of_heq e
        ((comp_heq (h' := e) e h _).trans (heq_of_eq (A.assoc rfl e rfl rfl h g f)))

/-- `Hom(x, y)` is a right module over the endomorphism algebra of `x`, by precomposition. -/
@[instance_reducible]
noncomputable def repModule (y : A.Obj) :
    Module (MulOpposite (endTotal A x)) (repTotal A x y) where
  smul a z := repActionLinear A x y a.unop z
  one_smul z := by exact LinearMap.congr_fun (repActionLinear_one A x y) z
  mul_smul a b z := by exact LinearMap.congr_fun (repActionLinear_mul A x y a.unop b.unop) z
  smul_zero a := map_zero (repActionLinear A x y a.unop)
  smul_add a z₁ z₂ := map_add (repActionLinear A x y a.unop) z₁ z₂
  zero_smul z := LinearMap.congr_fun (map_zero (repActionLinear A x y)) z
  add_smul a b z := LinearMap.congr_fun (map_add (repActionLinear A x y) a.unop b.unop) z

/-! ### The differential -/

/-- The differential of `A` on the degree-`n` morphisms from `x` to `y`, as an `R`-linear map. -/
def repDifferentialComponent (y : A.Obj) (n : ℤ) : A.Hom x y n →ₗ[R] A.Hom x y (n + 1) where
  toFun := A.d
  map_add' := A.d_add
  map_smul' := A.d_smul

/-- The differential of the representable differential graded module `Hom(x, y)`. -/
def repDifferential (y : A.Obj) : repTotal A x y →ₗ[R] repTotal A x y :=
  DirectSum.toModule R ℤ (repTotal A x y) fun n ↦
    (DirectSum.lof R ℤ (Hom A x y) (n + 1)).comp (repDifferentialComponent A x y n)

/-- The differential of `Hom(x, y)` sends a homogeneous morphism `f` of degree `n` to `A.d f`,
placed in degree `n + 1`. -/
@[simp]
theorem repDifferential_of (y : A.Obj) (n : ℤ) (f : A.Hom x y n) :
    repDifferential A x y (DirectSum.of (Hom A x y) n f) =
      DirectSum.of (Hom A x y) (n + 1) (A.d f) := by
  change DirectSum.toModule R ℤ (repTotal A x y)
      (fun i ↦ (DirectSum.lof R ℤ (Hom A x y) (i + 1)).comp
        (repDifferentialComponent A x y i))
      (DirectSum.lof R ℤ (Hom A x y) n f) = _
  rw [DirectSum.toModule_lof]
  exact DirectSum.lof_eq_of R ℤ (Hom A x y) (n + 1) (A.d f)

/-! ### The representable differential graded module -/

private theorem repDifferential_comp_self (y : A.Obj) :
    repDifferential A x y ∘ₗ repDifferential A x y = 0 := by
  refine DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun f ↦ ?_
  simp [DirectSum.lof_eq_of, A.d_d]

/-- The Leibniz rule for a homogeneous morphism out of `x` and a homogeneous endomorphism of
`x`. -/
private theorem repDifferential_repActionLinear_of {y : A.Obj} {n m : ℤ} (b : A.Hom x y n)
    (a : A.Hom x x m) :
    repDifferential A x y (repActionLinear A x y (DirectSum.of (endFamily A x) m a)
        (DirectSum.of (Hom A x y) n b)) =
      repActionLinear A x y (DirectSum.of (endFamily A x) m a)
          (repDifferential A x y (DirectSum.of (Hom A x y) n b)) +
        (n.negOnePow : ℤ) • repActionLinear A x y
          (endDifferential A x (DirectSum.of (endFamily A x) m a))
          (DirectSum.of (Hom A x y) n b) := by
  have h₁ : (n + 1) + m = (n + m) + 1 := by lia
  have h₂ : n + (m + 1) = (n + m) + 1 := by lia
  have hd := A.leibniz rfl b a
  rw [← Int.coe_negOnePow R n, Int.cast_smul_eq_zsmul] at hd
  simp only [repDifferential_of, repActionLinear_of, endDifferential_of]
  rw [repOf_comp_degree A x rfl h₁ h₁ (A.d b) a, repOf_comp_degree A x rfl h₂ h₂ b (A.d a),
    ← map_zsmul, ← map_add]
  exact congrArg _ hd

/-- The right differential graded module `⨁ₙ Homⁿ(x, y)` over the endomorphism algebra of `x`. -/
@[implicit_reducible, ega "IV 2.5.6" "more general"]
noncomputable def representableModule (y : A.Obj) :
    DifferentialGradedModule (endAlgebra A x) :=
  letI : Module (MulOpposite ((endAlgebra A x).A)) (repTotal A x y) := repModule A x y
  letI : IsScalarTower R (MulOpposite ((endAlgebra A x).A)) (repTotal A x y) :=
    IsScalarTower.of_algebraMap_smul fun r z ↦ by
      change repActionLinear A x y (algebraMap R (endTotal A x) r) z = r • z
      rw [Algebra.algebraMap_eq_smul_one, map_smul, repActionLinear_one]
      exact LinearMap.smul_apply r LinearMap.id z
  { M := repTotal A x y
    grading := DirectSum.rangeGrading R (Hom A x y)
    decomposition := DirectSum.rangeGradingDecomposition R (Hom A x y)
    smul_mem n m b a hb ha := by
      obtain ⟨b, rfl⟩ := hb
      obtain ⟨a, rfl⟩ := ha
      exact ⟨A.comp rfl b a, (repActionLinear_of A x m n a b).symm⟩
    d := repDifferential A x y
    d_comp_d := by exact repDifferential_comp_self A x y
    d_mem n b hb := by
      obtain ⟨f, rfl⟩ := hb
      exact ⟨A.d f, (repDifferential_of A x y n f).symm⟩
    leibniz n m b a hb ha := by
      obtain ⟨b, rfl⟩ := hb
      obtain ⟨a, rfl⟩ := ha
      exact repDifferential_repActionLinear_of A x b a }

/-- The underlying module of `representableModule` is the direct sum of the homogeneous morphism
modules. -/
@[simp] theorem representableModule_M (y : A.Obj) :
    (representableModule A x y).M = repTotal A x y := rfl

/-- The grading of `representableModule` is the tautological grading of the direct sum. -/
@[simp] theorem representableModule_grading (y : A.Obj) (n : ℤ) :
    (representableModule A x y).grading n = DirectSum.rangeGrading R (Hom A x y) n := rfl

/-- The differential of `representableModule` is `repDifferential`. -/
@[simp] theorem representableModule_d (y : A.Obj) :
    (representableModule A x y).d = repDifferential A x y := rfl

end DGCategory
