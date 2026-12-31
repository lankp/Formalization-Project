/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DGCategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DifferentialGradedAlgebra.Module.CochainComplex
public import Preliminaries.DifferentialGradedAlgebra.Sign
public import Preliminaries.DifferentialGradedAlgebra.DGCategory

/-!
# The differential graded category of differential graded modules

The right differential graded modules over a differential graded algebra `(A, d)` are the objects of
a differential graded category. A morphism of degree `n` from `L` to `M` is a right `A`-linear map
`f` that raises degrees by `n`, and its differential is `d_M ∘ f - (-1)^n (f ∘ d_L)`.

## Main definitions

* `DifferentialGradedModule.HomogeneousMap`: the homogeneous right `A`-linear maps of a degree
* `DifferentialGradedModule.dgCategory`: the differential graded category

## References

* [Stacks Project, Tag 09LC](https://stacks.math.columbia.edu/tag/09LC)
-/

@[expose] public section

namespace DifferentialGradedModule

universe u v w

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra.{u, v} R)

/-- A homogeneous right `A`-linear map of degree `n` between differential graded modules. -/
@[stacks 09LC "differential_graded_category_of_differential_graded_modules"]
public def homogeneousMapSubmodule (L M : DifferentialGradedModule.{u, v, w} A)
    (n : ℤ) : Submodule R (L.M →ₗ[R] M.M) where
  carrier := { f | (∀ i x, x ∈ L.grading i → f x ∈ M.grading (i + n)) ∧
    (∀ (a : A.A) (x : L.M), f (MulOpposite.op a • x) = MulOpposite.op a • f x) }
  zero_mem' := ⟨fun i _ _ ↦ (M.grading (i + n)).zero_mem, fun _ _ ↦ by simp⟩
  add_mem' {f g} hf hg :=
    ⟨fun i x hx ↦ (M.grading (i + n)).add_mem (hf.1 i x hx) (hg.1 i x hx),
      fun a x ↦ by simp [hf.2 a x, hg.2 a x, smul_add]⟩
  smul_mem' r f hf := ⟨fun i x hx ↦ (M.grading (i + n)).smul_mem r (hf.1 i x hx), fun a x ↦ by
    change r • f (MulOpposite.op a • x) = MulOpposite.op a • (r • f x)
    rw [hf.2 a x, smul_comm]⟩

/-- A linear map lies in `homogeneousMapSubmodule A L M n` if and only if it raises degrees by `n`
and is right `A`-linear. -/
@[simp] public theorem mem_homogeneousMapSubmodule
    {L M : DifferentialGradedModule.{u, v, w} A} {n : ℤ}
    {f : L.M →ₗ[R] M.M} :
    f ∈ homogeneousMapSubmodule A L M n ↔
      (∀ i x, x ∈ L.grading i → f x ∈ M.grading (i + n)) ∧
      (∀ (a : A.A) (x : L.M), f (MulOpposite.op a • x) = MulOpposite.op a • f x) :=
  Iff.rfl

/-- Degree-`n` homogeneous right `A`-linear maps. -/
public abbrev HomogeneousMap (L M : DifferentialGradedModule.{u, v, w} A) (n : ℤ) :=
  homogeneousMapSubmodule A L M n

variable {A} in
/-- Homogeneous maps are equal if they agree on homogeneous elements. -/
theorem homogeneousMap_ext {L M : DifferentialGradedModule.{u, v, w} A} {n : ℤ}
    {f g : HomogeneousMap A L M n} (h : ∀ (p : ℤ) (x : L.grading p), f.1 x = g.1 x) : f = g := by
  refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
  induction x using DirectSum.Decomposition.inductionOn L.grading with
  | zero => rw [map_zero, map_zero]
  | homogeneous x => exact h _ x
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The differential `d_M ∘ f - (-1)^n (f ∘ d_L)` of a homogeneous map `f` of degree `n`, a
homogeneous map of degree `n + 1`. -/
@[stacks 09LC "hom differential"]
public def homogeneousMapDifferential {L M : DifferentialGradedModule.{u, v, w} A} {n : ℤ}
    (f : HomogeneousMap A L M n) : HomogeneousMap A L M (n + 1) :=
  ⟨M.d ∘ₗ f.1 - DifferentialGraded.gradedSign R n • (f.1 ∘ₗ L.d), fun i x hx ↦ by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply]
      refine (M.grading (i + (n + 1))).sub_mem ?_ ((M.grading (i + (n + 1))).smul_mem _ ?_)
      · simpa only [add_assoc] using M.d_mem (i + n) (f.1 x) (f.2.1 i x hx)
      · change f.1 (L.d x) ∈ M.grading (i + (n + 1))
        simpa only [add_assoc, add_comm 1 n] using f.2.1 (i + 1) (L.d x) (L.d_mem i x hx),
    fun a x ↦ by
      induction x using DirectSum.Decomposition.inductionOn L.grading with
      | zero => simp
      | @homogeneous i x =>
        change M.d (f.1 (MulOpposite.op a • x)) -
            DifferentialGraded.gradedSign R n • f.1 (L.d (MulOpposite.op a • x)) =
          MulOpposite.op a • (M.d (f.1 x) - DifferentialGraded.gradedSign R n • f.1 (L.d x))
        rw [f.2.2 a x, M.leibniz_apply (i + n) (f.1 x) (f.2.1 i x x.property) a,
          L.leibniz_apply i x x.property a, map_add, map_zsmul, f.2.2 (A.d a) x]
        simp only [← Int.cast_smul_eq_zsmul R, DifferentialGraded.intCast_negOnePow,
          DifferentialGraded.gradedSign_add i n, smul_add, smul_sub, smul_smul]
        rw [mul_comm (DifferentialGraded.gradedSign R i) (DifferentialGraded.gradedSign R n),
          f.2.2 a (L.d x), smul_comm (DifferentialGraded.gradedSign R n) (MulOpposite.op a)]
        abel
      | add x y hx hy => simp only [map_add, smul_add, hx, hy]⟩

/-- The composition of homogeneous maps of degrees `m` and `n`, a homogeneous map of degree
`k = m + n`. -/
@[stacks 09LC "composition"]
public def homogeneousMapComp {L M N : DifferentialGradedModule.{u, v, w} A}
    {m n k : ℤ} (h : m + n = k)
    (g : HomogeneousMap A M N m) (f : HomogeneousMap A L M n) :
    HomogeneousMap A L N k :=
  ⟨g.1 ∘ₗ f.1, fun i x hx ↦ by
      simpa only [LinearMap.comp_apply, ← h, add_assoc, add_left_comm, add_comm] using
        g.2.1 (i + n) (f.1 x) (f.2.1 i x hx),
    fun a x ↦ by simp only [LinearMap.comp_apply, f.2.2 a, g.2.2 a]⟩

/-- The identity of a differential graded module, a homogeneous map of degree `0`. -/
public def homogeneousMapId (L : DifferentialGradedModule.{u, v, w} A) :
    HomogeneousMap A L L 0 :=
  ⟨LinearMap.id, fun _ _ hx ↦ by simpa only [add_zero, LinearMap.id_apply] using hx,
    fun _ _ ↦ rfl⟩

/-- The underlying linear map of `homogeneousMapDifferential A f` is
`d_M ∘ f - (-1)^n (f ∘ d_L)`. -/
@[simp] public theorem homogeneousMapDifferential_val {L M : DifferentialGradedModule.{u, v, w} A}
    {n : ℤ} (f : HomogeneousMap A L M n) :
    (homogeneousMapDifferential A f).1 =
      M.d ∘ₗ f.1 - DifferentialGraded.gradedSign R n • (f.1 ∘ₗ L.d) := rfl

/-- The underlying linear map of `homogeneousMapComp A h g f` is the composite `g ∘ f`. -/
@[simp] public theorem homogeneousMapComp_val {L M N : DifferentialGradedModule.{u, v, w} A}
    {m n k : ℤ} (h : m + n = k)
    (g : HomogeneousMap A M N m) (f : HomogeneousMap A L M n) :
    (homogeneousMapComp A h g f).1 = g.1 ∘ₗ f.1 := rfl

/-- The underlying linear map of `homogeneousMapId A L` is the identity. -/
@[simp] public theorem homogeneousMapId_val (L : DifferentialGradedModule.{u, v, w} A) :
    (homogeneousMapId A L).1 = LinearMap.id := rfl

/-- The differential of homogeneous maps has square zero. -/
private theorem homogeneousMapDifferential_differential {L M : DifferentialGradedModule.{u, v, w} A}
    {n : ℤ} (f : HomogeneousMap A L M n) :
    homogeneousMapDifferential A (homogeneousMapDifferential A f) = 0 := by
  ext x
  have hdM := LinearMap.congr_fun M.d_comp_d (f.1 x)
  have hdL := LinearMap.congr_fun L.d_comp_d x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdM hdL
  change M.d (M.d (f.1 x) - DifferentialGraded.gradedSign R n • f.1 (L.d x)) -
    DifferentialGraded.gradedSign R (n + 1) • (M.d (f.1 (L.d x)) -
      DifferentialGraded.gradedSign R n • f.1 (L.d (L.d x))) = 0
  rw [map_sub, map_smul, hdM, hdL, map_zero, smul_zero, DifferentialGraded.gradedSign_succ,
    neg_smul]
  abel

/-- The Leibniz rule for the composition of homogeneous maps. -/
private theorem homogeneousMapDifferential_comp {L M N : DifferentialGradedModule.{u, v, w} A}
    {m n k : ℤ} (h : m + n = k) (g : HomogeneousMap A M N m) (f : HomogeneousMap A L M n) :
    homogeneousMapDifferential A (homogeneousMapComp A h g f) =
      homogeneousMapComp A (by lia) (homogeneousMapDifferential A g) f +
        (-1 : R) ^ m.natAbs •
          homogeneousMapComp A (by lia) g (homogeneousMapDifferential A f) := by
  ext
  simp only [homogeneousMapDifferential, homogeneousMapComp, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, SetLike.mk_smul_mk, AddMemClass.mk_add_mk,
    LinearMap.add_apply, map_sub, map_smul, smul_sub, smul_smul]
  rw [← h, DifferentialGraded.gradedSign_add,
    show (-1 : R) ^ m.natAbs = DifferentialGraded.gradedSign R m from rfl]
  abel

/-- The differential graded category of right differential graded `A`-modules. A morphism of degree
`n` is a homogeneous right `A`-linear map of degree `n`. -/
@[implicit_reducible, stacks 09LC "differential_graded_category_of_differential_graded_modules"]
public def dgCategory : DGCategory.{w, max (max u v) (w + 1), u} R where
  Obj := DifferentialGradedModule.{u, v, w} A
  Hom L M n := HomogeneousMap A L M n
  addCommGroup L M n := inferInstance
  module L M n := inferInstance
  d := homogeneousMapDifferential A
  d_add := by
    intros
    ext
    simp [homogeneousMapDifferential, LinearMap.comp_apply, LinearMap.sub_apply, smul_add]
    abel
  d_smul := by
    intros
    ext
    simp only [homogeneousMapDifferential, SetLike.val_smul, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul, mul_comm, smul_sub]
  d_d f := by exact homogeneousMapDifferential_differential A f
  comp := homogeneousMapComp A
  comp_add_left _ _ _ _ := by ext; simp [homogeneousMapComp]
  comp_add_right _ _ _ _ := by ext; simp [homogeneousMapComp]
  comp_smul_left _ _ _ _ := by ext; simp [homogeneousMapComp]
  comp_smul_right _ _ _ _ := by ext; simp [homogeneousMapComp]
  leibniz h g f := by exact homogeneousMapDifferential_comp A h g f
  assoc _ _ _ _ _ _ _ := rfl
  id := homogeneousMapId A
  id_comp _ := rfl
  comp_id _ := rfl
  d_id _ := by
    ext
    simp [homogeneousMapDifferential, homogeneousMapId, DifferentialGraded.gradedSign_zero]

/-- The differential of `dgCategory A` on underlying linear maps is
`d_M ∘ f - (-1)^n (f ∘ d_L)`. -/
@[simp] public theorem dgCategory_d_val {L M : DifferentialGradedModule.{u, v, w} A}
    {n : ℤ} (f : (dgCategory A).Hom L M n) :
    ((dgCategory A).d f).1 = M.d ∘ₗ f.1 - DifferentialGraded.gradedSign R n • (f.1 ∘ₗ L.d) := rfl

/-- Composition in `dgCategory A` is composition of underlying linear maps. -/
@[simp] public theorem dgCategory_comp_val {L M N : DifferentialGradedModule.{u, v, w} A}
    {m n k : ℤ} (h : m + n = k)
    (g : (dgCategory A).Hom M N m) (f : (dgCategory A).Hom L M n) :
    ((dgCategory A).comp h g f).1 = g.1 ∘ₗ f.1 := rfl

/-- The identity of `dgCategory A` is the identity linear map. -/
@[simp] public theorem dgCategory_id_val (L : DifferentialGradedModule.{u, v, w} A) :
    ((dgCategory A).id L).1 = LinearMap.id := rfl

end DifferentialGradedModule
