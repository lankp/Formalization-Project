/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedCategoryCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the direct sum of differential
graded modules, in a module of its own; proofs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Preliminaries.DifferentialGradedAlgebra.DirectSumGrading
public import Preliminaries.DifferentialGradedAlgebra.Module.Admissible
public import Preliminaries.DifferentialGradedAlgebra.Module.IsQuasiIsomorphism

/-!
# Direct sums of differential graded modules

The direct sum of a family of differential graded modules, with componentwise action, grading and
differential, is their coproduct. A direct sum of quasi-isomorphisms is a quasi-isomorphism. -/

@[expose] public noncomputable section

open CategoryTheory Limits
open scoped DirectSum

universe u v w w' t

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R} {ι : Type t}

section Object

variable (N : ι → DifferentialGradedModule.{u, v, w} A)

/-- The direct sum of a family of differential graded modules. The action, the grading and the
differential are componentwise. -/
@[implicit_reducible]
def directSumObj : DifferentialGradedModule.{u, v, max t w} A where
  M := ⨁ i, (N i).M
  grading := DirectSum.componentwiseGrading fun i ↦ (N i).grading
  decomposition := DirectSum.componentwiseDecomposition fun i ↦ (N i).grading
  smul_mem n m x a hx ha i := (N i).smul_mem n m (x i) a (hx i) ha
  d := DirectSum.lmap fun i ↦ (N i).d
  d_comp_d := LinearMap.ext fun x ↦ DirectSum.ext fun i ↦ LinearMap.congr_fun (N i).d_comp_d (x i)
  d_mem n x hx i := (N i).d_mem n (x i) (hx i)
  leibniz n m x a hx ha := DirectSum.ext fun i ↦ (N i).leibniz n m (x i) a (hx i) ha

/-- Homogeneity in the direct sum is componentwise. -/
theorem mem_directSumObj_grading {n : ℤ} {x : ⨁ i, (N i).M} :
    x ∈ (directSumObj N).grading n ↔ ∀ i, x i ∈ (N i).grading n := Iff.rfl

/-- The differential of the direct sum is componentwise. -/
theorem directSumObj_d_apply (x : ⨁ i, (N i).M) (i : ι) :
    DirectSum.component R ι (fun i ↦ (N i).M) i ((directSumObj N).d x) = (N i).d (x i) := rfl

/-- The differential of the direct sum on the `i`-th summand. -/
theorem directSumObj_d_of [DecidableEq ι] (i : ι) (y : (N i).M) :
    (directSumObj N).d (DirectSum.of (fun i ↦ (N i).M) i y) = DirectSum.of (fun i ↦ (N i).M) i
      ((N i).d y) :=
  DirectSum.lmap_of (fun i ↦ (N i).d) i y

end Object

variable (N : ι → DifferentialGradedModule.{u, v, max t w} A) [DecidableEq ι]

/-- The coprojection `N j ⟶ ⨁ᵢ N i`. -/
def directSumInj (j : ι) : N j ⟶ directSumObj N where
  toFun := DirectSum.lof R ι (fun i ↦ (N i).M) j
  map_smul x a := map_smul (DirectSum.lof (MulOpposite A.A) ι (fun i ↦ (N i).M) j)
    (MulOpposite.op a) x
  map_grading _ _ hx := DirectSum.lof_mem_componentwiseGrading j hx
  map_d := LinearMap.ext fun x ↦ (directSumObj_d_of N j x).symm

/-- The underlying map of a coprojection. -/
@[simp] theorem directSumInj_toFun_apply (j : ι) (x : (N j).M) :
    (directSumInj N j).toFun x = DirectSum.of (fun i ↦ (N i).M) j x := rfl

/-- A property of the elements of a direct sum holds if it holds for the elements of the summands
and is additive. -/
@[elab_as_elim]
theorem directSumObj_induction {p : (directSumObj N).M → Prop} (x : (directSumObj N).M) (zero : p 0)
    (of : ∀ i y, p ((directSumInj N i).toFun y)) (add : ∀ x y, p x → p y → p (x + y)) : p x :=
  DirectSum.induction_on x zero of add

/-- A property of the homogeneous elements of a direct sum holds if it holds for the homogeneous
elements of the summands and is additive. -/
theorem directSumObj_induction_of_mem {p : (directSumObj N).M → Prop} {n : ℤ}
    {x : (directSumObj N).M}
    (hx : x ∈ (directSumObj N).grading n) (zero : p 0)
    (of : ∀ i, ∀ y ∈ (N i).grading n, p ((directSumInj N i).toFun y)) (add : ∀ x y, p x → p y →
      p (x + y)) : p x := by
  classical
  let x : ⨁ i, (N i).M := x
  change p x
  rw [← DirectSum.sum_support_of x]
  exact Finset.sum_induction _ p add zero fun i _ ↦ of i _ (hx i)

end DifferentialGradedModule

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R} {ι : Type t}
  [DecidableEq ι]

section Desc

variable {N : ι → DifferentialGradedModule.{u, v, w} A} {T : DifferentialGradedModule.{u, v, w'} A}

/-- The homomorphism of graded modules from the direct sum given by homomorphisms from the summands.
-/
def GradedHom.directSumDesc (g : ∀ i, GradedHom (N i) T) : GradedHom (directSumObj N) T where
  toFun := DirectSum.toModule R ι T.M fun i ↦ (g i).toFun
  map_smul x a := by
    have h (i : ι) (y : (N i).M) : DirectSum.toModule R ι T.M (fun i ↦ (g i).toFun)
        (DirectSum.of (fun i ↦ (N i).M) i y) = (g i).toFun y :=
      DirectSum.toModule_lof R (φ := fun i ↦ (g i).toFun) i y
    induction x using DirectSum.induction_on with
    | zero => exact (congrArg _ (smul_zero _)).trans ((map_zero _).trans
        ((congrArg _ (map_zero _)).trans (smul_zero _)).symm)
    | of i y =>
      have hs : MulOpposite.op a • DirectSum.of (fun i ↦ (N i).M) i y =
          DirectSum.of (fun i ↦ (N i).M) i (MulOpposite.op a • y) :=
        (_root_.map_smul (DirectSum.lof (MulOpposite A.A) ι (fun i ↦ (N i).M) i) (MulOpposite.op a)
          y).symm
      exact (congrArg (DirectSum.toModule R ι T.M fun i ↦ (g i).toFun) hs).trans
        ((h i _).trans (((g i).map_smul y a).trans (congrArg _ (h i y).symm)))
    | add x y hx hy =>
      exact (congrArg _ (smul_add _ x y)).trans
        ((map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
        ((congrArg _ (map_add _ x y)).trans (smul_add _ _ _)).symm))
  map_grading n x hx := by
    classical
    rw [← DirectSum.sum_support_of x, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
    exact (g i).map_grading n _ (hx i)

/-- The value of `GradedHom.directSumDesc g` on an element of a summand. -/
@[simp] theorem GradedHom.directSumDesc_toFun_of (g : ∀ i, GradedHom (N i) T) (i : ι)
    (y : (N i).M) :
    (GradedHom.directSumDesc g).toFun (DirectSum.of (fun i ↦ (N i).M) i y) = (g i).toFun y :=
  DirectSum.toModule_lof R (φ := fun i ↦ (g i).toFun) i y

/-- The homomorphism from the direct sum given by homomorphisms from the summands. -/
def directSumDesc (g : ∀ i, Hom (N i) T) : Hom (directSumObj N) T where
  __ := GradedHom.directSumDesc fun i ↦ (g i).toGradedHom
  map_d := by
    refine DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ ?_
    let g' (i : ι) := (g i).toGradedHom
    exact (congrArg _ (directSumObj_d_of N i y)).trans
      ((GradedHom.directSumDesc_toFun_of g' i _).trans
      (((g i).toFun_d_apply y).trans
        (congrArg T.d (GradedHom.directSumDesc_toFun_of g' i y).symm)))

/-- The value of `directSumDesc g` on an element of a summand. -/
@[simp] theorem directSumDesc_toFun_of (g : ∀ i, Hom (N i) T) (i : ι) (y : (N i).M) :
    (directSumDesc g).toFun (DirectSum.of (fun i ↦ (N i).M) i y) = (g i).toFun y :=
  GradedHom.directSumDesc_toFun_of (fun i ↦ (g i).toGradedHom) i y

end Desc

variable {N : ι → DifferentialGradedModule.{u, v, max t w} A}
  {T : DifferentialGradedModule.{u, v, max t w} A}

/-- The composite of a coprojection and `directSumDesc g`. -/
@[reassoc (attr := simp)] theorem directSumInj_comp_directSumDesc (g : ∀ i, N i ⟶ T) (i : ι) :
    directSumInj N i ≫ directSumDesc g = g i :=
  Hom.ext (LinearMap.ext (directSumDesc_toFun_of g i))

/-- Homomorphisms from a direct sum are equal if they agree on the summands. -/
theorem directSum_hom_ext {f g : directSumObj N ⟶ T}
    (h : ∀ i, directSumInj N i ≫ f = directSumInj N i ≫ g) : f = g :=
  Hom.ext (DirectSum.linearMap_ext R fun i ↦ congrArg Hom.toFun (h i))

variable (N) in
/-- The direct sum of a family of differential graded modules is their coproduct. -/
def isColimitDirectSumObj : IsColimit (Cofan.mk (directSumObj N) (directSumInj N)) :=
  Cofan.IsColimit.mk _ (fun s ↦ directSumDesc fun i ↦ s.inj i)
    (fun _ i ↦ directSumInj_comp_directSumDesc _ i)
    (fun _ _ hm ↦ directSum_hom_ext fun i ↦ (hm i).trans (directSumInj_comp_directSumDesc _ i).symm)

/-- The category of differential graded modules has coproducts. -/
instance instHasCoproducts : HasCoproducts.{w} (DifferentialGradedModule.{u, v, w} A) := by
  classical
  exact hasCoproducts_of_colimit_cofans _ fun N ↦ isColimitDirectSumObj N

/-! ### Direct sums of homomorphisms -/

variable {N' : ι → DifferentialGradedModule.{u, v, max t w} A} (f : ∀ i, N i ⟶ N' i)

/-- The direct sum of a family of homomorphisms. -/
def directSumMap : directSumObj N ⟶ directSumObj N' :=
  directSumDesc fun i ↦ f i ≫ directSumInj N' i

/-- The composite of a coprojection and a direct sum of homomorphisms. -/
@[reassoc (attr := simp)] theorem directSumInj_comp_directSumMap (i : ι) :
    directSumInj N i ≫ directSumMap f = f i ≫ directSumInj N' i :=
  directSumInj_comp_directSumDesc _ i

/-- A direct sum of homomorphisms is componentwise. -/
theorem directSumMap_toFun : (directSumMap f).toFun = DirectSum.lmap fun i ↦ (f i).toFun :=
  DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦
    (directSumDesc_toFun_of (fun i ↦ f i ≫ directSumInj N' i) i y).trans
      (DirectSum.lmap_of (fun i ↦ (f i).toFun) i y).symm

omit [DecidableEq ι] in
/-- Elements chosen in all summands form an element of the direct sum if they vanish where a given
element does. -/
private theorem exists_forall_directSum (y : ⨁ i, (N i).M) {p : ∀ i, (N' i).M → Prop}
    (h : ∀ i, ∃ x, p i x) (h₀ : ∀ i, y i = 0 → p i 0) : ∃ x : ⨁ i, (N' i).M, ∀ i, p i (x i) := by
  classical
  choose x hx using h
  refine ⟨DirectSum.mk _ y.support fun i ↦ x i, fun i ↦ ?_⟩
  by_cases hi : y i = 0
  · rw [DirectSum.mk_apply_of_notMem (by simpa using hi)]
    exact h₀ i hi
  · rw [DirectSum.mk_apply_of_mem (by simpa using hi)]
    exact hx i

/-- A direct sum of quasi-isomorphisms is a quasi-isomorphism. -/
theorem isQuasiIsomorphism_directSumMap (hf : ∀ i, IsQuasiIsomorphism (f i)) :
    IsQuasiIsomorphism (directSumMap f) := by
  intro n
  rw [directSumMap_toFun]
  refine ⟨fun (y : ⨁ i, (N' i).M) hy hdy ↦
    ?_, fun (x : ⨁ i, (N i).M) hx hdx ⟨(z : ⨁ i, (N' i).M), hz, hzx⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := exists_forall_directSum y
      (fun i ↦ (hf i n).1 (y i) (hy i) (DirectSum.ext_iff.mp hdy i))
      (fun i hi ↦ ⟨zero_mem _, map_zero _, 0, zero_mem _, by rw [hi, map_zero, map_zero, sub_zero]⟩)
    obtain ⟨z, hz⟩ := exists_forall_directSum (y - DirectSum.lmap (fun i ↦ (f i).toFun) x)
      (fun i ↦ (hx i).2.2) (fun i hi ↦ ⟨zero_mem _, (map_zero _).trans hi.symm⟩)
    exact ⟨x, fun i ↦ (hx i).1, DirectSum.ext fun i ↦ (hx i).2.1, z, fun i ↦ (hz i).1,
      DirectSum.ext fun i ↦ (hz i).2⟩
  · obtain ⟨w, hw⟩ := exists_forall_directSum x
      (fun i ↦ (hf i n).2 (x i) (hx i) (DirectSum.ext_iff.mp hdx i)
        ⟨z i, hz i, DirectSum.ext_iff.mp hzx i⟩)
      (fun i hi ↦ ⟨zero_mem _, (map_zero _).trans hi.symm⟩)
    exact ⟨w, fun i ↦ (hw i).1, DirectSum.ext fun i ↦ (hw i).2⟩

/-- The map of cochain complexes of a direct sum of quasi-isomorphisms is a quasi-isomorphism. -/
theorem quasiIso_directSumMap (hf : ∀ i, IsQuasiIsomorphism (f i)) :
    QuasiIso ((forgetToCochainComplex A).map (directSumMap f)) :=
  quasiIso_of_isQuasiIsomorphism _ (isQuasiIsomorphism_directSumMap f hf)

end DifferentialGradedModule
