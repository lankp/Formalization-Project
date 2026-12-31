/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleShift
public import Preliminaries.Tags.StacksAttribute

/-!
# Graded modules of finite type over a sheaf of graded algebras
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe t a m v u

namespace SheafOfModules.GradedModule

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  {A : GradedAlgebra.{t, a} R}

/-- The action of a section `x` of degree `d` on sections of `A` of degree `k - d`, with values in
degree `k`. -/
def smulSection (M : GradedModule.{t, a, m} A) (k : ℤ) {d : ℤ} {U : Cᵒᵖ}
    (x : (M.piece d).val.obj U) :
    (A.piece (k - d)).val.obj U →+ (M.piece k).val.obj U :=
  (castHom M.piece (show d + (k - d) = k by lia) U).comp (M.smul d (k - d) U x)

/-- The action of a section of `A` of degree `k - d` on sections of degree `d`, with values in
degree `k`. -/
def smulSectionFlip (M : GradedModule.{t, a, m} A) (k : ℤ) {d : ℤ} {U : Cᵒᵖ}
    (y : (A.piece (k - d)).val.obj U) :
    (M.piece d).val.obj U →+ (M.piece k).val.obj U :=
  (castHom M.piece (show d + (k - d) = k by lia) U).comp ((M.smul d (k - d) U).flip y)

/-- `M.smulSection k x y` is the product of `x` and `y`. -/
theorem smulSection_apply (M : GradedModule.{t, a, m} A) (k : ℤ) {d : ℤ} {U : Cᵒᵖ}
    (x : (M.piece d).val.obj U) (y : (A.piece (k - d)).val.obj U) :
    M.smulSection k x y =
      castHom M.piece (show d + (k - d) = k by lia) U (M.smul d (k - d) U x y) :=
  rfl

/-- Restriction of sections respects composition. -/
theorem restrictₛₗ_restrictₛₗ (N : PresheafOfModules.{m} R.obj) {W V U : C} (g : V ⟶ U)
    (h : W ⟶ V) (y : N.obj (op U)) :
    N.restrictₛₗ h.op (N.restrictₛₗ g.op y) = N.restrictₛₗ (h ≫ g).op y :=
  (N.map_comp_apply g.op h.op y).symm

/-- `smulSection` commutes with restriction. -/
theorem smulSection_restrictₛₗ (M : GradedModule.{t, a, m} A) (k : ℤ) {d : ℤ} {U V : Cᵒᵖ}
    (f : U ⟶ V) (x : (M.piece d).val.obj U) (y : (A.piece (k - d)).val.obj U) :
    (M.piece k).val.restrictₛₗ f (M.smulSection k x y) =
      M.smulSection k ((M.piece d).val.restrictₛₗ f x)
        ((A.piece (k - d)).val.restrictₛₗ f y) :=
  (castHom_naturality M.piece _ f _).trans
    (congrArg (castHom M.piece (show d + (k - d) = k by lia) V)
      (M.smul_naturality d (k - d) f x y))

/-- `smulSection` is linear in the module. -/
theorem smulSection_smul_left (M : GradedModule.{t, a, m} A) (k : ℤ) {d : ℤ} {U : Cᵒᵖ}
    (r : R.obj.obj U) (x : (M.piece d).val.obj U) (y : (A.piece (k - d)).val.obj U) :
    M.smulSection k (r • x) y = r • M.smulSection k x y := by
  rw [smulSection_apply, smulSection_apply, M.smul_smul_left, castHom_smul]

/-- `smulSection` is linear in the algebra. -/
theorem smulSection_smul_right (M : GradedModule.{t, a, m} A) (k : ℤ) {d : ℤ} {U : Cᵒᵖ}
    (r : R.obj.obj U) (x : (M.piece d).val.obj U) (y : (A.piece (k - d)).val.obj U) :
    M.smulSection k x (r • y) = r • M.smulSection k x y := by
  rw [smulSection_apply, smulSection_apply, M.smul_smul_right, castHom_smul]

/-- `smulSection` is additive in the module. -/
theorem smulSection_sum_left (M : GradedModule.{t, a, m} A) (k : ℤ) {d : ℤ} {U : Cᵒᵖ}
    {ι : Type*} (s : Finset ι) (x : ι → (M.piece d).val.obj U)
    (y : (A.piece (k - d)).val.obj U) :
    M.smulSection k (∑ i ∈ s, x i) y = ∑ i ∈ s, M.smulSection k (x i) y :=
  map_sum (M.smulSectionFlip k y) x s

/-- The arrows along which `x` restricts to a linear combination of the restrictions of the family
`s`. -/
def combinationSieve (M : GradedModule.{t, a, m} A) {U : C} {n : ℕ} (d : Fin n → ℤ)
    (s : ∀ i, (M.piece (d i)).val.obj (op U)) (k : ℤ) {V : C} (f : V ⟶ U)
    (x : (M.piece k).val.obj (op V)) : Sieve V where
  arrows W g := ∃ c : ∀ i, (A.piece (k - d i)).val.obj (op W),
    ∑ i, M.smulSection k ((M.piece (d i)).val.restrictₛₗ (g ≫ f).op (s i)) (c i) =
      (M.piece k).val.restrictₛₗ g.op x
  downward_closed := by
    rintro W W' g ⟨c, hc⟩ h
    refine ⟨fun i ↦ (A.piece (k - d i)).val.restrictₛₗ h.op (c i), ?_⟩
    have hsum : ∑ i, (M.piece k).val.restrictₛₗ h.op
          (M.smulSection k ((M.piece (d i)).val.restrictₛₗ (g ≫ f).op (s i)) (c i)) =
        (M.piece k).val.restrictₛₗ h.op ((M.piece k).val.restrictₛₗ g.op x) := by
      rw [← map_sum, hc]
    rw [Category.assoc]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      (hsum.trans (restrictₛₗ_restrictₛₗ (M.piece k).val g h x))
    rw [smulSection_restrictₛₗ, restrictₛₗ_restrictₛₗ]

/-- The sections `s i` of degrees `d i` generate `M` over `U`: each homogeneous section is locally a
linear combination of them. -/
def Generates (M : GradedModule.{t, a, m} A) {U : C} {n : ℕ} (d : Fin n → ℤ)
    (s : ∀ i, (M.piece (d i)).val.obj (op U)) : Prop :=
  ∀ (k : ℤ) (V : C) (f : V ⟶ U) (x : (M.piece k).val.obj (op V)),
    M.combinationSieve d s k f x ∈ J V

/-- The family `s` generates `M` if and only if each homogeneous section is a linear combination of
it on a covering sieve. -/
theorem generates_iff_combinationSieve_mem (M : GradedModule.{t, a, m} A) {U : C} {n : ℕ}
    (d : Fin n → ℤ) (s : ∀ i, (M.piece (d i)).val.obj (op U)) :
    M.Generates d s ↔ ∀ (k : ℤ) (V : C) (f : V ⟶ U) (x : (M.piece k).val.obj (op V)),
      ∃ S : Sieve V, S ∈ J V ∧ ∀ (W : C) (g : W ⟶ V), S g →
        ∃ c : ∀ i, (A.piece (k - d i)).val.obj (op W),
          ∑ i, M.smulSection k ((M.piece (d i)).val.restrictₛₗ (g ≫ f).op (s i)) (c i) =
            (M.piece k).val.restrictₛₗ g.op x := by
  refine ⟨fun h k V f x ↦ ⟨_, h k V f x, fun _ _ hg ↦ hg⟩, fun h k V f x ↦ ?_⟩
  obtain ⟨S, hS, hcomb⟩ := h k V f x
  refine J.superset_covering ?_ hS
  intro W g hg
  exact hcomb W g hg

/-- The restrictions of a generating family generate. -/
theorem Generates.restrict {M : GradedModule.{t, a, m} A} {U : C} {n : ℕ} {d : Fin n → ℤ}
    {s : ∀ i, (M.piece (d i)).val.obj (op U)} (hs : M.Generates d s) {U' : C} (p : U' ⟶ U) :
    M.Generates d (fun i ↦ (M.piece (d i)).val.restrictₛₗ p.op (s i)) := by
  intro k V f x
  refine J.superset_covering ?_ (hs k V (f ≫ p) x)
  intro W g hg
  obtain ⟨c, hc⟩ := hg
  refine ⟨c, Eq.trans (Finset.sum_congr rfl fun _ _ ↦ ?_) hc⟩
  rw [restrictₛₗ_restrictₛₗ, Category.assoc]

/-- The graded module `M` is of finite type: on the members of a covering it is generated by
finitely many homogeneous sections. -/
class IsFiniteType (M : GradedModule.{t, a, m} A) : Prop where
  /-- A covering family carrying finitely many homogeneous generators on each member. -/
  exists_generators : ∃ (I : Type u) (U : I → C), J.CoversTop U ∧
    ∀ i, ∃ (n : ℕ) (d : Fin n → ℤ) (s : ∀ j, (M.piece (d j)).val.obj (op (U i))),
      M.Generates d s

section DegreeZero

variable (M : GradedModule.{t, a, m} A) {U : C} {n : ℕ}
  (s : Fin n → (M.piece 0).val.obj (op U))

/-- The family `s` generates the degree-zero piece of `M` over `U`. -/
def GeneratesDegreeZeroPiece : Prop :=
  ∀ (V : C) (f : V ⟶ U) (y : (M.piece 0).val.obj (op V)),
    ∃ S : Sieve V, S ∈ J V ∧ ∀ (W : C) (g : W ⟶ V), S g →
      ∃ c : Fin n → R.obj.obj (op W),
        ∑ i, c i • (M.piece 0).val.restrictₛₗ (g ≫ f).op (s i) =
          (M.piece 0).val.restrictₛₗ g.op y

/-- If `s` generates the degree-zero piece, then a product `y • b` with `y` of degree zero is
locally a linear combination of `s`. -/
theorem combinationSieve_mem_of_smulSection (hs : M.GeneratesDegreeZeroPiece s) (k : ℤ)
    {W : C} (f : W ⟶ U) (y : (M.piece 0).val.obj (op W))
    (b : (A.piece (k - 0)).val.obj (op W)) :
    M.combinationSieve (fun _ : Fin n ↦ (0 : ℤ)) s k f (M.smulSection k y b) ∈ J W := by
  obtain ⟨S, hS, hcomb⟩ := hs W f y
  refine J.superset_covering ?_ hS
  intro W' h hh
  obtain ⟨c, hc⟩ := hcomb W' h hh
  refine ⟨fun i ↦ c i • (A.piece (k - 0)).val.restrictₛₗ h.op b, ?_⟩
  rw [smulSection_restrictₛₗ, ← hc, smulSection_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦
    (smulSection_smul_right M k _ _ _).trans (smulSection_smul_left M k _ _ _).symm

/-- If `s` generates the degree-zero piece, then a finite sum of products `y • b` with `y` of degree
zero is locally a linear combination of `s`. -/
theorem combinationSieve_mem_of_sum (hs : M.GeneratesDegreeZeroPiece s) (k : ℤ) {W : C}
    (f : W ⟶ U) :
    ∀ (q : ℕ) (y : Fin q → (M.piece 0).val.obj (op W))
      (b : Fin q → (A.piece (k - 0)).val.obj (op W)),
      M.combinationSieve (fun _ : Fin n ↦ (0 : ℤ)) s k f
        (∑ j, M.smulSection k (y j) (b j)) ∈ J W := by
  intro q
  induction q with
  | zero =>
      intro y b
      refine J.superset_covering ?_ (J.top_mem W)
      intro W' h _
      refine ⟨fun _ ↦ 0, ?_⟩
      rw [Fin.sum_univ_zero, map_zero]
      exact Finset.sum_eq_zero fun _ _ ↦ map_zero _
  | succ q ih =>
      intro y b
      rw [Fin.sum_univ_succ]
      refine J.superset_covering ?_ (J.intersection_covering
        (combinationSieve_mem_of_smulSection M s hs k f (y 0) (b 0))
        (ih (fun j ↦ y j.succ) fun j ↦ b j.succ))
      intro W' h hh
      obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := (Sieve.inter_apply h).1 hh
      refine ⟨fun i ↦ c₁ i + c₂ i, ?_⟩
      rw [map_add, ← hc₁, ← hc₂, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ map_add _ _ _

/-- If `s` generates the degree-zero piece of `M`, and that piece generates `M`, then `s` generates
`M`. -/
theorem generates_of_degreeZero (hs : M.GeneratesDegreeZeroPiece s)
    (hzero : ∀ (k : ℤ) (V : C) (x : (M.piece k).val.obj (op V)),
      ∃ S : Sieve V, S ∈ J V ∧ ∀ (W : C) (g : W ⟶ V), S g →
        ∃ (q : ℕ) (y : Fin q → (M.piece 0).val.obj (op W))
          (b : Fin q → (A.piece (k - 0)).val.obj (op W)),
          ∑ j, M.smulSection k (y j) (b j) = (M.piece k).val.restrictₛₗ g.op x) :
    M.Generates (fun _ : Fin n ↦ (0 : ℤ)) s := by
  intro k V f x
  obtain ⟨S, hS, hcomb⟩ := hzero k V x
  refine J.transitive hS _ ?_
  intro W g hg
  obtain ⟨q, y, b, hyb⟩ := hcomb W g hg
  refine J.superset_covering ?_ (combinationSieve_mem_of_sum M s hs k (g ≫ f) q y b)
  intro W' h hh
  obtain ⟨c, hc⟩ := hh
  refine ⟨c, ?_⟩
  rw [Category.assoc, hc, hyb]
  exact restrictₛₗ_restrictₛₗ (M.piece k).val g h x

end DegreeZero

end SheafOfModules.GradedModule
