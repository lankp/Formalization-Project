/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UngradedRealizationModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Module.GradedModule
public import Preliminaries.ModulesOnSites.Sheaf.UngradedRealization
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.Tags.StacksAttribute

/-!
# The module of a graded module over the sheaf of rings of a graded algebra
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite DirectSum

universe v u t w

namespace DCAG

/-! ### Reading a right action as a left one -/

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{t}} {ι : Type} [DecidableEq ι]

/-- The action of degrees of a right graded module: the degree of `a • m` is that of `m` plus that
of `a`. -/
@[reducible] def rightVAdd (ι : Type) [Add ι] : VAdd ι ι := ⟨fun i n ↦ n + i⟩

attribute [local instance 100000] rightVAdd

section GradedCommutative

variable [AddCommMonoid ι] {P : ι → PresheafOfModules.{w} R}

/-- The products of homogeneous sections commute. -/
class GradedAlgebra.IsCommutative (A : GradedAlgebra P) : Prop where
  /-- Homogeneous local sections commute. -/
  mul_comm (i j : ι) (X : Cᵒᵖ) (x : (P i).obj X) (y : (P j).obj X) :
    HEq ((A.mul i j).app X x y) ((A.mul j i).app X y x)

/-- The sections of a presheaf of modules over the direct sum of `A`, as a module. -/
noncomputable instance moduleTotalSections (A : GradedAlgebra P)
    (T : PresheafOfModules.{w} A.totalPresheaf) (X : Cᵒᵖ) :
    Module (A.Total X) (T.obj X : Type w) :=
  inferInstanceAs (Module (A.totalPresheaf.obj X) (T.obj X : Type w))

/-! ### Graded modules of presheaves of modules -/

/-- A right graded module over a graded algebra of presheaves of modules: bilinear maps
`Q n × P i ⟶ Q (n + i)` that are associative and unital. -/
structure GradedModule (A : GradedAlgebra P) (Q : ι → PresheafOfModules.{w} R) where
  /-- Multiplication of a homogeneous module section by a homogeneous algebra section. -/
  smul (n i : ι) (X : Cᵒᵖ) : (Q n).obj X →+ (P i).obj X →+ (Q (n + i)).obj X
  /-- The action is linear over the base ring in the module variable. -/
  smul_smul_left (n i : ι) (X : Cᵒᵖ) (r : R.obj X) (x : (Q n).obj X) (y : (P i).obj X) :
    smul n i X (r • x) y = r • smul n i X x y
  /-- The action is linear over the base ring in the algebra variable. -/
  smul_smul_right (n i : ι) (X : Cᵒᵖ) (r : R.obj X) (x : (Q n).obj X) (y : (P i).obj X) :
    smul n i X x (r • y) = r • smul n i X x y
  /-- The action commutes with restriction. -/
  smul_naturality (n i : ι) {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : (Q n).obj X) (y : (P i).obj X) :
    sectionRestrict (Q (n + i)) f (smul n i X x y) =
      smul n i Y (sectionRestrict (Q n) f x) (sectionRestrict (P i) f y)
  /-- The action is associative. -/
  smul_mul (n i j : ι) (X : Cᵒᵖ) (x : (Q n).obj X) (y : (P i).obj X) (z : (P j).obj X) :
    HEq (smul (n + i) j X (smul n i X x y) z) (smul n (i + j) X x ((A.mul i j).app X y z))
  /-- The unit of the algebra acts as the identity. -/
  smul_one (n : ι) (X : Cᵒᵖ) (x : (Q n).obj X) : HEq (smul n 0 X x (A.one.eval X)) x

namespace GradedModule

variable {A : GradedAlgebra P} {Q : ι → PresheafOfModules.{w} R} (M : GradedModule A Q)

/-- The action of homogeneous sections, from the left. -/
@[instance_reducible]
def gsmul (X : Cᵒᵖ) :
    GradedMonoid.GSMul (fun i ↦ ((P i).obj X : Type w)) (fun n ↦ ((Q n).obj X : Type w)) :=
  ⟨fun {i n} y x ↦ M.smul n i X x y⟩

omit [DecidableEq ι] in
/-- The action respects equalities of degrees. -/
theorem heq_smul_congr {n i j : ι} (e : i = j) (X : Cᵒᵖ) (x : (Q n).obj X) {y : (P i).obj X}
    {z : (P j).obj X} (h : HEq y z) : HEq (M.smul n i X x y) (M.smul n j X x z) := by
  subst e
  rw [eq_of_heq h]

/-- The homogeneous sections over an object as a graded module. -/
@[instance_reducible]
def gmodule [A.IsCommutative] (X : Cᵒᵖ) :
    letI := A.gring X
    DirectSum.Gmodule (fun i ↦ ((P i).obj X : Type w)) (fun n ↦ ((Q n).obj X : Type w)) :=
  letI _gr := A.gring X
  letI _gs := M.gsmul X
  { _gs with
    one_smul := fun b ↦ Sigma.ext (add_zero b.1) (M.smul_one b.1 X b.2)
    mul_smul := fun a a' b ↦
      Sigma.ext (by
          change b.1 + (a.1 + a'.1) = b.1 + a'.1 + a.1
          rw [add_comm a.1 a'.1, add_assoc])
        (HEq.trans
          (M.heq_smul_congr (add_comm a.1 a'.1) X b.2
            (GradedAlgebra.IsCommutative.mul_comm a.1 a'.1 X a.2 a'.2))
          (M.smul_mul b.1 a'.1 a.1 X b.2 a'.2 a.2).symm)
    smul_add := fun {i j} a y z ↦ map_add ((M.smul j i X).flip a) y z
    smul_zero := fun {i j} a ↦ map_zero ((M.smul j i X).flip a)
    add_smul := fun {i j} a a' y ↦ map_add (M.smul j i X y) a a'
    zero_smul := fun {i j} y ↦ map_zero (M.smul j i X y) }

/-- The direct sum of the homogeneous sections over an object. -/
def Total (_M : GradedModule A Q) (X : Cᵒᵖ) : Type w := DirectSumType Q X

/-- The direct sum is an abelian group. -/
noncomputable instance (X : Cᵒᵖ) : AddCommGroup (M.Total X) :=
  inferInstanceAs (AddCommGroup (DirectSumType Q X))

/-- The direct sum is a module over the base ring. -/
noncomputable instance (X : Cᵒᵖ) : Module (R.obj X) (M.Total X) :=
  inferInstanceAs (Module (R.obj X) (DirectSumType Q X))

/-- The direct sum of a graded module is a module over the direct sum of the algebra. -/
noncomputable instance moduleTotal [A.IsCommutative] (X : Cᵒᵖ) :
    Module (A.Total X) (M.Total X) :=
  letI _gr := A.gring X
  letI _gm := M.gmodule X
  inferInstanceAs (Module (DirectSum ι fun i ↦ ((P i).obj X : Type w))
    (DirectSum ι fun n ↦ ((Q n).obj X : Type w)))

/-! ### Homogeneous sections of the total module -/

/-- A homogeneous section as an element of the direct sum. -/
def incl {X : Cᵒᵖ} (n : ι) (x : (Q n).obj X) : M.Total X := DirectSum.of _ n x

/-- `incl` is linear. -/
lemma incl_smul {X : Cᵒᵖ} (n : ι) (r : R.obj X) (x : (Q n).obj X) :
    M.incl n (r • x) = r • M.incl n x := DirectSum.of_smul _ _ _ _

/-- The homogeneous sections generate the direct sum. -/
lemma incl_induction {X : Cᵒᵖ} {motive : M.Total X → Prop} (m : M.Total X) (zero : motive 0)
    (incl : ∀ (n : ι) (x : (Q n).obj X), motive (M.incl n x))
    (add : ∀ m m', motive m → motive m' → motive (m + m')) : motive m :=
  DirectSum.induction_on (β := fun n ↦ ((Q n).obj X : Type w)) m zero incl add

/-- Induction on two elements of direct sums by their homogeneous parts. -/
private theorem smul_induction {X : Cᵒᵖ} {motive : A.Total X → M.Total X → Prop}
    (a : A.Total X) (m : M.Total X) (zero_left : ∀ m, motive 0 m) (zero_right : ∀ a, motive a 0)
    (add_left : ∀ a a' m, motive a m → motive a' m → motive (a + a') m)
    (add_right : ∀ a m m', motive a m → motive a m' → motive a (m + m'))
    (incl : ∀ (i : ι) (y : (P i).obj X) (n : ι) (x : (Q n).obj X),
      motive (A.incl i y) (M.incl n x)) : motive a m := by
  induction a using A.incl_induction with
  | zero => exact zero_left m
  | incl i y =>
    induction m using M.incl_induction with
    | zero => exact zero_right _
    | incl n x => exact incl i y n x
    | add m m' hm hm' => exact add_right _ _ _ hm hm'
  | add a a' ha ha' => exact add_left _ _ _ ha ha'

variable [A.IsCommutative]

/-- The action on homogeneous sections in the direct sum is the graded action. -/
lemma incl_smul_incl {X : Cᵒᵖ} (i n : ι) (y : (P i).obj X) (x : (Q n).obj X) :
    A.incl i y • M.incl n x = M.incl (n + i) (M.smul n i X x y) := by
  let _gr := A.gring X
  let _gm := M.gmodule (A := A) (Q := Q) X
  change (DirectSum.of (fun k ↦ ((P k).obj X : Type w)) i y) •
      (DirectSum.of (fun k ↦ ((Q k).obj X : Type w)) n x) = _
  exact (DirectSum.Gmodule.of_smul_of ..)

/-- The two scalar actions on the direct sum are compatible. -/
lemma smul_smul_eq {X : Cᵒᵖ} (r : R.obj X) (a : A.Total X) (m : M.Total X) :
    (r • a) • m = r • (a • m) := by
  induction a, m using M.smul_induction with
  | incl i y n x =>
    rw [← A.incl_smul, M.incl_smul_incl, M.incl_smul_incl, M.smul_smul_right, M.incl_smul]
  | _ => simp [add_smul, *]

/-! ### The total module as a presheaf of modules over the ungraded realization -/

/-- The restriction of the direct sum. -/
noncomputable def totalRestrict {X Y : Cᵒᵖ} (f : X ⟶ Y) : M.Total X →+ M.Total Y :=
  directSumRestrict Q f

omit [A.IsCommutative] in
/-- `incl` commutes with restriction. -/
@[simp]
lemma totalRestrict_incl {X Y : Cᵒᵖ} (f : X ⟶ Y) (n : ι) (x : (Q n).obj X) :
    M.totalRestrict f (M.incl n x) = M.incl n (sectionRestrict (Q n) f x) :=
  directSumRestrict_of Q f n x

/-- The restriction of the direct sum is semilinear. -/
lemma totalRestrict_smul {X Y : Cᵒᵖ} (f : X ⟶ Y) (a : A.Total X) (m : M.Total X) :
    M.totalRestrict f (a • m) = A.totalRestrict f a • M.totalRestrict f m := by
  induction a, m using M.smul_induction with
  | incl i y n x =>
    rw [M.incl_smul_incl, M.totalRestrict_incl, A.totalRestrict_incl, M.totalRestrict_incl,
      M.incl_smul_incl, M.smul_naturality]
  | _ => simp [add_smul, *]

/-- The presheaf of modules `U ↦ ⨁ n, M_n(U)`. -/
noncomputable def totalPresheafMod : PresheafOfModules.{w} A.totalPresheaf :=
  @PresheafOfModules.ofPresheaf C _ A.totalPresheaf (directSumAb Q)
    (fun X ↦ inferInstanceAs (Module (A.Total X) (M.Total X)))
    (fun _ _ f a m ↦ M.totalRestrict_smul f a m)

/-! ### The universal property -/

variable {T : PresheafOfModules.{w} A.totalPresheaf}

/-! ### Finite type -/

section FiniteType

variable (J : GrothendieckTopology C)

/-- Each homogeneous section is locally a linear combination of the homogeneous sections `s a`. -/
def GeneratesHomogeneous {U : C} {k : ℕ} (d : Fin k → ι) (s : ∀ a, (Q (d a)).obj (op U)) : Prop :=
  ∀ (n : ι) (V : C) (f : V ⟶ U) (x : (Q n).obj (op V)),
    ∃ S : Sieve V, S ∈ J V ∧ ∀ (W : C) (g : W ⟶ V), S g →
      ∃ c : Fin k → A.Total (op W),
        ∑ a, c a • M.totalRestrict (g ≫ f).op (M.incl (d a) (s a)) =
          M.totalRestrict g.op (M.incl n x)

/-- If the `s a` generate the homogeneous sections, then each section of the direct sum is locally a
linear combination of them. -/
theorem exists_sieve_combination {U : C} {k : ℕ} {d : Fin k → ι} {s : ∀ a, (Q (d a)).obj (op U)}
    (hs : M.GeneratesHomogeneous J d s) (V : C) (f : V ⟶ U) (t : M.Total (op V)) :
    ∃ S : Sieve V, S ∈ J V ∧ ∀ (W : C) (g : W ⟶ V), S g →
      ∃ c : Fin k → A.Total (op W),
        ∑ a, c a • M.totalRestrict (g ≫ f).op (M.incl (d a) (s a)) =
          M.totalRestrict g.op t := by
  induction t using M.incl_induction with
  | zero => exact ⟨⊤, J.top_mem V, fun W _ _ ↦ ⟨0, by simp⟩⟩
  | incl n x => exact hs n V f x
  | add t t' ht ht' =>
    obtain ⟨S, hS, hc⟩ := ht
    obtain ⟨S', hS', hc'⟩ := ht'
    refine ⟨S ⊓ S', J.intersection_covering hS hS', fun W g hg ↦ ?_⟩
    obtain ⟨c, hcw⟩ := hc W g hg.1
    obtain ⟨c', hcw'⟩ := hc' W g hg.2
    exact ⟨c + c', by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hcw, hcw', map_add]⟩

/-- If the `s a` generate the homogeneous sections, then they generate the direct sum. -/
theorem generates_totalPresheafMod {U : C} {k : ℕ} (d : Fin k → ι)
    (s : ∀ a, (Q (d a)).obj (op U)) (hs : M.GeneratesHomogeneous J d s) :
    PresheafOfModules.Generates J M.totalPresheafMod (fun a ↦ M.incl (d a) (s a)) :=
  fun V f t ↦ M.exists_sieve_combination J hs V f t

/-- The direct sum of a graded module of finite type is of finite type. -/
theorem isFiniteType_totalPresheafMod
    (h : ∃ (I : Type u) (U : I → C), J.CoversTop U ∧
      ∀ i, ∃ (k : ℕ) (d : Fin k → ι) (s : ∀ a, (Q (d a)).obj (op (U i))),
        M.GeneratesHomogeneous J d s) :
    PresheafOfModules.IsFiniteType J M.totalPresheafMod := by
  obtain ⟨I, U, hU, hgen⟩ := h
  refine ⟨I, U, hU, fun i ↦ ?_⟩
  obtain ⟨k, d, s, hs⟩ := hgen i
  exact ⟨k, fun a ↦ M.incl (d a) (s a), M.generates_totalPresheafMod J d s hs⟩

end FiniteType

end GradedModule

end GradedCommutative

/-! ### The structure map -/

section StructureMap

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}} {ι : Type} [DecidableEq ι]
  [AddCommMonoid ι] {P : ι → PresheafOfModules.{w} R} {A : GradedAlgebra P}
  [A.IsCommutative] {Q : ι → PresheafOfModules.{w} R} (M : GradedModule A Q)

/-- The base ring acts on the direct sum through the direct sum of the algebra. -/
lemma GradedModule.structureMap_smul {X : Cᵒᵖ} (r : R.obj X) (m : M.Total X) :
    A.structureMap X r • m = r • m := by
  change (r • (1 : A.Total X)) • m = r • m
  rw [M.smul_smul_eq, one_smul]

end StructureMap

end DCAG

namespace SheafOfModules

open CategoryTheory

universe v' u'

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- The graded module of presheaves of modules of a graded module over a sheaf of graded algebras.
-/
def GradedModule.toPresheafGradedModule {A : GradedAlgebra.{w, w} R}
    (M : GradedModule.{w, w, w} A) :
    DCAG.GradedModule A.toPresheafGradedAlgebra (fun n : ℤ ↦ (M.piece n).val) where
  smul := M.smul
  smul_smul_left := M.smul_smul_left
  smul_smul_right := M.smul_smul_right
  smul_naturality := M.smul_naturality
  smul_mul := M.smul_mul
  smul_one := M.smul_one

/-- The products of homogeneous sections commute. -/
abbrev GradedAlgebra.IsCommutative (A : GradedAlgebra.{w, w} R) : Prop :=
  A.toPresheafGradedAlgebra.IsCommutative

section Ungraded

variable [HasSheafify J RingCat.{w}] [J.WEqualsLocallyBijective RingCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A : GradedAlgebra.{w, w} R} [A.IsCommutative] (M : GradedModule.{w, w, w} A)

/-- The sheafification of the direct sum of a graded module, as a module over the sheaf of rings of
`A`. -/
noncomputable def GradedModule.ungradedSheaf : SheafOfModules.{w} A.ungradedSheaf :=
  (PresheafOfModules.sheafification (A.toPresheafGradedAlgebra.toTotalSheaf J)).obj
    M.toPresheafGradedModule.totalPresheafMod

/-- The morphism from the direct sum to its sheafification. -/
noncomputable def GradedModule.toUngradedSheaf :
    M.toPresheafGradedModule.totalPresheafMod ⟶
      (PresheafOfModules.restrictScalars (A.toPresheafGradedAlgebra.toTotalSheaf J)).obj
        ((SheafOfModules.forget A.ungradedSheaf).obj M.ungradedSheaf) :=
  (PresheafOfModules.sheafificationAdjunction
    (A.toPresheafGradedAlgebra.toTotalSheaf J)).unit.app _

/-- A homogeneous section as a section of the sheafified direct sum. -/
noncomputable def GradedModule.ungradedIncl {X : Cᵒᵖ} (n : ℤ) (x : (M.piece n).val.obj X) :
    (M.ungradedSheaf.val.obj X : Type w) :=
  M.toUngradedSheaf.app X (M.toPresheafGradedModule.incl n x)

end Ungraded

end SheafOfModules
