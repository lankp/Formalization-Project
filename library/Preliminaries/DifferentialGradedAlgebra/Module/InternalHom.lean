/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/InternalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Endomorphism.BimoduleTotalization
public import Preliminaries.DifferentialGradedAlgebra.Module.HomTotal
public import Preliminaries.Tags.StacksAttribute

/-!
# The internal hom of a bimodule

Let `N` be a differential graded `(A, B)`-bimodule and `P` a right differential graded `B`-module.
The homogeneous right `B`-linear maps `N → P` form a right differential graded `A`-module
`Hom^•_B(N, P)`, on which `A` acts through its action on `N`. There is an isomorphism
`Hom^•_B(N, P)[k] ≅ Hom^•_B(N, P[k])` without signs.

## Main definitions

* `DifferentialGradedModule.HomModuleData`: a presentation of `Hom^•_B(N, P)`

## Main results

* `DifferentialGradedModule.shiftHomModuleIso`: the isomorphism with the shift

## References

* [Stacks Project, Tag 0FQR](https://stacks.math.columbia.edu/tag/0FQR)
-/

@[expose] public section

open CategoryTheory CochainComplex.HomComplex

namespace DifferentialGradedModule

universe u

variable {R : Type u} [CommRing R]
variable (A B : DifferentialGradedAlgebra.{u, u} R)
variable (N P : DifferentialGradedModule.{u, u, u} B)
variable (L : BimoduleStructure A B N)

/-- The left action of `A` on `N` commutes with the right action of `B`. -/
private theorem leftActionTotal_op_smul {m : ℤ} (a : A.grading m) (b : B.A) (y : N.M) :
    DifferentialGraded.leftActionTotal A B N L.1 (a : A.A) (MulOpposite.op b • y) =
      MulOpposite.op b • DifferentialGraded.leftActionTotal A B N L.1 (a : A.A) y := by
  induction b using DirectSum.Decomposition.inductionOn B.grading with
  | zero => simp
  | @homogeneous q b => exact DifferentialGraded.leftActionTotal_commutes A B N L.1 L.2 a b y
  | add b c hb hc =>
    simp only [MulOpposite.op_add, add_smul, map_add, hb, hc]

private theorem leftActionTotal_mul_comp {m n : ℤ} (a : A.grading m) (b : A.grading n) :
    DifferentialGraded.leftActionTotal A B N L.1 ((a : A.A) * (b : A.A)) =
      (DifferentialGraded.leftActionTotal A B N L.1 (a : A.A)).comp
        (DifferentialGraded.leftActionTotal A B N L.1 (b : A.A)) := by
  rw [DifferentialGraded.leftActionTotal_mul A B N L.1 a b,
    DifferentialGraded.leftActionTotal_apply A B N L.1 m a,
    DifferentialGraded.leftActionTotal_apply A B N L.1 n b, Module.End.mul_eq_comp]

/-- Precomposition with the left action of a homogeneous `a : A^m`, as an `R`-linear map from
degree-`n` to degree-`n + m` homogeneous right-`B`-linear maps. -/
private noncomputable def homPrecomp (n m : ℤ) (a : A.grading m) :
    HomogeneousMap B N P n →ₗ[R] HomogeneousMap B N P (n + m) where
  toFun f := ⟨f.1.comp (DifferentialGraded.leftActionTotal A B N L.1 (a : A.A)), by
    refine ⟨fun i x hx ↦ ?_, fun b x ↦ ?_⟩
    · change f.1 (DifferentialGraded.leftActionTotal A B N L.1 (a : A.A) x) ∈
        P.grading (i + (n + m))
      have hdeg : i + m + n = i + (n + m) := by lia
      simpa only [hdeg] using
        f.2.1 (i + m) _ (DifferentialGraded.leftActionTotal_apply_mem A B N L.1 a ⟨x, hx⟩)
    · change f.1 (DifferentialGraded.leftActionTotal A B N L.1 (a : A.A)
          (MulOpposite.op b • x)) =
        MulOpposite.op b • f.1 (DifferentialGraded.leftActionTotal A B N L.1 (a : A.A) x)
      rw [leftActionTotal_op_smul A B N L a b x, f.2.2 b]⟩
  map_add' f g := by
    apply Subtype.ext
    ext x
    simp [LinearMap.comp_apply]
  map_smul' r f := by
    apply Subtype.ext
    ext x
    simp [LinearMap.comp_apply]

private noncomputable def homPrecompₗ (n m : ℤ) :
    A.grading m →ₗ[R] (HomogeneousMap B N P n →ₗ[R] HomogeneousMap B N P (n + m)) where
  toFun a := homPrecomp A B N P L n m a
  map_add' a b := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    ext x
    change f.1 (DifferentialGraded.leftActionTotal A B N L.1 ((a + b : A.grading m) : A.A) x) =
      f.1 (DifferentialGraded.leftActionTotal A B N L.1 (a : A.A) x) +
        f.1 (DifferentialGraded.leftActionTotal A B N L.1 (b : A.A) x)
    rw [Submodule.coe_add, map_add]
    simp
  map_smul' r a := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    ext x
    change f.1 (DifferentialGraded.leftActionTotal A B N L.1 ((r • a : A.grading m) : A.A) x) =
      r • f.1 (DifferentialGraded.leftActionTotal A B N L.1 (a : A.A) x)
    rw [SetLike.val_smul, map_smul]
    simp

private noncomputable def homActionHomogeneous (m : ℤ) (a : A.grading m) :
    HomTotal B N P →ₗ[R] HomTotal B N P :=
  DirectSum.toModule R ℤ (HomTotal B N P) fun n ↦
    (DirectSum.lof R ℤ (fun n ↦ HomogeneousMap B N P n) (n + m)).comp
      (homPrecomp A B N P L n m a)

private theorem homActionHomogeneous_of (n m : ℤ) (a : A.grading m)
    (f : HomogeneousMap B N P n) :
    homActionHomogeneous A B N P L m a (DirectSum.of (fun n ↦ HomogeneousMap B N P n) n f) =
      DirectSum.of (fun n ↦ HomogeneousMap B N P n) (n + m)
        (homPrecomp A B N P L n m a f) := by
  change (DirectSum.toModule R ℤ (HomTotal B N P) fun i ↦
    (DirectSum.lof R ℤ (fun j ↦ HomogeneousMap B N P j) (i + m)).comp
      (homPrecomp A B N P L i m a))
      (DirectSum.lof R ℤ (fun i ↦ HomogeneousMap B N P i) n f) = _
  rw [DirectSum.toModule_lof]
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of]

private noncomputable def homActionHomogeneousₗ (m : ℤ) :
    A.grading m →ₗ[R] (HomTotal B N P →ₗ[R] HomTotal B N P) where
  toFun := homActionHomogeneous A B N P L m
  map_add' a b := by
    refine DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun f ↦ ?_
    change homActionHomogeneous A B N P L m (a + b) (DirectSum.of _ n f) =
      homActionHomogeneous A B N P L m a (DirectSum.of _ n f) +
        homActionHomogeneous A B N P L m b (DirectSum.of _ n f)
    rw [homActionHomogeneous_of, homActionHomogeneous_of, homActionHomogeneous_of, ← map_add]
    exact congrArg _ (LinearMap.congr_fun ((homPrecompₗ A B N P L n m).map_add a b) f)
  map_smul' r a := by
    refine DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun f ↦ ?_
    change homActionHomogeneous A B N P L m (r • a) (DirectSum.of _ n f) =
      r • homActionHomogeneous A B N P L m a (DirectSum.of _ n f)
    rw [homActionHomogeneous_of, homActionHomogeneous_of, ← DirectSum.of_smul]
    exact congrArg _ (LinearMap.congr_fun ((homPrecompₗ A B N P L n m).map_smul r a) f)

/-- The right action of `A` on `Hom^•_B(N, P)`, as an `R`-linear map into endomorphisms. -/
private noncomputable def homAction : A.A →ₗ[R] (HomTotal B N P →ₗ[R] HomTotal B N P) :=
  (DirectSum.toModule R ℤ (HomTotal B N P →ₗ[R] HomTotal B N P) fun m ↦
    homActionHomogeneousₗ A B N P L m).comp
    (DirectSum.decomposeLinearEquiv A.grading).toLinearMap

private theorem homAction_of_grading (m : ℤ) (a : A.grading m) :
    homAction A B N P L (a : A.A) = homActionHomogeneous A B N P L m a := by
  apply LinearMap.ext
  intro x
  simp only [homAction, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [DirectSum.decomposeLinearEquiv_apply_coe]
  change (DirectSum.toModule R ℤ (HomTotal B N P →ₗ[R] HomTotal B N P)
    (fun i ↦ homActionHomogeneousₗ A B N P L i)
    (DirectSum.lof R ℤ (fun i ↦ A.grading i) m a)) x = _
  exact LinearMap.congr_fun
    (DirectSum.toModule_lof R (φ := fun i ↦ homActionHomogeneousₗ A B N P L i) m a) x

/-- Homogeneous maps of equal degrees with the same underlying map have equal images in the
direct sum. -/
private theorem of_eq_of_val_eq {i j : ℤ} (h : i = j) (f : HomogeneousMap B N P i)
    (g : HomogeneousMap B N P j) (hv : f.1 = g.1) :
    DirectSum.of (fun n ↦ HomogeneousMap B N P n) i f =
      DirectSum.of (fun n ↦ HomogeneousMap B N P n) j g :=
  DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext h (homogeneousMap_heq_of_val_eq h f g hv))

private theorem homAction_one : homAction A B N P L 1 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  induction x using DirectSum.induction_on with
  | zero => simp [homAction]
  | add x y hx hy => simp [hx, hy]
  | of n f =>
    rw [homAction_of_grading A B N P L 0 ⟨1, SetLike.one_mem_graded A.grading⟩,
      homActionHomogeneous_of]
    refine of_eq_of_val_eq B N P (add_zero n) _ _ ?_
    ext x
    simp [homPrecomp, DifferentialGraded.leftActionTotal_one A B N L.1]

private theorem homAction_mul_homogeneous (m n : ℤ) (a : A.grading m) (b : A.grading n) :
    homAction A B N P L ((a : A.A) * (b : A.A)) =
      (homAction A B N P L (b : A.A)).comp (homAction A B N P L (a : A.A)) := by
  apply LinearMap.ext
  intro z
  induction z using DirectSum.induction_on with
  | zero => simp
  | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
  | of q f =>
    rw [homAction_of_grading A B N P L (m + n)
      ⟨(a : A.A) * (b : A.A), SetLike.mul_mem_graded a.property b.property⟩,
      homActionHomogeneous_of, homAction_of_grading A B N P L n b, LinearMap.comp_apply,
      homAction_of_grading A B N P L m a, homActionHomogeneous_of, homActionHomogeneous_of]
    refine of_eq_of_val_eq B N P (by lia) _ _ ?_
    apply LinearMap.ext
    intro x
    change (f.1.comp (DifferentialGraded.leftActionTotal A B N L.1
        ((⟨(a : A.A) * (b : A.A), SetLike.mul_mem_graded a.property b.property⟩ :
          A.grading (m + n)) : A.A))) x =
      ((f.1.comp (DifferentialGraded.leftActionTotal A B N L.1 (a : A.A))).comp
        (DifferentialGraded.leftActionTotal A B N L.1 (b : A.A))) x
    rw [show ((⟨(a : A.A) * (b : A.A), SetLike.mul_mem_graded a.property b.property⟩ :
        A.grading (m + n)) : A.A) = (a : A.A) * (b : A.A) from rfl,
      leftActionTotal_mul_comp A B N L a b]
    simp [LinearMap.comp_assoc]

private theorem homAction_mul (a b : A.A) :
    homAction A B N P L (a * b) =
      (homAction A B N P L b).comp (homAction A B N P L a) := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp [homAction]
  | add a₁ a₂ ha₁ ha₂ =>
    simp only [map_add, add_mul]
    rw [ha₁, ha₂]
    simp [LinearMap.comp_add]
  | homogeneous a =>
    induction b using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp [homAction]
    | add b₁ b₂ hb₁ hb₂ =>
      simp only [map_add, mul_add]
      rw [hb₁, hb₂]
      simp [LinearMap.add_comp]
    | homogeneous b => exact homAction_mul_homogeneous A B N P L _ _ a b

/-- The right action of `A` on `Hom^•_B(N, P)`, as a ring homomorphism from the opposite
algebra. -/
private noncomputable def homActionRingHom :
    MulOpposite A.A →+* Module.End R (HomTotal B N P) where
  toFun a := homAction A B N P L (MulOpposite.unop a)
  map_zero' := by simp [homAction]
  map_add' a b := by
    change homAction A B N P L (MulOpposite.unop (a + b)) = _
    rw [MulOpposite.unop_add]
    exact (homAction A B N P L).map_add _ _
  map_one' := by
    change homAction A B N P L (1 : A.A) = 1
    exact homAction_one ..
  map_mul' a b := by
    change homAction A B N P L (MulOpposite.unop (a * b)) = _
    rw [MulOpposite.unop_mul]
    exact homAction_mul A B N P L (MulOpposite.unop b) (MulOpposite.unop a)

private theorem homPrecomp_differential (n m : ℤ) (a : A.grading m)
    (f : HomogeneousMap B N P n) :
    homogeneousMapCongr (show n + m + 1 = n + (m + 1) by lia)
        (homogeneousMapDifferential B (homPrecomp A B N P L n m a f)) =
      homogeneousMapCongr (show n + 1 + m = n + (m + 1) by lia)
          (homPrecomp A B N P L (n + 1) m a (homogeneousMapDifferential B f)) +
        DifferentialGraded.gradedSign R n •
          homogeneousMapCongr (show n + (m + 1) = n + (m + 1) from rfl)
            (homPrecomp A B N P L n (m + 1) ⟨A.d a, A.d_mem m a a.property⟩ f) := by
  apply Subtype.ext
  ext x
  change P.d (f.1 (DifferentialGraded.leftActionTotal A B N L.1 (a : A.A) x)) -
      DifferentialGraded.gradedSign R (n + m) •
        f.1 (DifferentialGraded.leftActionTotal A B N L.1 (a : A.A) (N.d x)) =
    (P.d (f.1 (DifferentialGraded.leftActionTotal A B N L.1 (a : A.A) x)) -
      DifferentialGraded.gradedSign R n •
        f.1 (N.d (DifferentialGraded.leftActionTotal A B N L.1 (a : A.A) x))) +
      DifferentialGraded.gradedSign R n •
        f.1 (DifferentialGraded.leftActionTotal A B N L.1 (A.d a) x)
  rw [DifferentialGraded.leftActionTotal_leibniz A B N L.1 a x, map_add, map_zsmul,
    DifferentialGraded.gradedSign_add, ← Int.cast_smul_eq_zsmul R,
    DifferentialGraded.intCast_negOnePow]
  module

private theorem homTotal_leibniz_of (n m : ℤ) (f : HomogeneousMap B N P n) (a : A.grading m) :
    homTotalDifferential N P (homAction A B N P L (a : A.A)
        (DirectSum.of (fun j ↦ HomogeneousMap B N P j) n f)) =
      homAction A B N P L (a : A.A) (homTotalDifferential N P
          (DirectSum.of (fun j ↦ HomogeneousMap B N P j) n f)) +
        (n.negOnePow : ℤ) • homAction A B N P L (A.d a)
          (DirectSum.of (fun j ↦ HomogeneousMap B N P j) n f) := by
  have hda : ((⟨A.d a, A.d_mem m a a.property⟩ : A.grading (m + 1)) : A.A) = A.d a := rfl
  rw [← hda]
  simp only [homAction_of_grading A B N P L m a,
    homAction_of_grading A B N P L (m + 1) ⟨A.d a, A.d_mem m a a.property⟩,
    homActionHomogeneous_of, homTotalDifferential_of]
  have h := homPrecomp_differential A B N P L n m a f
  rw [← DifferentialGraded.intCast_negOnePow (R := R) n,
    homogeneousMap_intCast_smul (n.negOnePow : ℤ)] at h
  have hL : n + m + 1 = n + (m + 1) := by lia
  have hF : n + 1 + m = n + (m + 1) := by lia
  have hleft := of_eq_of_val_eq B N P hL.symm
    (homogeneousMapCongr hL (homogeneousMapDifferential B (homPrecomp A B N P L n m a f)))
    (homogeneousMapDifferential B (homPrecomp A B N P L n m a f)) rfl
  have hfirst := of_eq_of_val_eq B N P hF.symm
    (homogeneousMapCongr hF
      (homPrecomp A B N P L (n + 1) m a (homogeneousMapDifferential B f)))
    (homPrecomp A B N P L (n + 1) m a (homogeneousMapDifferential B f)) rfl
  calc
    _ = DirectSum.of (fun j ↦ HomogeneousMap B N P j) (n + (m + 1))
        (homogeneousMapCongr hL
          (homogeneousMapDifferential B (homPrecomp A B N P L n m a f))) := hleft.symm
    _ = DirectSum.of (fun j ↦ HomogeneousMap B N P j) (n + (m + 1))
          (homogeneousMapCongr hF
            (homPrecomp A B N P L (n + 1) m a (homogeneousMapDifferential B f))) +
        (n.negOnePow : ℤ) • DirectSum.of (fun j ↦ HomogeneousMap B N P j) (n + (m + 1))
          (homogeneousMapCongr (show n + (m + 1) = n + (m + 1) from rfl)
            (homPrecomp A B N P L n (m + 1) ⟨A.d a, A.d_mem m a a.property⟩ f)) := by
      simpa only [map_add, DirectSum.of_smul] using
        congrArg (DirectSum.of (fun j ↦ HomogeneousMap B N P j) (n + (m + 1))) h
    _ = _ := by rw [hfirst]; rfl

private theorem homAction_mem (n m : ℤ) (x : HomTotal B N P) (a : A.A)
    (hx : x ∈ DirectSum.rangeGrading R (fun n ↦ HomogeneousMap B N P n) n)
    (ha : a ∈ A.grading m) :
    homAction A B N P L a x ∈
      DirectSum.rangeGrading R (fun n ↦ HomogeneousMap B N P n) (n + m) := by
  obtain ⟨f, rfl⟩ := hx
  have ha' : (((⟨a, ha⟩ : A.grading m) : A.A)) = a := rfl
  rw [DirectSum.lof_eq_of, ← ha', homAction_of_grading A B N P L m ⟨a, ha⟩,
    homActionHomogeneous_of]
  exact ⟨homPrecomp A B N P L n m ⟨a, ha⟩ f,
    DirectSum.lof_eq_of R ℤ (fun n ↦ HomogeneousMap B N P n) (n + m) _⟩

private theorem homAction_leibniz (n m : ℤ) (x : HomTotal B N P) (a : A.A)
    (hx : x ∈ DirectSum.rangeGrading R (fun n ↦ HomogeneousMap B N P n) n)
    (ha : a ∈ A.grading m) :
    homTotalDifferential N P (homAction A B N P L a x) =
      homAction A B N P L a (homTotalDifferential N P x) +
        (n.negOnePow : ℤ) • homAction A B N P L (A.d a) x := by
  obtain ⟨f, rfl⟩ := hx
  rw [DirectSum.lof_eq_of]
  exact homTotal_leibniz_of A B N P L n m f ⟨a, ha⟩

/-- The graded module `⨁_n Hom^n_B(N, P)` of homogeneous right-`B`-linear maps, as a right
differential graded `A`-module: `A` acts by precomposition with its left action on `N`. -/
@[implicit_reducible]
private noncomputable def homModule : DifferentialGradedModule.{u, u, u} A :=
  letI : Module (MulOpposite A.A) (HomTotal B N P) :=
    Module.compHom _ (homActionRingHom A B N P L)
  letI : IsScalarTower R (MulOpposite A.A) (HomTotal B N P) := by
    refine ⟨?_⟩
    intro r a x
    change homAction A B N P L (MulOpposite.unop (r • a)) x =
      r • homAction A B N P L (MulOpposite.unop a) x
    exact LinearMap.congr_fun ((homAction A B N P L).map_smul r (MulOpposite.unop a)) x
  { M := HomTotal B N P
    grading := DirectSum.rangeGrading R fun n ↦ HomogeneousMap B N P n
    decomposition := DirectSum.rangeGradingDecomposition R _
    smul_mem := fun n m x a hx ha ↦ homAction_mem A B N P L n m x a hx ha
    d := homTotalDifferential N P
    d_comp_d := homTotalDifferential_comp_self N P
    d_mem := fun n x hx ↦ homTotalDifferential_mem n x hx
    leibniz := fun n m x a hx ha ↦ homAction_leibniz A B N P L n m x a hx ha }

/-- A presentation of `Hom^•_B(N, P)`: a right differential graded `A`-module whose part of degree
`n` is identified with the homogeneous right `B`-linear maps `N → P` of degree `n`, compatibly with
the differentials and with the action of `A` on `N`. -/
structure HomModuleData (A B : DifferentialGradedAlgebra.{u, u} R)
    (N P : DifferentialGradedModule.{u, u, u} B) (L : BimoduleStructure A B N) where
  /-- The underlying right differential graded `A`-module. -/
  module : DifferentialGradedModule.{u, u, u} A
  /-- Its degree-`n` piece is the degree-`n` homogeneous right-`B`-linear maps `N → P`. -/
  homogeneousEquiv (n : ℤ) : module.grading n ≃ₗ[R] HomogeneousMap B N P n
  /-- The differential is the differential of the differential graded category of right
  differential graded `B`-modules. -/
  map_d (n : ℤ) (f : module.grading n) :
    homogeneousEquiv (n + 1) (module.gradedDifferential n f) =
      homogeneousMapDifferential B (homogeneousEquiv n f)
  /-- The right action of a homogeneous element of `A` is precomposition with its left action
  on `N`. -/
  map_smul (n m p : ℤ) (f : module.grading n) (a : A.grading m) (x : N.grading p) :
    ((homogeneousEquiv (n + m)
        ⟨MulOpposite.op (a : A.A) • (f : module.M),
          module.smul_mem n m (f : module.M) (a : A.A) f.property a.property⟩).1 x) =
      (homogeneousEquiv n f).1
        ((show N.grading (p + m) from (L.1.action m a).v p (p + m) (by lia) x) : N.M)

section HomModuleData

variable {A B N P L} (H : HomModuleData A B N P L) {i j : ℤ}

/-- The homogeneous map that corresponds to a homogeneous element of a presentation of the internal
hom does not depend on which of two equal degrees is used. -/
theorem homogeneousEquiv_val_apply_congr (hij : i = j) (f : H.module.grading i)
    (g : H.module.grading j) (hfg : (f : H.module.M) = (g : H.module.M)) (x : N.M) :
    (H.homogeneousEquiv i f).1 x = (H.homogeneousEquiv j g).1 x := by
  subst hij
  obtain rfl : f = g := Subtype.ext hfg
  rfl

/-- Two homogeneous elements of a presentation of the internal hom are equal if the corresponding
maps agree on the homogeneous elements of `N`. -/
theorem HomModuleData.coe_eq_of_homogeneousEquiv (hij : i = j) (f : H.module.grading i)
    (g : H.module.grading j)
    (h : ∀ (k : ℤ) (x : N.grading k),
      (H.homogeneousEquiv i f).1 x = (H.homogeneousEquiv j g).1 x) :
    (f : H.module.M) = g := by
  subst hij
  exact congrArg Subtype.val ((H.homogeneousEquiv i).injective (homogeneousMap_ext h))

/-- Homogeneous maps that are equal as linear maps give the same element of a presentation of the
internal hom. -/
theorem HomModuleData.coe_homogeneousEquiv_symm_congr (hij : i = j) (f : HomogeneousMap B N P i)
    (g : HomogeneousMap B N P j) (hfg : f.1 = g.1) :
    ((H.homogeneousEquiv i).symm f : H.module.M) = (H.homogeneousEquiv j).symm g := by
  subst hij
  rw [Subtype.ext hfg]

/-- The element that corresponds to the differential of a homogeneous map `f` is the differential
of the element that corresponds to `f`. -/
theorem HomModuleData.d_homogeneousEquiv_symm (f : HomogeneousMap B N P i) :
    H.module.d ((H.homogeneousEquiv i).symm f) =
      ((H.homogeneousEquiv (i + 1)).symm (homogeneousMapDifferential B f) : H.module.M) := by
  have h := H.map_d i ((H.homogeneousEquiv i).symm f)
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.eq_symm_apply] at h
  exact congrArg Subtype.val h

end HomModuleData

private noncomputable abbrev homModuleEquiv (n : ℤ) :
    DirectSum.rangeGrading R (fun n ↦ HomogeneousMap B N P n) n ≃ₗ[R]
      HomogeneousMap B N P n :=
  DirectSum.rangeGradingEquiv R (fun n ↦ HomogeneousMap B N P n) n

/-- A degree-`n` element of the graded Hom module is the inclusion of its homogeneous map. -/
private theorem lof_homModuleEquiv (n : ℤ)
    (f : DirectSum.rangeGrading R (fun n ↦ HomogeneousMap B N P n) n) :
    DirectSum.lof R ℤ (fun j ↦ HomogeneousMap B N P j) n (homModuleEquiv B N P n f) = f.1 :=
  congrArg Subtype.val ((homModuleEquiv B N P n).symm_apply_apply f)

/-- An element of the graded Hom module has a given homogeneous map if its image in the direct
sum is the inclusion of that map. -/
private theorem homModuleEquiv_eq_of_val_eq_lof (n : ℤ)
    (x : DirectSum.rangeGrading R (fun n ↦ HomogeneousMap B N P n) n)
    (g : HomogeneousMap B N P n)
    (h : x.1 = DirectSum.lof R ℤ (fun j ↦ HomogeneousMap B N P j) n g) :
    homModuleEquiv B N P n x = g := by
  apply (homModuleEquiv B N P n).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact Subtype.ext h

private theorem homModuleEquiv_op_smul (n m : ℤ)
    (f : DirectSum.rangeGrading R (fun n ↦ HomogeneousMap B N P n) n) (a : A.grading m) :
    homModuleEquiv B N P (n + m) ⟨homAction A B N P L a f.1,
        homAction_mem A B N P L n m f.1 a f.2 a.2⟩ =
      homPrecomp A B N P L n m a (homModuleEquiv B N P n f) := by
  apply homModuleEquiv_eq_of_val_eq_lof
  change homAction A B N P L a f.1 = _
  rw [← lof_homModuleEquiv B N P n f, DirectSum.lof_eq_of,
    homAction_of_grading A B N P L m a, homActionHomogeneous_of, DirectSum.lof_eq_of]

private noncomputable def homModuleData : HomModuleData A B N P L where
  module := homModule A B N P L
  homogeneousEquiv n := homModuleEquiv B N P n
  map_d := by
    intro n f
    change DirectSum.rangeGrading R (fun j ↦ HomogeneousMap B N P j) n at f
    apply homModuleEquiv_eq_of_val_eq_lof
    change homTotalDifferential N P (f : HomTotal B N P) =
      DirectSum.lof R ℤ (fun j ↦ HomogeneousMap B N P j) (n + 1)
        (homogeneousMapDifferential B (homModuleEquiv B N P n f))
    rw [← lof_homModuleEquiv B N P n f, DirectSum.lof_eq_of, homTotalDifferential_of,
      DirectSum.lof_eq_of]
  map_smul n m p f a x :=
    (congrArg (fun g ↦ g.1 x.1) (homModuleEquiv_op_smul A B N P L n m f a)).trans
      (congrArg (homModuleEquiv B N P n f).1
        (DifferentialGraded.leftActionTotal_apply_coe A B N L.1 a x))

section Shift

variable {A B N P L} (H : HomModuleData A B N P L) (k : ℤ)

private theorem HomModuleData.shift_map_d (n : ℤ) (f : (shift H.module k).grading n) :
    (homogeneousMapShiftEquiv (M := P) k (n + 1)).symm
        (H.homogeneousEquiv (n + 1 + k) ((shift H.module k).gradedDifferential n f)) =
      homogeneousMapDifferential B
        ((homogeneousMapShiftEquiv (M := P) k n).symm (H.homogeneousEquiv (n + k) f)) := by
  change H.module.grading (n + k) at f
  rw [LinearEquiv.symm_apply_eq, homogeneousMapShiftEquiv_differential,
    LinearEquiv.apply_symm_apply]
  refine Subtype.ext ?_
  calc
    _ = (H.homogeneousEquiv (n + k + 1)
        ((k.negOnePow : ℤ) • H.module.gradedDifferential (n + k) f)).1 := by
      refine LinearMap.ext (homogeneousEquiv_val_apply_congr H (by lia) _ _ ?_)
      rfl
    _ = _ := by
      rw [map_zsmul, H.map_d, ← Int.cast_smul_eq_zsmul R, DifferentialGraded.intCast_negOnePow]
      dsimp

private theorem HomModuleData.shift_map_smul (n m p : ℤ) (f : (shift H.module k).grading n)
    (a : A.grading m) (x : N.grading p) :
    ((homogeneousMapShiftEquiv (M := P) k (n + m)).symm (H.homogeneousEquiv (n + m + k)
        ⟨MulOpposite.op (a : A.A) • f.1, (shift H.module k).smul_mem n m _ _ f.2 a.2⟩)).1 x =
      ((homogeneousMapShiftEquiv (M := P) k n).symm (H.homogeneousEquiv (n + k) f)).1
        ((show N.grading (p + m) from (L.1.action m a).v p (p + m) (by lia) x) : N.M) := by
  change H.module.grading (n + k) at f
  simp only [homogeneousMapShiftEquiv_symm_val]
  refine .trans (homogeneousEquiv_val_apply_congr H (by lia) _ ⟨MulOpposite.op (a : A.A) • f.1,
    H.module.smul_mem (n + k) m _ _ f.2 a.2⟩ ?_ x.1) (H.map_smul (n + k) m p f a x)
  rfl

/-- The shift of a presentation of `Hom^•_B(N, P)` is a presentation of `Hom^•_B(N, P[k])`: a
homogeneous element of `Hom^•_B(N, P)[k]` gives the same map on `N`. -/
noncomputable def HomModuleData.shiftObj :
    HomModuleData A B N (shift P k) L where
  module := shift H.module k
  homogeneousEquiv n := (H.homogeneousEquiv (n + k)).trans (homogeneousMapShiftEquiv k n).symm
  map_d n f := by exact H.shift_map_d k n f
  map_smul n m p f a x := by exact H.shift_map_smul k n m p f a x

end Shift

/-- There is an isomorphism `Hom^•_B(N, P)[k] ≅ Hom^•_B(N, P[k])` of right differential graded
`A`-modules under which corresponding elements are the same map on `N`. -/
@[stacks 0FQR]
theorem shiftHomModuleIso (k : ℤ) :
    ∃ (H : HomModuleData A B N P L)
      (Hk : HomModuleData A B N (shift P k) L)
      (e : shift H.module k ≅ Hk.module),
      ∀ (n p : ℤ) (f : (shift H.module k).grading n) (x : N.grading p),
        ((Hk.homogeneousEquiv n (e.hom.gradedMap n f)).1 x : P.M) =
          (H.homogeneousEquiv (n + k)
            ⟨(f.1 : H.module.M), by
              simpa only [shift_grading] using f.property⟩).1 x := by
  classical
  let H := homModuleData A B N P L
  exact ⟨H, H.shiftObj k, Iso.refl _, fun n _ f x ↦
    LinearMap.congr_fun (homogeneousMapShiftEquiv_symm_val k n (H.homogeneousEquiv (n + k) f)) x.1⟩

end DifferentialGradedModule
