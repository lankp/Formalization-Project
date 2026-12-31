/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DualCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.CharacterDualEval
public import Preliminaries.DifferentialGradedAlgebra.Module.CharacterDualExact
public import Preliminaries.DifferentialGradedAlgebra.Module.LeftNativeCover
public import Preliminaries.DifferentialGradedAlgebra.Module.PropertyI
public import Preliminaries.Tags.StacksAttribute

/-!
# Injections into products of shifts of `A^∨`

Every right differential graded `A`-module `M` has an injection into a module `I` that is an
extension of a product of shifts of the graded dual `A^∨` by another. Here `I` is the dual of a
cover of the left module `M^∨` by a direct sum of modules with one or two generators.

## Main results

* `DifferentialGraded.LeftModule.isAdmissibleShortExact_dualMap`: the dual of an admissible short
  exact sequence of left modules is an admissible short exact sequence of right modules
* `DifferentialGradedModule.exists_separating_cocycle`: for a homogeneous element of `M` that is not
  a boundary there is a cocycle of `M^∨` that does not vanish on it
* `DifferentialGradedModule.exists_dual_injection`: the injection

## References

* [Stacks Project, Tag 09KT](https://stacks.math.columbia.edu/tag/09KT)
* [Stacks Project, Tag 09KN](https://stacks.math.columbia.edu/tag/09KN)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGraded.LeftModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra R}

attribute [local instance] charModule charIsScalarTower

/-- A character of `N` pulled back along a graded map stays homogeneous of the same degree. -/
theorem gradedDual_mem_dualPiece {M N : LeftModule A} (g : GradedHom M N) {n : ℤ}
    {l : CharacterModule N.M} (hl : l ∈ dualPiece N n) :
    CharacterModule.dual g.toFun l ∈ dualPiece M n :=
  fun m hm x hx ↦ hl m hm _ (g.map_grading m x hx)

/-- A sum of homogeneous characters pulls back along a graded map to a sum of homogeneous
characters. -/
theorem gradedDual_mem_dualCarrier {M N : LeftModule A} (g : GradedHom M N)
    {l : CharacterModule N.M} (hl : l ∈ dualCarrier N) :
    CharacterModule.dual g.toFun l ∈ dualCarrier M := by
  rw [mem_dualCarrier] at hl ⊢
  induction hl using Submodule.iSup_induction' with
  | mem n z hz => exact Submodule.mem_iSup_of_mem n (gradedDual_mem_dualPiece g hz)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add z z' _ _ ihz ihz' => rw [map_add]; exact Submodule.add_mem _ ihz ihz'

/-- The underlying map of the graded dual of a map of graded left modules. -/
def dualGradedMapFun {M N : LeftModule A} (g : GradedHom M N) : (dual N).M →ₗ[R] (dual M).M :=
  LinearMap.restrict (CharacterModule.dual g.toFun)
    (p := (dualSub N).restrictScalars R) (q := (dualSub M).restrictScalars R)
    (fun _ hl ↦ gradedDual_mem_dualCarrier g hl)

/-- Read as a character of `M`, `dualGradedMapFun g x` is the character `x` precomposed with
`g`. -/
@[simp] theorem dualChar_dualGradedMapFun {M N : LeftModule A} (g : GradedHom M N)
    (x : (dual N).M) (y : M.M) :
    dualChar (dualGradedMapFun g x) y = dualChar x (g.toFun y) := rfl

/-- The graded dual of a map of graded left modules: a map of graded right modules
`N^∨ → M^∨`, not required to commute with the differentials. -/
def dualGradedMap {M N : LeftModule A} (g : GradedHom M N) :
    DifferentialGradedModule.GradedHom (dual N) (dual M) where
  toFun := dualGradedMapFun g
  map_smul x a := dualChar_injective (by
    ext y
    rw [dualChar_op_smul, charSMul_apply, dualChar_dualGradedMapFun,
      dualChar_dualGradedMapFun, dualChar_op_smul, charSMul_apply, MulOpposite.unop_op,
      g.map_smul])
  map_grading n x hx :=
    mem_dual_grading.mpr (gradedDual_mem_dualPiece g (mem_dual_grading.mp hx))

/-- Read as a character of `M`, `(dualGradedMap g).toFun x` is the character `x` precomposed
with `g`. -/
@[simp] theorem dualChar_dualGradedMap {M N : LeftModule A} (g : GradedHom M N)
    (x : (dual N).M) (y : M.M) :
    dualChar ((dualGradedMap g).toFun x) y = dualChar x (g.toFun y) := rfl

/-- The graded dual of an admissible monomorphism of left modules is an admissible epimorphism
of right modules: the graded retraction dualizes to a graded section. -/
theorem isAdmissibleEpi_dualMap {K L : LeftModule A} {f : K ⟶ L}
    (hf : IsAdmissibleMono f) : DifferentialGradedModule.IsAdmissibleEpi (dualMap f) := by
  obtain ⟨π, hπ⟩ := hf
  refine ⟨dualGradedMap π, fun x ↦ dualChar_injective ?_⟩
  ext y
  rw [dualChar_dualMap, dualChar_dualGradedMap, hπ y]

/-- The graded dual of an admissible epimorphism of left modules is an admissible monomorphism
of right modules: the graded section dualizes to a graded retraction. -/
theorem isAdmissibleMono_dualMap {L M : LeftModule A} {g : L ⟶ M}
    (hg : IsAdmissibleEpi g) : DifferentialGradedModule.IsAdmissibleMono (dualMap g) := by
  obtain ⟨s, hs⟩ := hg
  refine ⟨dualGradedMap s, fun x ↦ dualChar_injective ?_⟩
  ext y
  rw [dualChar_dualGradedMap, dualChar_dualMap, hs y]

/-- The dual of an admissible short exact sequence of left modules is an admissible short exact
sequence of right modules. -/
theorem isAdmissibleShortExact_dualMap {K L M : LeftModule A} {f : K ⟶ L} {g : L ⟶ M}
    (h : IsAdmissibleShortExact f g)
    (hexact : LinearMap.range (dualMap g).toFun = LinearMap.ker (dualMap f).toFun) :
    DifferentialGradedModule.IsAdmissibleShortExact (dualMap g) (dualMap f) where
  injective := dualMap_injective g h.surjective
  surjective := dualMap_surjective f h.injective
  exact := hexact
  admissibleMono := isAdmissibleMono_dualMap h.admissibleEpi
  admissibleEpi := isAdmissibleEpi_dualMap h.admissibleMono

end DifferentialGraded.LeftModule

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra R}

local notation "Ldual" => DifferentialGraded.LeftModule.dual

/-- The module `∏ᵢ A^∨[kᵢ + 1]` is the dual of `⨁ᵢ A[-kᵢ - 1]`. -/
theorem productDualShifts_succ {ι : Type u} (k : ι → ℤ) :
    productDualShifts A (fun c ↦ k c + 1)
      = Ldual (DifferentialGraded.LeftModule.directSumShifts A (fun c ↦ -k c - 1)) := by
  classical
  unfold productDualShifts
  rw [show (fun i : ι ↦ -((fun c ↦ k c + 1) i)) = (fun c : ι ↦ -k c - 1) from
    funext fun i ↦ by ring]

attribute [local instance] CharacterDual.charModule CharacterDual.charIsScalarTower

/-- The differential of `M`, restricted to a map of graded pieces `M^{n-1} → M^n`. -/
def dRestrictGrading (M : DifferentialGradedModule A) (n : ℤ) :
    (M.grading (n - 1) : Type u) →ₗ[R] (M.grading n : Type u) :=
  LinearMap.restrict M.d (p := M.grading (n - 1)) (q := M.grading n)
    (fun x hx ↦ by simpa using M.d_mem (n - 1) x hx)

/-- The restricted differential, read in `M`. -/
@[simp] theorem dRestrictGrading_apply (M : DifferentialGradedModule A) (n : ℤ)
    (x : (M.grading (n - 1) : Type u)) :
    (dRestrictGrading M n x : M.M) = M.d (x : M.M) := rfl

/-- If `x ∈ M^n` is not a boundary, there is a character of `M^n` that vanishes on `d (M^{n-1})` and
not on `x`. -/
theorem exists_separating_char (M : DifferentialGradedModule A) {n : ℤ} {x : M.M}
    (hx : x ∈ M.grading n) (hnot : ∀ y : M.M, M.d y ≠ x) :
    ∃ μ : CharacterModule (M.grading n : Type u),
      (∀ z : (M.grading (n - 1) : Type u), μ (dRestrictGrading M n z) = 0) ∧
        μ ⟨x, hx⟩ ≠ 0 := by
  classical
  have hmem : (⟨x, hx⟩ : (M.grading n : Type u)) ∉ LinearMap.range (dRestrictGrading M n) := by
    rintro ⟨z, hz⟩
    exact hnot (z : M.M) (congrArg Subtype.val hz)
  have hne : (LinearMap.range (dRestrictGrading M n)).mkQ ⟨x, hx⟩ ≠ 0 := fun h ↦
    hmem ((Submodule.Quotient.mk_eq_zero _).mp h)
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hne
  refine ⟨CharacterModule.dual (LinearMap.range (dRestrictGrading M n)).mkQ c, fun z ↦ ?_, hc⟩
  have hz : (LinearMap.range (dRestrictGrading M n)).mkQ (dRestrictGrading M n z) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ z)
  change c ((LinearMap.range (dRestrictGrading M n)).mkQ (dRestrictGrading M n z)) = 0
  rw [hz]
  exact map_zero c

private theorem extendChar_apply_of_mem (M : DifferentialGradedModule A) (m : ℤ)
    (μ : CharacterModule (M.grading (-m) : Type u)) {z : M.M} (hz : z ∈ M.grading (-m)) :
    CharacterDual.extendChar M m μ z = μ ⟨z, hz⟩ := by
  rw [CharacterDual.extendChar_apply,
    show ((DirectSum.decompose M.grading z) (-m)) = ⟨z, hz⟩ from
      Subtype.ext (DirectSum.decompose_of_mem_same M.grading hz)]

private theorem dualD0_extendChar_eq_zero (M : DifferentialGradedModule A) (m : ℤ)
    (μ : CharacterModule (M.grading (-m) : Type u))
    (hμ : ∀ z : (M.grading (-m - 1) : Type u), μ (dRestrictGrading M (-m) z) = 0) :
    CharacterDual.dualD0 M (CharacterDual.extendChar M m μ) = 0 := by
  ext y
  refine CharacterDual.induction_homogeneous (M := M)
    (p := fun z ↦ CharacterDual.dualD0 M (CharacterDual.extendChar M m μ) z = 0) y
    (fun p z hz ↦ ?_) (map_zero _)
    (fun z z' hz hz' ↦ by rw [map_add, hz, hz', add_zero])
  have hzero : CharacterDual.extendChar M m μ (M.d z) = 0 := by
    by_cases hp : p + 1 = -m
    · obtain rfl : p = -m - 1 := by lia
      have hdz : M.d z ∈ M.grading (-m) := by simpa using M.d_mem _ z hz
      rw [extendChar_apply_of_mem M m μ hdz]
      exact hμ ⟨z, hz⟩
    · exact CharacterDual.extendChar_mem M m μ (p + 1) hp _ (M.d_mem p z hz)
  rw [CharacterDual.dualD0_apply, CharacterDual.signedDifferential_apply_mem M hz, map_neg,
    map_zsmul, hzero, smul_zero, neg_zero]

/-- If `x ∈ M^n` is not a boundary, there is a cocycle of `M^∨` of degree `-n` that does not vanish
on `x`. -/
theorem exists_separating_cocycle (M : DifferentialGradedModule A) {n : ℤ} {x : M.M}
    (hx : x ∈ M.grading n) (hnot : ∀ y : M.M, M.d y ≠ x) :
    ∃ (m : ℤ) (l : (dual M).M), l ∈ (dual M).grading m ∧ (dual M).d l = 0 ∧
      CharacterDual.dualChar l x ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, -m = n := ⟨-n, neg_neg n⟩
  obtain ⟨μ, hμ0, hμx⟩ := exists_separating_char M hx hnot
  have hcar : CharacterDual.extendChar M m μ ∈ CharacterDual.dualCarrier M :=
    Submodule.mem_iSup_of_mem m (CharacterDual.extendChar_mem M m μ)
  refine ⟨m, CharacterDual.dualOf (CharacterDual.extendChar M m μ) hcar, ?_, ?_, ?_⟩
  · exact CharacterDual.mem_dual_grading.mpr (CharacterDual.extendChar_mem M m μ)
  · exact CharacterDual.dualChar_injective ((CharacterDual.dualChar_d _).trans
      (dualD0_extendChar_eq_zero M m μ hμ0))
  · rw [CharacterDual.dualChar_dualOf, extendChar_apply_of_mem M m μ hx]
    exact hμx

/-- A property of elements of a differential graded module that holds for `0`, for sums and for the
homogeneous components of `x` holds for `x`. -/
theorem induction_gradedProjection {M : DifferentialGradedModule A} {p : M.M → Prop} (x : M.M)
    (hhom : ∀ n : ℤ, p (DirectSum.gradedProjection M.grading n x)) (hzero : p 0)
    (hadd : ∀ y z, p y → p z → p (y + z)) : p x := by
  classical
  have hsum : (∑ n ∈ DFinsupp.support (DirectSum.decompose M.grading x),
      ((DirectSum.decompose M.grading x) n : M.M)) = x :=
    DirectSum.sum_support_decompose M.grading x
  rw [← hsum]
  exact Finset.sum_induction _ p hadd hzero fun n _ ↦ hhom n

/-- A homogeneous element of `M` whose image in the dual of the cover is a boundary is a boundary.
-/
theorem exists_eq_d_of_mem_grading {M : DifferentialGradedModule A} {ι : Type u}
    [DecidableEq ι] {k : ι → ℤ} {b : ι → Bool}
    {f : DifferentialGraded.LeftModule.twoCellSum A k b ⟶ dual M}
    (hcoc : ∀ (m : ℤ) (z : (dual M).M), z ∈ (dual M).grading m → (dual M).d z = 0 →
      ∃ q : (DifferentialGraded.LeftModule.twoCellSum A k b).M,
        q ∈ (DifferentialGraded.LeftModule.twoCellSum A k b).grading m ∧
        (DifferentialGraded.LeftModule.twoCellSum A k b).d q = 0 ∧ f.toFun q = z)
    {n : ℤ} {x : M.M} (hx : x ∈ M.grading n)
    (hw : ∃ w : (Ldual (DifferentialGraded.LeftModule.twoCellSum A k b)).M,
      (Ldual (DifferentialGraded.LeftModule.twoCellSum A k b)).d w
        = (dualEval M ≫ DifferentialGraded.LeftModule.dualMap f).toFun x) :
    ∃ y : M.M, M.d y = x := by
  by_contra hcon
  obtain ⟨m, l, hlgr, hld, hlx⟩ :=
    exists_separating_cocycle M hx fun y hy ↦ hcon ⟨y, hy⟩
  obtain ⟨q, hqgr, hqd, hqf⟩ := hcoc m l hlgr hld
  obtain ⟨w, hwd⟩ := hw
  have h1 : DifferentialGraded.LeftModule.dualChar
      ((dualEval M ≫ DifferentialGraded.LeftModule.dualMap f).toFun x) q
      = CharacterDual.dualChar l x := by
    rw [show (dualEval M ≫ DifferentialGraded.LeftModule.dualMap f).toFun x
        = (DifferentialGraded.LeftModule.dualMap f).toFun (dualEvalFun M x) from rfl,
      DifferentialGraded.LeftModule.dualChar_dualMap, dualChar_dualEvalFun,
      CharacterDual.evalChar_apply, hqf]
  have h2 : DifferentialGraded.LeftModule.dualChar
      ((Ldual (DifferentialGraded.LeftModule.twoCellSum A k b)).d w) q = 0 := by
    rw [DifferentialGraded.LeftModule.dualChar_d,
      DifferentialGraded.LeftModule.dualD0_apply,
      DifferentialGraded.LeftModule.signedDifferential,
      LinearMap.comp_apply,
      DirectSum.parity_apply_of_mem
        (DifferentialGraded.LeftModule.twoCellSum A k b).grading hqgr,
      map_zsmul, hqd, smul_zero, map_zero]
  rw [hwd] at h2
  exact hlx (h1.symm.trans h2)

/-- Every right differential graded `A`-module `M` has an injection `φ : M → I` such that
`Coker(d_M) → Coker(d_I)` is injective and `I` stands in an admissible short exact sequence with the
outer terms `∏ᵢ A^∨[kᵢ]` and `∏ᵢ A^∨[kᵢ + 1]`. The module `I` is the dual of a direct sum of left
modules with one or two generators. -/
@[stacks 09KT]
theorem exists_dual_injection (A : DifferentialGradedAlgebra R)
    (M : DifferentialGradedModule A) :
    ∃ (ι : Type u) (_ : DecidableEq ι) (k : ι → ℤ) (b : ι → Bool)
      (φ : M ⟶ Ldual (DifferentialGraded.LeftModule.twoCellSum A k b)),
      Function.Injective φ.toFun ∧
      (∀ x : M.M,
        (∃ w : (Ldual (DifferentialGraded.LeftModule.twoCellSum A k b)).M,
          (Ldual (DifferentialGraded.LeftModule.twoCellSum A k b)).d w = φ.toFun x) →
        ∃ y : M.M, M.d y = x) ∧
      ∃ (i : productDualShifts A k ⟶ Ldual (DifferentialGraded.LeftModule.twoCellSum A k b))
        (p : Ldual (DifferentialGraded.LeftModule.twoCellSum A k b) ⟶
          productDualShifts A (fun c ↦ k c + 1)),
        IsAdmissibleShortExact i p := by
  obtain ⟨ι, dec, k, b, f, hf, hcoc, -, j, q, hses⟩ :=
    DifferentialGraded.LeftModule.exists_cover A (dual M)
  refine ⟨ι, dec, k, b, dualEval M ≫ DifferentialGraded.LeftModule.dualMap f,
    (DifferentialGraded.LeftModule.dualMap_injective f hf).comp (dualEval_injective M), ?_, ?_⟩
  · intro x hx
    refine induction_gradedProjection (M := M) (p := fun u ↦ ∃ y : M.M, M.d y = u) x ?_
      ⟨0, map_zero _⟩ ?_
    · intro n
      refine exists_eq_d_of_mem_grading hcoc
        (DirectSum.gradedProjection_mem M.grading n x) ?_
      obtain ⟨w, hwd⟩ := hx
      refine ⟨DirectSum.gradedProjection
        (Ldual (DifferentialGraded.LeftModule.twoCellSum A k b)).grading (n - 1) w, ?_⟩
      have hkey := LinearMap.congr_fun (DirectSum.gradedProjection_comp_of_degree_one
        (Ldual (DifferentialGraded.LeftModule.twoCellSum A k b)).grading
        (Ldual (DifferentialGraded.LeftModule.twoCellSum A k b)).d
        (Ldual (DifferentialGraded.LeftModule.twoCellSum A k b)).d_mem (n - 1)) w
      simp only [LinearMap.comp_apply, show n - 1 + 1 = n by ring] at hkey
      rw [← hkey, hwd]
      exact (DifferentialGraded.LeftModule.gradedProjection_comm M.grading
        (Ldual (DifferentialGraded.LeftModule.twoCellSum A k b)).grading
        (dualEval M ≫ DifferentialGraded.LeftModule.dualMap f).toFun
        (dualEval M ≫ DifferentialGraded.LeftModule.dualMap f).map_grading n x).symm
    · rintro u u' ⟨y, rfl⟩ ⟨y', rfl⟩
      exact ⟨y + y', map_add _ _ _⟩
  · rw [productDualShifts_succ k]
    exact ⟨DifferentialGraded.LeftModule.dualMap q, DifferentialGraded.LeftModule.dualMap j,
      DifferentialGraded.LeftModule.isAdmissibleShortExact_dualMap hses
        (DifferentialGraded.LeftModule.dualMap_exact j q hses.surjective hses.exact)⟩

end DifferentialGradedModule

end
