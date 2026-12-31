/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DGCategoryClosedMaps.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DGCategory
public import Preliminaries.DifferentialGradedAlgebra.Module.Homotopy
public import Preliminaries.DifferentialGradedAlgebra.Module.Shift
public import Preliminaries.Tags.StacksAttribute

/-!
# Closed homogeneous maps and boundaries

A homogeneous map `L → M` of degree `n` is closed in the Hom complex if and only if it is a
homomorphism `L ⟶ M[n]`, and it is a boundary if and only if this homomorphism is null-homotopic.
Hence the cohomology of the Hom complex in degree `n` consists of the homotopy classes of
homomorphisms `L ⟶ M[n]`.

## Main definitions

* `DifferentialGradedModule.homOfClosed`: the homomorphism `L ⟶ M[n]` of a closed homogeneous map.

## Main results

* `DifferentialGradedModule.homogeneousMapDifferential_eq_zero_iff_exists_hom_shift`:
  the closed homogeneous maps are the homomorphisms into the shifted target.
* `DifferentialGradedModule.homotopic_zero_iff_exists_homogeneousMapDifferential`:
  the boundaries are the maps whose homomorphism into the shift is null-homotopic.

## References

* [Stacks Project, Tag 09LC](https://stacks.math.columbia.edu/tag/09LC)
-/

@[expose] public section

universe u

namespace DifferentialGradedModule

open DifferentialGraded

variable {R : Type u} [CommRing R]

private theorem gradedSign_mul_self (n : ℤ) : gradedSign R n * gradedSign R n = 1 := by
  simp only [gradedSign, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private theorem gradedSign_one : gradedSign R 1 = -1 := by
  rw [show (1 : ℤ) = 0 + 1 from rfl, gradedSign_succ, gradedSign_zero]

private theorem gradedSign_sub_one_mul (n : ℤ) :
    gradedSign R (n - 1) * gradedSign R n = -1 := by
  have h : gradedSign R n = gradedSign R (n - 1) * gradedSign R 1 := by
    rw [← gradedSign_add]; congr 1; lia
  rw [h, gradedSign_one, ← mul_assoc, gradedSign_mul_self, one_mul]

private theorem neg_gradedSign_sub_one (n : ℤ) :
    -gradedSign R (n - 1) = gradedSign R n := by
  calc
    -gradedSign R (n - 1) =
        -gradedSign R (n - 1) * (gradedSign R n * gradedSign R n) := by
          rw [gradedSign_mul_self, mul_one]
    _ = gradedSign R n := by
      rw [← mul_assoc, neg_mul, gradedSign_sub_one_mul, neg_neg, one_mul]

/-- The differential of the `n`-shift is the differential multiplied by the sign of `n`. -/
private theorem shift_d_apply {A : DifferentialGradedAlgebra R} (M : DifferentialGradedModule A)
    (n : ℤ) (x : M.M) : (shift M n).d x = gradedSign R n • M.d x := by
  simp only [shift_d, LinearMap.smul_apply, Units.smul_def]
  rw [← Int.cast_smul_eq_zsmul R, intCast_negOnePow]

variable (A : DifferentialGradedAlgebra R)

/-- A homogeneous map is closed for the Hom differential if and only if it is a homomorphism
into the shifted target, with the same underlying linear map. -/
@[stacks 09LC "closed_maps"]
theorem homogeneousMapDifferential_eq_zero_iff_exists_hom_shift
    (L M : DifferentialGradedModule A) (n : ℤ) (f : HomogeneousMap A L M n) :
    homogeneousMapDifferential A f = 0 ↔
      ∃ g : Hom L (shift M n), g.toFun = f.1 := by
  constructor
  · intro h
    have hmap : M.d ∘ₗ f.1 = gradedSign R n • (f.1 ∘ₗ L.d) :=
      sub_eq_zero.mp (congrArg Subtype.val h)
    refine ⟨{
      toFun := f.1
      map_smul := fun x a ↦ f.2.2 a x
      map_grading i x hx := by simpa only [shift_grading] using f.2.1 i x hx
      map_d := ?_
    }, rfl⟩
    ext x
    change f.1 (L.d x) = (shift M n).d (f.1 x)
    have hpoint := LinearMap.congr_fun hmap x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hpoint
    rw [shift_d_apply, hpoint, smul_smul, gradedSign_mul_self, one_smul]
  · rintro ⟨g, hg⟩
    apply Subtype.ext
    ext x
    have hpoint : f.1 (L.d x) = gradedSign R n • M.d (f.1 x) := by
      simpa only [hg, LinearMap.comp_apply, shift_d_apply] using LinearMap.congr_fun g.map_d x
    change M.d (f.1 x) - gradedSign R n • f.1 (L.d x) = 0
    rw [hpoint, smul_smul, gradedSign_mul_self, one_smul, sub_self]

section HomOfClosed

universe v w

variable {A : DifferentialGradedAlgebra.{u, v} R} {L : DifferentialGradedModule.{u, v, w} A}
  {M : DifferentialGradedModule.{u, v, w} A} {n : ℤ}

/-- The homomorphism `L ⟶ M[n]` with the same underlying map as a closed homogeneous map `L → M` of
degree `n`. -/
noncomputable def homOfClosed (f : HomogeneousMap A L M n) (hf : homogeneousMapDifferential A f =
    0) :
    Hom L (shift M n) :=
  ((homogeneousMapDifferential_eq_zero_iff_exists_hom_shift A L M n f).mp hf).choose

/-- The underlying map of `homOfClosed f hf` is `f`. -/
@[simp] theorem homOfClosed_toFun (f : HomogeneousMap A L M n)
    (hf : homogeneousMapDifferential A f = 0) :
    (homOfClosed f hf).toFun = f.1 :=
  ((homogeneousMapDifferential_eq_zero_iff_exists_hom_shift A L M n f).mp hf).choose_spec

/-- A homomorphism `L ⟶ M[n]` with underlying map `f` is `homOfClosed f hf`. -/
theorem eq_homOfClosed (f : HomogeneousMap A L M n) (hf : homogeneousMapDifferential A f = 0)
    (g : Hom L (shift M n)) (hg : g.toFun = f.1) : g = homOfClosed f hf :=
  Hom.ext (hg.trans (homOfClosed_toFun f hf).symm)

/-- The underlying map of a homomorphism `L ⟶ M[n]` is a homogeneous map `L → M` of degree `n`. -/
theorem toFun_mem_homogeneousMapSubmodule (g : Hom L (shift M n)) :
    g.toFun ∈ homogeneousMapSubmodule A L M n :=
  ⟨fun i x hx ↦ g.map_grading i x hx, fun a x ↦ g.map_smul x a⟩

end HomOfClosed

/-- A closed homogeneous map is a boundary exactly when the corresponding homomorphism into the
shifted target is homotopic to zero. -/
@[stacks 09LC "boundaries_homotopies"]
theorem homotopic_zero_iff_exists_homogeneousMapDifferential
    {L M : DifferentialGradedModule A} {n : ℤ}
    (f : HomogeneousMap A L M n) (F : Hom L (shift M n)) (hF : F.toFun = f.1) :
    Homotopic F 0 ↔
      ∃ g : HomogeneousMap A L M (n - 1), (homogeneousMapDifferential A g).1 = f.1 := by
  refine ⟨fun ⟨h⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · let k : L.M →ₗ[R] M.M := h.toLinearMap.restrictScalars R
    refine ⟨⟨gradedSign R n • k, fun i x hx ↦ ?_, fun a x ↦ ?_⟩, LinearMap.ext fun x ↦ ?_⟩
    · refine (M.grading (i + (n - 1))).smul_mem _ ?_
      change h.toLinearMap x ∈ M.grading (i + (n - 1))
      simpa only [shift_grading, show (i - 1) + n = i + (n - 1) by lia] using h.map_grading i x hx
    · exact (congrArg _ (h.toLinearMap.map_smul _ x)).trans (smul_comm _ _ _)
    · have heq : f.1 x = gradedSign R n • M.d (k x) + k (L.d x) := by
        have heq := h.homotopy_eq x
        rw [hF, shift_d_apply] at heq
        exact (sub_zero _).symm.trans heq
      change M.d (gradedSign R n • k x) -
        gradedSign R (n - 1) • gradedSign R n • k (L.d x) = f.1 x
      rw [map_smul, smul_smul, sub_eq_add_neg, ← neg_smul, gradedSign_sub_one_mul, neg_neg,
        one_smul]
      exact heq.symm
  · refine ⟨{
      toFun := fun x ↦ gradedSign R n • g.1 x
      map_add' x y := by rw [map_add, smul_add]
      map_smul' a x := (congrArg _ (g.2.2 (MulOpposite.unop a) x)).trans (smul_comm _ _ _) },
      fun i x hx ↦ ?_, fun x ↦ ?_⟩
    · change gradedSign R n • g.1 x ∈ M.grading ((i - 1) + n)
      rw [show (i - 1) + n = i + (n - 1) by lia]
      exact Submodule.smul_mem _ _ (g.2.1 i x hx)
    · rw [hF, shift_d_apply]
      change f.1 x - (0 : M.M) =
        gradedSign R n • M.d (gradedSign R n • g.1 x) + gradedSign R n • g.1 (L.d x)
      rw [map_smul, smul_smul, gradedSign_mul_self, one_smul, sub_zero, ← hg,
        ← neg_gradedSign_sub_one, neg_smul, ← sub_eq_add_neg]
      rfl

end DifferentialGradedModule
