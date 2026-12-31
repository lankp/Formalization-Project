/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/TwistCechComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import SchemeTheory.CohomologyOfSchemes.TwistCechCases

/-!
# The homology of the Čech complex of a twisting sheaf

Let `R` be a ring and `d : ℤ`.

## Main definitions

* `DCAG.ProjectiveSpace.Cohomology.laurentCechComplex`: the Čech complex of `𝒪(d)` for the standard
  covering of the projective space of dimension `n`, in monomials.
* `DCAG.ProjectiveSpace.Cohomology.homologyZeroIso`: for `n > 0`, its homology in degree zero is the
  part of degree `d` of `R[T₀, …, Tₙ]`.
* `DCAG.ProjectiveSpace.Cohomology.homologyTopIso`: for `n > 0`, its homology in degree `n` is the
  dual of the part of degree `-n - 1 - d`.

## Main results

* `DCAG.ProjectiveSpace.Cohomology.isZero_homology_laurentCechComplex`: its homology vanishes in the
  degrees other than `0` and `n`.

## References

* [Stacks Project, Tag 01XU](https://stacks.math.columbia.edu/tag/01XU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.ProjectiveSpace.Cohomology

variable {R : Type u} [CommRing R] {n : ℕ} {d : ℤ} {q : ℕ}

/-! ### The Čech complex -/

/-- The square of the Čech differential is zero. -/
theorem laurentCechDiffRestrict_comp_self (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (q : ℕ) :
    (laurentCechDiffRestrict R n d (q + 1)).comp (laurentCechDiffRestrict R n d q) = 0 :=
  LinearMap.ext fun c =>
    LinearMap.mem_ker.1 (range_laurentCechDiffRestrict_le_ker (LinearMap.mem_range_self _ c))

/-- The Čech complex of `𝒪(d)` for the standard covering of the projective space of dimension `n`,
in monomials. -/
def laurentCechComplex (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of R (laurentCechCochains R n d q))
    (fun q => ModuleCat.ofHom (laurentCechDiffRestrict R n d q))
    (fun q => ModuleCat.hom_ext (laurentCechDiffRestrict_comp_self R n d q))

attribute [local implicit_reducible] laurentCechComplex

/-- The term of degree `q` of the Čech complex. -/
@[simp]
theorem laurentCechComplex_X (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (q : ℕ) :
    (laurentCechComplex R n d).X q = ModuleCat.of R (laurentCechCochains R n d q) :=
  rfl

/-- The differential of the Čech complex from degree `q` to degree `q + 1`. -/
@[simp]
theorem laurentCechComplex_d (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (q : ℕ) :
    (laurentCechComplex R n d).d q (q + 1)
      = ModuleCat.ofHom (laurentCechDiffRestrict R n d q) := by
  apply CochainComplex.of_d

/-- The Čech differential from a degree `q ≥ n` is zero. -/
theorem laurentCechDiffRestrict_eq_zero_of_lt (hq : n < q + 1) :
    laurentCechDiffRestrict R n d q = 0 := by
  have hsub : Subsingleton (laurentCechCochains R n d (q + 1)) := by
    rw [laurentCechCochains_eq_bot hq]
    infer_instance
  exact LinearMap.ext fun c => Subsingleton.elim _ _

/-- The differential of the Čech complex from a degree `q ≥ n` is zero. -/
theorem laurentCechComplex_d_eq_zero_of_lt (hq : n < q + 1) :
    (laurentCechComplex R n d).d q (q + 1) = 0 := by
  rw [laurentCechComplex_d, laurentCechDiffRestrict_eq_zero_of_lt hq, ModuleCat.ofHom_zero]

/-! ### The vanishing degrees -/

/-- The Čech complex of `𝒪(d)` is exact in the degrees other than `0` and `n`. -/
theorem exactAt_laurentCechComplex (hq : q + 1 ≠ n) :
    (laurentCechComplex R n d).ExactAt (q + 1) := by
  rw [HomologicalComplex.exactAt_iff' (laurentCechComplex R n d) q (q + 1) (q + 1 + 1)
    (by simp) (by simp), ShortComplex.moduleCat_exact_iff_range_eq_ker]
  simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g, laurentCechComplex_d]
  exact range_laurentCechDiffRestrict_of_ne hq

/-- The homology of the Čech complex of `𝒪(d)` vanishes in the degrees other than `0` and `n`. -/
theorem isZero_homology_laurentCechComplex (hq : q + 1 ≠ n) :
    IsZero ((laurentCechComplex R n d).homology (q + 1)) :=
  (exactAt_laurentCechComplex hq).isZero_homology

/-! ### The two non-vanishing degrees -/

/-- For `n = m + 1`, the isomorphism of the homology in degree zero of the Čech complex of `𝒪(d)`
with the part of degree `d` of `R[T₀, …, Tₙ]`. -/
def homologyZeroIso (R : Type u) [CommRing R] (m : ℕ) (d : ℤ) :
    (laurentCechComplex R (m + 1) d).homology 0 ≅
      ModuleCat.of R (twistChart R (m + 1) d (∅ : Set (Fin (m + 1 + 1)))) :=
  ((laurentCechComplex R (m + 1) d).isoHomologyπ 0 0 (by simp)
        ((laurentCechComplex R (m + 1) d).shape 0 0 (by simp))).symm ≪≫
    (laurentCechComplex R (m + 1) d).cyclesIsoSc' 0 0 (0 + 1) (by simp) (by simp) ≪≫
    ShortComplex.moduleCatCyclesIso _ ≪≫
    LinearEquiv.toModuleIso
      ((LinearEquiv.ofEq _ _ (by
          simp only [HomologicalComplex.shortComplexFunctor'_obj_g, laurentCechComplex_d]
          rfl)).trans
        (laurentCechCohomologyZeroEquiv (R := R) (n := m + 1) (d := d) m.succ_pos).symm)

/-- For `n = m + 1`, the isomorphism of the homology in degree `n` of the Čech complex of `𝒪(d)`
with the dual of the part of degree `-n - 1 - d` of `R[T₀, …, Tₙ]`. -/
def homologyTopIso (R : Type u) [CommRing R] (m : ℕ) (d : ℤ) :
    (laurentCechComplex R (m + 1) d).homology (m + 1) ≅
      ModuleCat.of R (twistChart R (m + 1) (-d - (((m + 1 : ℕ) : ℤ) + 1))
        (∅ : Set (Fin (m + 1 + 1))) →ₗ[R] R) :=
  (laurentCechComplex R (m + 1) d).isoHomologyι (m + 1) (m + 1 + 1) (by simp)
      (laurentCechComplex_d_eq_zero_of_lt (by lia)) ≪≫
    (laurentCechComplex R (m + 1) d).opcyclesIsoSc' m (m + 1) (m + 1 + 1) (by simp) (by simp) ≪≫
    ShortComplex.moduleCatOpcyclesIso _ ≪≫
    LinearEquiv.toModuleIso
      ((Submodule.quotEquivOfEq _ _ (by
          simp only [HomologicalComplex.shortComplexFunctor'_obj_f, laurentCechComplex_d]
          rfl)).trans
        (laurentCechCohomologyTopEquiv R m d))

end DCAG.ProjectiveSpace.Cohomology

end
