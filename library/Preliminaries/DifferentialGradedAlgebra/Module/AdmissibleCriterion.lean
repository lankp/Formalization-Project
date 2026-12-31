/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/AdmissibleCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Preliminaries.DifferentialGradedAlgebra.Module.Admissible
public import Preliminaries.DifferentialGradedAlgebra.Module.Bijective

/-! # A criterion for a short exact sequence to be admissible

Let `f : K ⟶ L` be an admissible monomorphism of right differential graded modules and let
`g : L ⟶ N` be a surjection whose kernel is the image of `f`. Then `f` and `g` form an admissible
short exact sequence.

## Main results

* `DifferentialGradedModule.isAdmissibleShortExact_of_ker_eq_range`: an admissible
  monomorphism and a surjection whose kernel is its image form an admissible short exact
  sequence.

## References

* [Stacks Project, Tag 09JT](https://stacks.math.columbia.edu/tag/09JT)
-/

@[expose] public noncomputable section

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra R}
  {K L N : DifferentialGradedModule A}

/-- An admissible monomorphism `f : K ⟶ L` and a surjection `g : L ⟶ N` whose kernel is the
image of `f` form an admissible short exact sequence. The graded section of `g` is obtained from
a graded retraction `r` of `f` by descending `x ↦ x - f (r x)` along `g`. -/
theorem isAdmissibleShortExact_of_ker_eq_range (f : Hom K L) (g : Hom L N)
    (hf : IsAdmissibleMono f) (hg : Function.Surjective g.toFun)
    (hker : LinearMap.ker g.toFun = LinearMap.range f.toFun) :
    IsAdmissibleShortExact f g := by
  obtain ⟨r, hr⟩ := id hf
  have hsub : LinearMap.ker g.toFun ≤ LinearMap.ker (LinearMap.id - f.toFun ∘ₗ r.toFun) := by
    rw [hker]
    rintro _ ⟨y, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_coe, id_eq,
      LinearMap.comp_apply, hr y, sub_self]
  obtain ⟨s, hs⟩ : ∃ s : N.M →ₗ[R] L.M,
      ∀ x : L.M, s (g.toFun x) = x - f.toFun (r.toFun x) := by
    refine ⟨(LinearMap.ker g.toFun).liftQ (LinearMap.id - f.toFun ∘ₗ r.toFun) hsub ∘ₗ
      (g.toFun.quotKerEquivOfSurjective hg).symm.toLinearMap, fun x ↦ ?_⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
    simp only [LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.comp_apply]
  refine { injective := hf.injective
           surjective := hg
           exact := hker.symm
           admissibleMono := hf
           admissibleEpi := ⟨{ toFun := s, map_smul := ?_, map_grading := ?_ }, ?_⟩ }
  · intro z a
    obtain ⟨x, rfl⟩ := hg z
    rw [← g.map_smul, hs, hs, r.map_smul, f.map_smul, smul_sub]
  · intro n z hz
    obtain ⟨x, hx, rfl⟩ := Hom.exists_mem_grading_of_surjective hg hz
    rw [hs]
    exact (L.grading n).sub_mem hx (f.map_grading n _ (r.map_grading n x hx))
  · intro z
    obtain ⟨x, rfl⟩ := hg z
    have hzero : g.toFun (f.toFun (r.toFun x)) = 0 :=
      LinearMap.mem_ker.1 (hker ▸ ⟨r.toFun x, rfl⟩)
    rw [hs, map_sub, hzero, sub_zero]

end DifferentialGradedModule

end
