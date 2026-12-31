/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/ProjectiveQuotientAdicCompletion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.AdicCompletion.ShortExact
public import SchemeTheory.MoreOnFlatness.Flat.ProjectiveCompletedDirectSum

/-!
# The completion of a flat module with projective reduction

Let $R$ be a Noetherian ring complete with respect to an ideal $I$ and let $M$ be a flat $R$-module
such that $M/IM$ is projective over $R/I$. The $I$-adic completion of $M$ is a flat Mittag-Leffler
module.

## Main definitions

* `AdicCompletion.freeCover`: the canonical surjection from the free module on the elements of $M$

## Main results

* `AdicCompletion.isMittagLeffler_of_projective_quotient_smul_top`: the $I$-adic completion of $M$
  is Mittag-Leffler

## References

* [Stacks Project, Tag 05DK](https://stacks.math.columbia.edu/tag/05DK)
-/

@[expose] public section

universe u v w uP uQ uN

namespace AdicCompletion

variable {R : Type u} [CommRing R]

/-- A split injection is injective after the tensor product with any module. -/
private theorem injective_rTensor_of_comp_eq_id {M : Type v} {F : Type w} [AddCommGroup M]
    [Module R M] [AddCommGroup F] [Module R F] {i : M →ₗ[R] F} {p : F →ₗ[R] M}
    (hpi : p ∘ₗ i = LinearMap.id) (N : Type uN) [AddCommGroup N] [Module R N] :
    Function.Injective (i.rTensor N) :=
  LinearMap.injective_of_comp_eq_id _ (p.rTensor N) <| by
    rw [← LinearMap.rTensor_comp, hpi, LinearMap.rTensor_id]

/-- If `i ⊗ id_N` is injective, then `(i ∘ f) ⊗ id_N` and `f ⊗ id_N` have the same kernel. -/
private theorem ker_rTensor_comp_left_eq {M : Type v} {F : Type w} {P : Type uP} [AddCommGroup M]
    [Module R M] [AddCommGroup F] [Module R F] [AddCommGroup P] [Module R P] (i : M →ₗ[R] F)
    (f : P →ₗ[R] M) (N : Type uN) [AddCommGroup N] [Module R N]
    (hi : Function.Injective (i.rTensor N)) :
    LinearMap.ker ((i ∘ₗ f).rTensor N) = LinearMap.ker (f.rTensor N) := by
  rw [LinearMap.rTensor_comp]
  exact LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hi)

/-- A direct summand of a Mittag-Leffler module is Mittag-Leffler. -/
private theorem isMittagLeffler_of_comp_eq_id {M : Type v} {F : Type w} [AddCommGroup M]
    [Module R M] [AddCommGroup F] [Module R F] {i : M →ₗ[R] F} {p : F →ₗ[R] M}
    (hpi : p ∘ₗ i = LinearMap.id) (hF : IsMittagLeffler.{u, uP, w, uQ, uN} R F) :
    IsMittagLeffler.{u, uP, v, uQ, uN} R M := by
  refine (isMittagLeffler_def_iff.{u, uP, v, uQ, uN} R M).2 fun P _ _ _ f => ?_
  obtain ⟨Q, hQa, hQm, hQfp, g, hg⟩ :=
    (isMittagLeffler_def_iff.{u, uP, w, uQ, uN} R F).1 hF P (i ∘ₗ f)
  refine ⟨Q, hQa, hQm, hQfp, g, fun N _ _ => ?_⟩
  exact (ker_rTensor_comp_left_eq i f N (injective_rTensor_of_comp_eq_id hpi N)).symm.trans (hg N)

variable (M : Type v) [AddCommGroup M] [Module R M]

/-- The surjection from the free `R`-module on the elements of `M` to `M` that maps the basis vector
at `m` to `m`. -/
noncomputable def freeCover : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id

/-- The map from the free module on the elements of `M` to `M` is surjective. -/
theorem freeCover_surjective : Function.Surjective (freeCover (R := R) M) :=
  fun x => ⟨Finsupp.single x 1, by simp [freeCover]⟩

variable (I : Ideal R)

/-- If `M` is flat and `M/IM` is projective over `R/I`, then the completion of `M` is a direct
summand of the completion of the free module on the elements of `M`. -/
private theorem exists_adicCompletion_retract [Module.Flat R M]
    (hM : Module.Projective (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M))) :
    ∃ (i : AdicCompletion I M →ₗ[R] AdicCompletion I (M →₀ R))
      (p : AdicCompletion I (M →₀ R) →ₗ[R] AdicCompletion I M), p ∘ₗ i = LinearMap.id := by
  obtain ⟨s, hs⟩ := (AdicCompletion.map_splitExact_of_projective_quotient_smul_top I
    (f := (LinearMap.ker (freeCover (R := R) M)).subtype) (g := freeCover (R := R) M)
    (LinearMap.ker (freeCover (R := R) M)).subtype_injective
    (LinearMap.exact_subtype_ker_map (freeCover (R := R) M)) (freeCover_surjective M) hM).2.2
  exact ⟨s.restrictScalars R, (AdicCompletion.map I (freeCover (R := R) M)).restrictScalars R,
    LinearMap.ext fun x => LinearMap.congr_fun hs x⟩

/-- Let `R` be Noetherian and complete with respect to `I`. If `M` is flat and `M/IM` is projective
over `R/I`, then the `I`-adic completion of `M` is a Mittag-Leffler module. -/
@[stacks 05DK "the Mittag-Leffler property"]
theorem isMittagLeffler_of_projective_quotient_smul_top [IsNoetherianRing R] [IsAdicComplete I R]
    [Module.Flat R M] (hM : Module.Projective (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M))) :
    IsMittagLeffler.{u, uP, v, max u uP, uN} R (AdicCompletion I M) := by
  obtain ⟨i, p, hpi⟩ := exists_adicCompletion_retract M I hM
  exact isMittagLeffler_of_comp_eq_id hpi (AdicCompletion.isMittagLeffler_finsupp I M)

end AdicCompletion

end
