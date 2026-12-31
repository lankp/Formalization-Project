/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Module/Projective/NilpotentIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.RingTheory.Smooth.Quotient

import Preliminaries.CommutativeAlgebra.Nakayama
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Module.Projective.Lifting
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Flat modules along a nilpotent ideal

## Main results

* `LinearMap.ker_le_of_comp_mkQ_eq_of_injective`: a map that is injective modulo a submodule has its
  kernel in that submodule.
* `LinearMap.bijective_of_isNilpotent_of_ker_le_smul_top`: a map to a flat module `P` that is
  surjective modulo a nilpotent ideal `I`, with kernel in `I` times its source, is bijective.
* `Module.Flat.projective_of_isNilpotent_of_projective_quotient_smul_top`: for a nilpotent ideal
  `I`, a flat module `M` with `M ⧸ IM` projective over `R ⧸ I` is projective.

## References

* [Stacks Project, Tag 05CG](https://stacks.math.columbia.edu/tag/05CG)
-/

@[expose] public section

universe u v

/-- If a map is injective modulo submodules `N ⊆ M` and `N' ⊆ P`, its kernel lies in `N'`. -/
theorem LinearMap.ker_le_of_comp_mkQ_eq_of_injective {R : Type*} [Ring R] {P : Type*}
    [AddCommGroup P] [Module R P] {M : Type*} [AddCommGroup M] [Module R M] {N' : Submodule R P}
    {N : Submodule R M} {f : P →ₗ[R] M} {g : (P ⧸ N') →ₗ[R] M ⧸ N}
    (hfg : N.mkQ ∘ₗ f = g ∘ₗ N'.mkQ) (hg : Function.Injective g) : LinearMap.ker f ≤ N' :=
  calc LinearMap.ker f ≤ LinearMap.ker (N.mkQ ∘ₗ f) := LinearMap.ker_le_ker_comp _ _
    _ = LinearMap.ker N'.mkQ := by
        rw [hfg, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot_of_injective hg)]
    _ = N' := Submodule.ker_mkQ _

/-- Let `f` be a map to a flat module that is surjective modulo a nilpotent ideal `I`. If the kernel
of `f` lies in `I` times its source, then `f` is bijective. -/
@[sga "3 III 3.3" "more general", sga "3 VIB 6.2.2" "more general", sga "3 VIIB 0.3.7" "partial"]
theorem LinearMap.bijective_of_isNilpotent_of_ker_le_smul_top
    {R : Type*} [CommRing R] {I : Ideal R}
    {P : Type*} [AddCommGroup P] [Module R P] {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Flat R M] (hI : IsNilpotent I) (f : P →ₗ[R] M)
    (hsurj : Function.Surjective ((I • (⊤ : Submodule R M)).mkQ ∘ₗ f))
    (hker : LinearMap.ker f ≤ I • (⊤ : Submodule R P)) :
    Function.Bijective f := by
  have hf := LinearMap.surjective_of_surjective_comp_mkQ_of_isNilpotent I f hI hsurj
  refine ⟨LinearMap.ker_eq_bot.1 (Submodule.eq_bot_of_le_smul_of_isNilpotent I _ hI ?_), hf⟩
  rw [← LinearMap.ker_inf_smul_top_eq_smul_of_flat I f hf]
  exact le_inf le_rfl hker

namespace DCAG.Projective.NilpotentDescent

/-- **Stacks 05CG.** Let `R` be a ring, let `I ⊆ R` be a nilpotent ideal and let `M` be a flat
`R`-module such that `M/IM` is a projective `R ⧸ I`-module. Then `M` is a projective
`R`-module. -/
@[stacks 05CG, sga "5 XV 3.Lemma3" "(ii) flat ⇒ projective"]
theorem _root_.Module.Flat.projective_of_isNilpotent_of_projective_quotient_smul_top
    {R : Type u} [CommRing R] {I : Ideal R} {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Flat R M] (hI : IsNilpotent I)
    (hM : Module.Projective (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M))) :
    Module.Projective R M := by
  obtain ⟨P, _, _, hP, ⟨e⟩⟩ :=
    Module.exists_projective_quotient_smul_top_linearEquiv_of_isNilpotent
      (R := R) (I := I) (Q := M ⧸ I • (⊤ : Submodule R M)) hI
  -- `P` is projective, so `P → P/IP ≅ M/IM` lifts through the surjection `M → M/IM`.
  obtain ⟨f, hf⟩ := Module.projective_lifting_property (I • (⊤ : Submodule R M)).mkQ
    (e.toLinearMap.restrictScalars R ∘ₗ (I • (⊤ : Submodule R P)).mkQ)
    (Submodule.mkQ_surjective _)
  refine Module.Projective.of_equiv (LinearEquiv.ofBijective f
    (LinearMap.bijective_of_isNilpotent_of_ker_le_smul_top hI f ?_
      (LinearMap.ker_le_of_comp_mkQ_eq_of_injective hf e.injective)))
  rw [hf]
  exact e.surjective.comp (Submodule.mkQ_surjective _)

end DCAG.Projective.NilpotentDescent
