/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/ProjectiveDimension/FiniteResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.RingTheory.Noetherian.Defs
public import Preliminaries.CommutativeAlgebra.Homology.Resolution.Defs.Comparison
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Monoidal.Mon
import Preliminaries.CommutativeAlgebra.Homology.ProjectiveDimension
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite projective resolutions over a Noetherian ring

## Main results

* `ModuleCat.hasProjectiveDimensionLE_iff_exists_leftResolution_projective_finite`: a finite module
  over a Noetherian ring has projective dimension `≤ d` if and only if it has a resolution of length
  `d` by finite projective modules.

## References

* [Stacks Project, Tag 00LQ](https://stacks.math.columbia.edu/tag/00LQ)
* [Stacks Project, Tag 0CXC](https://stacks.math.columbia.edu/tag/0CXC)
* [Stacks Project, Tag 0CXE](https://stacks.math.columbia.edu/tag/0CXE)
-/

@[expose] public section

universe v u

namespace DCAG.FiniteProjectiveResolution

open CategoryTheory Limits ChainComplex HomologicalComplex

section Modules

variable {R : Type u} [Ring R]

/-- A finite module over a ring `R` small in the universe `v` is a quotient of a finite free module
in that universe. -/
private lemma exists_surjective_of_free_of_finite (R : Type u) [Ring R] [Small.{v} R] (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (P : Type v) (_ : AddCommGroup P) (_ : Module R P) (_ : Module.Free R P)
      (_ : Module.Finite R P) (f : P →ₗ[R] M), Function.Surjective f := by
  obtain ⟨m, f', hf'⟩ := Module.Finite.exists_fin' R M
  refine ⟨Fin m →₀ Shrink.{v, u} R, inferInstance, inferInstance, inferInstance, inferInstance,
    f'.comp ((Finsupp.mapRange.linearEquiv (Shrink.linearEquiv.{v} R R)).trans
      (Finsupp.linearEquivFunOnFinite R R (Fin m))).1, ?_⟩
  simpa using hf'

/-- A zero module is finite and projective. -/
private lemma projective_and_finite_of_isZero {N : ModuleCat.{v} R} (h : IsZero N) :
    Projective N ∧ Module.Finite R N := by
  refine ⟨h.projective, ?_⟩
  rw [ModuleCat.isZero_iff_subsingleton] at h
  infer_instance

/-- The terms of the complex `M[0]`, for a finite projective module `M`, are finite projective. -/
private lemma projective_and_finite_single₀ (M : ModuleCat.{v} R) [Projective M]
    [Module.Finite R M] (n : ℕ) :
    Projective (((single₀ (ModuleCat.{v} R)).obj M).X n) ∧
      Module.Finite R (((single₀ (ModuleCat.{v} R)).obj M).X n) := by
  match n with
  | 0 => exact ⟨inferInstance, inferInstanceAs (Module.Finite R M)⟩
  | (n + 1) =>
      exact projective_and_finite_of_isZero
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia))

/-- Over a Noetherian ring, a finite module of projective dimension at most `d` has a resolution of
length `d` by finite projective modules. -/
@[ega "0 17.2.1" "One direction", ega "0 17.2.2"]
private lemma exists_leftResolution_projective_finite [IsNoetherianRing R] [Small.{v} R] (d : ℕ) :
    ∀ M : ModuleCat.{v} R, Module.Finite R M → HasProjectiveDimensionLE M d →
      ∃ F : ObjectProperty.LeftResolution
          (fun N : ModuleCat.{v} R ↦ Projective N ∧ Module.Finite R N) M,
        ∀ i, d < i → IsZero (F.complex.X i) := by
  induction d with
  | zero =>
      intro M hM h
      have : Projective M := projective_iff_hasProjectiveDimensionLT_one.2 h
      exact ⟨leftResolutionOfProjectiveResolution (ProjectiveResolution.self M)
        (projective_and_finite_single₀ M),
        fun i hi ↦ HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia)⟩
  | succ d ih =>
      intro M hM h
      obtain ⟨P, _, _, _, _, f, hf⟩ := exists_surjective_of_free_of_finite.{v} R M
      let S : ShortComplex (ModuleCat.{v} R) := f.shortComplexKer
      have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hf
      have hP : Projective S.X₂ ∧ Module.Finite R S.X₂ :=
        ⟨ModuleCat.projective_of_free (Module.Free.chooseBasis R P),
          inferInstanceAs (Module.Finite R P)⟩
      obtain ⟨G, hG⟩ := ih S.X₁ (inferInstanceAs (Module.Finite R (LinearMap.ker f)))
        ((hS.hasProjectiveDimensionLT_X₃_iff d hP.1).1 h)
      obtain ⟨F, hF₀, hF⟩ := hS.exists_projectiveResolution_X₃
        (G.toProjectiveResolution fun n ↦ (G.property n).1) hP.1
      refine ⟨leftResolutionOfProjectiveResolution F fun n ↦ ?_, fun i hi ↦ ?_⟩
      · cases n with
        | zero => exact hF₀ ▸ hP
        | succ n => exact hF n ▸ G.property n
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hi
        exact (hF (d + 1 + i)).symm ▸ hG _ (by lia)

end Modules

open CategoryTheory Limits in
/-- **Stacks 0CXE.** Let `R` be a Noetherian ring and `M` a finite `R`-module. `M` has projective
dimension at most `d` if and only if it has a resolution by finite projective modules whose terms
vanish in degrees `> d`. -/
@[stacks 0CXE, ega "0 17.2.2",
  ega "0 17.2.1" "partial"]
theorem _root_.ModuleCat.hasProjectiveDimensionLE_iff_exists_leftResolution_projective_finite
    {R : Type u} [Ring R] [IsNoetherianRing R] [Small.{v} R] (M : ModuleCat.{v} R)
    [Module.Finite R M] (d : ℕ) :
    HasProjectiveDimensionLE M d ↔
      ∃ F : ObjectProperty.LeftResolution
          (fun N : ModuleCat.{v} R ↦ Projective N ∧ Module.Finite R N) M,
        ∀ i, d < i → IsZero (F.complex.X i) := by
  refine ⟨exists_leftResolution_projective_finite d M inferInstance, fun ⟨F, hF⟩ ↦ ?_⟩
  have h : ∃ G : ObjectProperty.LeftResolution (isProjective (ModuleCat.{v} R)) M,
      ∀ i, d < i → IsZero (G.complex.X i) :=
    ⟨leftResolutionOfProjectiveResolution (F.toProjectiveResolution fun n ↦ (F.property n).1)
      (fun n ↦ (F.property n).1), hF⟩
  exact ((CategoryTheory.hasProjectiveDimensionLE_tfae_leftResolution M d).out 2 1).mp h

end DCAG.FiniteProjectiveResolution
