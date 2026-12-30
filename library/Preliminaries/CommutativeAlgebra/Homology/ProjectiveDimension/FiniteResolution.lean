/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/ProjectiveDimension/FiniteResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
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

open CategoryTheory Limits ChainComplex HomologicalComplex DCAG.ProjectiveDimension

section Helpers

variable {C : Type u} [Category.{v} C] [Abelian C]

/-! ### Splicing a resolution onto a short exact sequence -/

section Splice

variable {S : ShortComplex C} (F : ProjectiveResolution S.X₁)

/-- The complex `⋯ → F₁ → F₀ → P` built from a short exact sequence `S : 0 → Z → P → Y → 0` and a
projective resolution `F` of `Z`: it is `P` in degree `0` and `F.complex.X i` in degree `i + 1`,
the differential in degree `1` being the composite `F₀ → Z → P`. -/
private noncomputable def spliceComplex : ChainComplex C ℕ :=
  F.complex.augment (πZero F ≫ S.f) (by rw [← Category.assoc, d_comp_πZero, zero_comp])

private lemma πZero_comp_f_comp_g : (πZero F ≫ S.f) ≫ S.g = 0 := by
  rw [Category.assoc, S.zero, comp_zero]

/-- The augmentation of the spliced complex is `P → Y`. -/
private noncomputable def spliceπ : spliceComplex F ⟶ (single₀ C).obj S.X₃ :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨S.g, πZero_comp_f_comp_g F⟩

private lemma spliceπ_f_zero : (spliceπ F).f 0 = S.g :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- The spliced complex is exact in the positive degrees: in degree `1` because `F₀ → Z` is a
cokernel of `F₁ → F₀` and `Z → P` is a monomorphism, and above that by exactness of `F`. -/
private lemma exactAt_spliceComplex_succ (hS : S.ShortExact) (n : ℕ) :
    (spliceComplex F).ExactAt (n + 1) := by
  have := hS.mono_f
  match n with
  | 0 => exact (exactAt_augment_one _ _ _).2 (exact_of_comp_mono (exact₀' F) _)
  | (n + 1) => exact (exactAt_augment_succ_succ _ _ _ n).2 (F.complex_exactAt_succ n)

/-- **Splicing.** Let `0 → Z → P → Y → 0` be a short exact sequence and let `Q` be a class of
objects containing `P`. A resolution `F` of `Z` by projective objects of `Q` is prepended to `P` to
give a resolution of `Y` by objects of `Q`, whose complex is `P` in degree `0` and
`F.complex.X i` in degree `i + 1`. -/
private noncomputable def prepend {Q : ObjectProperty C} (hS : S.ShortExact)
    (hQ : ∀ n, Q (F.complex.X n)) (hP : Q S.X₂) : Q.LeftResolution S.X₃ where
  complex := spliceComplex F
  property n := match n with
    | 0 => hP
    | (n + 1) => hQ n
  π := spliceπ F
  quasiIso := ⟨fun n => by
    match n with
    | 0 =>
        have := epi_πZero F
        exact quasiIsoAt_zero_of _ (spliceπ_f_zero F)
          (πZero_comp_f_comp_g F)
          (exact_of_epi_comp (p := πZero F) hS.exact _) hS.epi_g
    | (n + 1) =>
        rw [quasiIsoAt_iff_exactAt']
        · exact exactAt_spliceComplex_succ F hS n
        · apply ChainComplex.exactAt_succ_single_obj⟩

private lemma prepend_complex_X_succ {Q : ObjectProperty C} (hS : S.ShortExact)
    (hQ : ∀ n, Q (F.complex.X n)) (hP : Q S.X₂) (i : ℕ) :
    (prepend F hS hQ hP).complex.X (i + 1) = F.complex.X i := rfl

/-- Splicing raises by exactly one the degree above which the terms of the resolution vanish. -/
private lemma isZero_prepend_complex_X {Q : ObjectProperty C} (hS : S.ShortExact)
    (hQ : ∀ n, Q (F.complex.X n)) (hP : Q S.X₂) {d : ℕ}
    (hF : ∀ i, d < i → IsZero (F.complex.X i)) (i : ℕ) (hi : d + 1 < i) :
    IsZero ((prepend F hS hQ hP).complex.X i) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [prepend_complex_X_succ]
  exact hF j (by omega)

end Splice

end Helpers

section Modules

variable {R : Type u} [Ring R]

/-- A finite module over a ring `R` small in the universe `v` is a quotient of a finite free module
in that universe. This is `Module.exists_finite_presentation` with the commutativity of `R`
dropped, which its proof does not use. -/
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

/-- The terms of the resolution of a finite projective module `M` by itself are finite projective:
they are `M` in degree `0` and zero above it. -/
private lemma projective_and_finite_single₀ (M : ModuleCat.{v} R) [Projective M]
    [Module.Finite R M] (n : ℕ) :
    Projective (((single₀ (ModuleCat.{v} R)).obj M).X n) ∧
      Module.Finite R (((single₀ (ModuleCat.{v} R)).obj M).X n) := by
  match n with
  | 0 => exact ⟨inferInstance, inferInstanceAs (Module.Finite R M)⟩
  | (n + 1) =>
      exact projective_and_finite_of_isZero
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega))

/-- Over a Noetherian ring, a finite module of projective dimension at most `d` admits a resolution
of length `d` by finite projective modules. The induction on `d` is dimension shifting along
`0 → Ker(P₀ → M) → P₀ → M → 0` for a finite free `P₀` covering `M`: the kernel is finite because
`R` is Noetherian, has projective dimension at most `d - 1`, and its resolution is prepended to
`P₀`. -/
@[ega "0 17.2.1" "One direction", ega "0 17.2.2"]
private lemma exists_leftResolution_projective_finite [IsNoetherianRing R] [Small.{v} R] (d : ℕ) :
    ∀ M : ModuleCat.{v} R, Module.Finite R M → HasProjectiveDimensionLE M d →
      ∃ F : ObjectProperty.LeftResolution
          (fun N : ModuleCat.{v} R => Projective N ∧ Module.Finite R N) M,
        ∀ i, d < i → IsZero (F.complex.X i) := by
  induction d with
  | zero =>
      intro M hM h
      have : Projective M := projective_iff_hasProjectiveDimensionLT_one.2 h
      exact ⟨leftResolutionOfProjectiveResolution (ProjectiveResolution.self M)
        (projective_and_finite_single₀ M),
        fun i hi => HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)⟩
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
      exact ⟨prepend (G.toProjectiveResolution (fun n => (G.property n).1)) hS G.property hP,
        isZero_prepend_complex_X _ hS G.property hP hG⟩

end Modules

@[expose] public section

open CategoryTheory Limits in
/-- **Stacks 0CXE.** Let `R` be a Noetherian ring, let `M` be a finite `R`-module and let `d : ℕ`.
Then `M` has projective dimension at most `d` — equivalently, by Stacks 0CXC, `M` has a resolution
of length `d` by projectives — if and only if `M` has a resolution `0 → P_d → ⋯ → P₀ → M → 0` by
*finite projective* modules, that is, a left resolution `F` of `M` by projective modules that are
finite over `R`, with `F.complex.X i = 0` for `i > d`. -/
@[stacks 0CXE "Condition (6) is added to Lemma 0CXC by stating its equivalence with item 1 of
that lemma's `TFAE`. A resolution `0 → P_d → ⋯ → P₀ → M → 0` by finite projectives is an
`ObjectProperty.LeftResolution` for the class of finite projective modules (00LQ), the notion
0CXC, 0CXD and 00O7 use, vanishing in degrees `> d`; stated for a not necessarily commutative
ring.", ega "0 17.2.2",
  ega "0 17.2.1" "partial"]
public theorem _root_.ModuleCat.hasProjectiveDimensionLE_iff_exists_leftResolution_projective_finite
    {R : Type u} [Ring R] [IsNoetherianRing R] [Small.{v} R] (M : ModuleCat.{v} R)
    [Module.Finite R M] (d : ℕ) :
    HasProjectiveDimensionLE M d ↔
      ∃ F : ObjectProperty.LeftResolution
          (fun N : ModuleCat.{v} R => Projective N ∧ Module.Finite R N) M,
        ∀ i, d < i → IsZero (F.complex.X i) := by
  refine ⟨exists_leftResolution_projective_finite d M inferInstance, fun ⟨F, hF⟩ => ?_⟩
  have h : ∃ G : ObjectProperty.LeftResolution (isProjective (ModuleCat.{v} R)) M,
      ∀ i, d < i → IsZero (G.complex.X i) :=
    ⟨leftResolutionOfProjectiveResolution (F.toProjectiveResolution fun n => (F.property n).1)
      (fun n => (F.property n).1), hF⟩
  exact ((CategoryTheory.hasProjectiveDimensionLE_tfae_leftResolution M d).out 2 1).mp h

end

end DCAG.FiniteProjectiveResolution

@[expose] public section

end
