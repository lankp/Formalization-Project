/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Cech/FirstVanishingAndSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.CohomologyOnSites.Cech.ComplexOfAFamily
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Preliminaries.CohomologyOnSites.Cech.DegreeZeroAndSheafCondition
import Preliminaries.SitesAndSheaves.LocalImageSheaf
import Preliminaries.Tags.StacksAttribute

/-!
# The first Čech cohomology and sections

Let `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` be a short exact sequence of sheaves of abelian groups. If the first Čech
cohomology of `F₁` vanishes for a cofinal system of coverings of `U`, then `F₂(U) ⟶ F₃(U)` is
surjective.

## Main results

* `DCAG.CechSite.surjective_on_sections_of_isZero_cechCohomology`

## References

* [Stacks Project, Tag 03F8](https://stacks.math.columbia.edu/tag/03F8)
-/

@[expose] public section

universe w v u a

namespace DCAG.CechSite

open CategoryTheory CategoryTheory.Limits Opposite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The Čech complexes of a short exact sequence of sheaves form a left exact sequence in each
degree. -/
private theorem cechComplex_exact [HasSheafify J AddCommGrpCat.{a}]
    [HasProducts.{w} AddCommGrpCat.{a}] {S : ShortComplex (Sheaf J AddCommGrpCat.{a})}
    (hS : S.ShortExact) {U : C} (E : PreZeroHypercover.{w} U)
    [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun a ↦ Over.mk (E.f (i a)))] (n : ℕ) :
    Function.Injective (((cechComplexFunctor E).map S.f.hom).f n) ∧
      ∀ x, ((cechComplexFunctor E).map S.g.hom).f n x = 0 →
        ∃ y, ((cechComplexFunctor E).map S.f.hom).f n y = x := by
  let T := sheafToPresheaf J AddCommGrpCat.{a} ⋙ cechComplexFunctor E ⋙
    HomologicalComplex.eval _ _ n
  have := hS.mono_f
  exact ⟨(AddCommGrpCat.mono_iff_injective _).1 (inferInstanceAs (Mono (T.map S.f))),
    (ShortComplex.ab_exact_iff _).1
      (hS.exact.map_of_mono_of_preservesKernel T hS.mono_f inferInstance)⟩

/-- Let `K₁ ⟶ K₂ ⟶ K₃` be complexes such that the first cohomology of `K₁` vanishes, the sequence is
exact in degree one and `K₁ ⟶ K₂` is injective in degree two. If the image in `K₃` of an element of
degree zero of `K₂` is a cocycle, then it is the image of a cocycle. -/
private theorem exists_cocycle {K₁ K₂ K₃ : CochainComplex AddCommGrpCat.{a} ℕ} (f : K₁ ⟶ K₂)
    (g : K₂ ⟶ K₃) (hfg : f ≫ g = 0) (h₂ : Function.Injective (f.f 2))
    (h₁ : ∀ x, g.f 1 x = 0 → ∃ y, f.f 1 y = x) (h : K₁.ExactAt 1) (x : K₂.X 0)
    (hx : K₃.d 0 1 (g.f 0 x) = 0) : ∃ z, K₂.d 0 1 z = 0 ∧ g.f 0 z = g.f 0 x := by
  have hf (n : ℕ) (y) : K₂.d n (n + 1) (f.f n y) = f.f (n + 1) (K₁.d n (n + 1) y) :=
    ConcreteCategory.congr_hom (f.comm n (n + 1)) y
  obtain ⟨c, hc⟩ := h₁ (K₂.d 0 1 x) ((ConcreteCategory.congr_hom (g.comm 0 1) x).symm.trans hx)
  have hdc : K₁.d 1 2 c = 0 := h₂ ((hf 1 c).symm.trans ((congrArg (K₂.d 1 2) hc).trans
    ((ConcreteCategory.congr_hom (K₂.d_comp_d 0 1 2) x).trans (map_zero _).symm)))
  obtain ⟨t, rfl⟩ := (ShortComplex.ab_exact_iff _).1
    ((K₁.exactAt_iff' 0 1 2 (by simp) (by simp)).1 h) c hdc
  refine ⟨x - f.f 0 t, (map_sub _ _ _).trans (sub_eq_zero.2 ((hf 0 t).trans hc).symm), ?_⟩
  exact (map_sub _ _ _).trans ((congrArg (g.f 0 x - ·) (ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom hfg 0) t)).trans (sub_zero _))

/-- A section of `F₃` that lifts to `F₂` over the members of a covering is the image of a section of
`F₂` if the first Čech cohomology of `F₁` vanishes for the covering. -/
private theorem exists_section_of_isZero_cechCohomology [HasSheafify J AddCommGrpCat.{a}]
    [HasProducts.{w} AddCommGrpCat.{a}] {S : ShortComplex (Sheaf J AddCommGrpCat.{a})}
    (hS : S.ShortExact) {U : C} (E : PreZeroHypercover.{w} U)
    [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun a ↦ Over.mk (E.f (i a)))]
    (hE : E.sieve₀ ∈ J U) (s : S.X₃.obj.obj (op U))
    (hs : E.sieve₀ ≤ Presheaf.imageSieve S.g.hom s) (h : IsZero (cechCohomology E S.X₁.obj 1)) :
    ∃ u, S.g.hom.app (op U) u = s := by
  have hlift (i : Fin 1 → E.I₀) :
      ∃ x, S.g.hom.app (op (∏ᶜ fun k ↦ Over.mk (E.f (i k))).left) x =
        S.X₃.obj.map (∏ᶜ fun k ↦ Over.mk (E.f (i k))).hom.op s := by
    rw [← Over.w (Pi.π (fun k ↦ Over.mk (E.f (i k))) 0)]
    exact (Presheaf.imageSieve _ s).downward_closed (hs _ (E.sieve₀_f (i 0))) _
  choose y hy using hlift
  obtain ⟨x, hx⟩ := exists_cechComplexπ_eq E S.X₂.obj 0 y
  have hgx : ((cechComplexFunctor E).map S.g.hom).f 0 x = cechAugmentation E S.X₃.obj s :=
    cechComplex_ext fun i ↦
      (ConcreteCategory.congr_hom (cechComplexFunctor_map_f_comp_π E S.g.hom 0 i) x).trans
        ((congrArg _ (hx i)).trans ((hy i).trans
          (ConcreteCategory.congr_hom (cechAugmentation_comp_π E S.X₃.obj i) s).symm))
  have hfg : (cechComplexFunctor E).map S.f.hom ≫ (cechComplexFunctor E).map S.g.hom = 0 := by
    rw [← Functor.map_comp, ← ObjectProperty.FullSubcategory.comp_hom, S.zero]
    exact (cechComplexFunctor E).map_zero _ _
  obtain ⟨z, hz, hgz⟩ := exists_cocycle _ _ hfg (cechComplex_exact hS E 2).1
    (cechComplex_exact hS E 1).2 ((HomologicalComplex.exactAt_iff_isZero_homology _ _).2 h) x
      ((congrArg _ hgx).trans (ConcreteCategory.congr_hom (cechAugmentation_comp_d E S.X₃.obj) s))
  obtain ⟨u, rfl⟩ := exists_cechAugmentation_eq E S.X₂.property hE z hz
  exact ⟨u, cechAugmentation_injective E S.X₃.property hE ((ConcreteCategory.congr_hom
    (cechAugmentation_naturality E S.g.hom) u).symm.trans (hgz.trans hgx))⟩

/-- Let `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` be a short exact sequence of sheaves of abelian groups. If the first
Čech cohomology of `F₁` vanishes for the coverings of a cofinal system of coverings of `U`, then
`F₂(U) ⟶ F₃(U)` is surjective. -/
@[stacks 03F8]
theorem surjective_on_sections_of_isZero_cechCohomology
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J (AddCommGrpCat.{max a w})]
    (S : ShortComplex (Sheaf J (AddCommGrpCat.{max a w}))) (hS : S.ShortExact)
    (U : C) (Cov : Set (PreZeroHypercover.{w} U))
    (hCov : ∀ E ∈ Cov, E.sieve₀ ∈ J U)
    (hcofinal : ∀ R ∈ J U, ∃ E : PreZeroHypercover.{w} U, E ∈ Cov ∧ E.sieve₀ ≤ R)
    (hproducts : ∀ (E : PreZeroHypercover.{w} U), E ∈ Cov →
      ∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun a ↦ Over.mk (E.f (i a))))
    (hH1 : ∀ (E : PreZeroHypercover.{w} U) (hE : E ∈ Cov),
      letI := hproducts E hE
      IsZero (cechCohomology E
        ((sheafToPresheaf J (AddCommGrpCat.{max a w})).obj S.X₁) 1)) :
    Function.Surjective
      (((sheafToPresheaf J (AddCommGrpCat.{max a w})).map S.g).app (op U)) := by
  intro s
  have := hS.epi_g
  obtain ⟨E, hE, hEs⟩ := hcofinal _
    ((DCAG.Sites.LocalImage.epi_localSurjective J S.g).imageSieve_mem s)
  have := hproducts E hE
  exact exists_section_of_isZero_cechCohomology hS E (hCov E hE) s hEs (hH1 E hE)

end DCAG.CechSite
