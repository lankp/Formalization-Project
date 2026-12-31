/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/Bijective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.Bijective
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Comparison

/-!
# The twists of a degreewise localization

Let `φ : 𝒜 → ℬ` be a graded ring map that is the localization at an element `g` of degree
zero in every degree.  Then the map from the sections of `𝒪(n)` over an open `W` of `Proj 𝒜` on
which `g` does not vanish to those over its inverse image in `Proj ℬ` is bijective.

## Main results

* `DCAG.ProjTwistComparison.sectionsMap_eq_module`: the map of sections of `𝒪(n)` is that of the
  sheaves of the graded modules `A(n)` and `B(n)`.
* `DCAG.ProjTwistComparison.bijective_sectionsMap`: the statement on sections.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite HomogeneousIdeal
open AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u

attribute [local instance_reducible] ProjectiveSpectrum.top

namespace DCAG.ProjTwistComparison

variable {A B : Type u} {σ τ : Type u}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  (φ : 𝒜 →+*ᵍ ℬ) {g : A}

omit [GradedRing 𝒜] [GradedRing ℬ] in
/-- The map `φ` is a degreewise localization of the graded modules `A(n)` and `B(n)`. -/
theorem isAwayDegreewiseModule_twistGrading (h : DCAG.GradedLocalization.IsAwayDegreewise φ g)
    (n : ℤ) : DCAG.GradedLocalization.IsAwayDegreewiseModule φ (twistGrading (S := A) 𝒜 n)
      (twistGrading (S := B) ℬ n) φ.toRingHom.toSemilinearMap g where
  map_mem _ _ hm := map_mem_integerGrading φ hm
  surj i y hy := by
    rcases le_or_gt 0 (i + n) with hi | hi
    · simp only [twistGrading, integerGrading, hi, reduceIte, mem_homogeneousSubmodule] at hy ⊢
      exact h.surj _ y hy
    · rw [twistGrading, integerGrading_neg _ _ hi, Submodule.mem_bot] at hy
      exact ⟨0, 0, Submodule.zero_mem _, by simp [hy]⟩
  torsion i x hx hx0 := by
    rcases le_or_gt 0 (i + n) with hi | hi
    · simp only [twistGrading, integerGrading, hi, reduceIte, mem_homogeneousSubmodule] at hx
      exact h.torsion _ x hx hx0
    · rw [twistGrading, integerGrading_neg _ _ hi, Submodule.mem_bot] at hx
      exact ⟨0, by simp [hx]⟩

/-- The map of local rings is the map of localizations of the regular modules. -/
theorem fibreMap_eq_module (hφ : ℬ₊ ≤ 𝒜₊.map φ) (y : ProjectiveSpectrum ℬ) :
    fibreMap φ hφ y = ProjModuleComparison.fibreMap φ hφ φ.toRingHom.toSemilinearMap y := by
  funext z
  induction z using LocalizedModule.induction_on with
  | h m s =>
    exact (fibreMap_mk φ hφ y m s).trans
      (ProjModuleComparison.fibreMap_mk φ hφ φ.toRingHom.toSemilinearMap y m s).symm

/-- The map of sections of `𝒪(n)` is that of the sheaves of the graded modules `A(n)` and `B(n)`. -/
theorem sectionsMap_eq_module (hφ : ℬ₊ ≤ 𝒜₊.map φ) (n : ℤ)
    (W : Opens (ProjectiveSpectrum.top 𝒜)) :
    sectionsMap φ hφ n W = ProjModuleComparison.sectionsMap φ hφ φ.toRingHom.toSemilinearMap
      (fun _ _ hm ↦ map_mem_integerGrading φ hm) W :=
  funext fun _ ↦ Subtype.ext (funext fun y ↦ congrFun (fibreMap_eq_module φ hφ y.1) _)

/-- If `g` does not vanish on `W`, the map of sections of `𝒪(n)` over `W` is injective. -/
theorem injective_sectionsMap (h : DCAG.GradedLocalization.IsAwayDegreewise φ g)
    (hg : g ∈ 𝒜 0) (hφ : ℬ₊ ≤ 𝒜₊.map φ) (n : ℤ) (W : Opens (ProjectiveSpectrum.top 𝒜))
    (hW : ∀ x : W, g ∉ x.1.asHomogeneousIdeal) :
    Function.Injective (sectionsMap φ hφ n W) :=
  sectionsMap_eq_module φ hφ n W ▸ ProjModuleComparison.injective_sectionsMap φ hφ _ _ h hg
    (isAwayDegreewiseModule_twistGrading φ h n) W hW

/-- If `g` does not vanish on `W`, the map of sections of `𝒪(n)` over `W` is surjective. -/
theorem surjective_sectionsMap (h : DCAG.GradedLocalization.IsAwayDegreewise φ g)
    (hg : g ∈ 𝒜 0) (hφ : ℬ₊ ≤ 𝒜₊.map φ) (n : ℤ) (W : Opens (ProjectiveSpectrum.top 𝒜))
    (hW : ∀ x : W, g ∉ x.1.asHomogeneousIdeal) :
    Function.Surjective (sectionsMap φ hφ n W) :=
  sectionsMap_eq_module φ hφ n W ▸ ProjModuleComparison.surjective_sectionsMap φ hφ _ _ h hg
    (isAwayDegreewiseModule_twistGrading φ h n) W hW

/-- If `g` does not vanish on `W`, the map from the sections of `𝒪(n)` over `W` to those over the
inverse image of `W` is bijective. -/
theorem bijective_sectionsMap (h : DCAG.GradedLocalization.IsAwayDegreewise φ g)
    (hg : g ∈ 𝒜 0) (hφ : ℬ₊ ≤ 𝒜₊.map φ) (n : ℤ) (W : Opens (ProjectiveSpectrum.top 𝒜))
    (hW : ∀ x : W, g ∉ x.1.asHomogeneousIdeal) :
    Function.Bijective (sectionsMap φ hφ n W) :=
  ⟨injective_sectionsMap φ h hg hφ n W hW, surjective_sectionsMap φ h hg hφ n W hW⟩

end DCAG.ProjTwistComparison
