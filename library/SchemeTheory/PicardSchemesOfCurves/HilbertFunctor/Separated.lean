/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, texts, proofs;
the condition that X be separated removed.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.ClosedImmersion
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Hilbert schemes of points are separated

Two families of closed subschemes of degree $d$ over $T$ agree on a closed subscheme of $T$, so a
scheme that represents the Hilbert functor has a closed diagonal.

## Main results

* `DCAG.Hilbert.isSeparated_of_representsHilbertFunctorOfRank`: a scheme $H$ over $S$ that
  represents a Hilbert functor $\mathrm{Hilb}^d_{X/S}$ is separated over $S$. No condition on $X$ is
  needed.

## References

* [Stacks Project, Tag 0B98](https://stacks.math.columbia.edu/tag/0B98)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Hilbert

variable {S : Scheme.{u}} {X H : Over S} {d : ℕ} (hH : RepresentsHilbertFunctorOfRank X H d)
include hH

/-- For morphisms `f₁, f₂ : T ⟶ H` there is a closed subscheme of `T` through which `g : T' ⟶ T`
factors if and only if the family of `g ≫ f₁` lies in the family of `g ≫ f₂`. -/
private theorem exists_isClosedImmersion_comp_eq_iff_family_le {T : Over S} (f₁ f₂ : T ⟶ H) :
    ∃ (W : Over S) (j : W ⟶ T), IsClosedImmersion j.left ∧ ∀ (T' : Over S) (g : T' ⟶ T),
      (∃ h : T' ⟶ W, h ≫ j = g) ↔
        (hH.family (g ≫ f₂)).ideal ≤ (hH.family (g ≫ f₁)).ideal := by
  obtain ⟨W, j, hj, hW⟩ :=
    (hH.family f₁).exists_isClosedImmersion_comp_eq_iff (hH.family f₂).ideal.subschemeι
  refine ⟨W, j, hj, fun T' g ↦ ?_⟩
  rw [hW, Scheme.IdealSheafData.ker_subschemeι, hH.family_comp, hH.family_comp,
    baseChange_ideal X g (hH.family f₂)]

/-- **The locus where two morphisms to a Hilbert scheme agree is closed**: for `f₁, f₂ : T ⟶ H`
there is a closed subscheme of `T` through which `g : T' ⟶ T` factors if and only if `g ≫ f₁ = g ≫
f₂`. -/
@[sga "3 XI 6.1" "special case"]
theorem RepresentsHilbertFunctorOfRank.exists_isClosedImmersion_comp_eq_iff {T : Over S}
    (f₁ f₂ : T ⟶ H) :
    ∃ (W : Over S) (j : W ⟶ T), IsClosedImmersion j.left ∧ ∀ (T' : Over S) (g : T' ⟶ T),
      (∃ h : T' ⟶ W, h ≫ j = g) ↔ g ≫ f₁ = g ≫ f₂ := by
  obtain ⟨W₁, j₁, hj₁, h₁⟩ := exists_isClosedImmersion_comp_eq_iff_family_le hH f₁ f₂
  obtain ⟨W₂, j₂, hj₂, h₂⟩ :=
    exists_isClosedImmersion_comp_eq_iff_family_le hH (j₁ ≫ f₂) (j₁ ≫ f₁)
  refine ⟨W₂, j₂ ≫ j₁, inferInstanceAs (IsClosedImmersion (j₂.left ≫ j₁.left)), fun T' g ↦
    ⟨?_, fun h ↦ ?_⟩⟩
  · rintro ⟨h, rfl⟩
    have e₁ := (h₁ T' ((h ≫ j₂) ≫ j₁)).mp ⟨_, rfl⟩
    have e₂ := (h₂ T' (h ≫ j₂)).mp ⟨_, rfl⟩
    simp only [Category.assoc] at e₁ e₂ ⊢
    exact hH.family.injective (HilbertFamily.ext (le_antisymm e₂ e₁))
  · obtain ⟨k, rfl⟩ := (h₁ T' g).mpr (by rw [h])
    obtain ⟨l, rfl⟩ := (h₂ T' k).mpr (by rw [← Category.assoc, ← Category.assoc, h])
    exact ⟨l, (Category.assoc _ _ _).symm⟩

/-- **Hilbert schemes of points are separated** [Stacks, Tag 0B98]: a scheme over `S` that
represents the degree-`d` Hilbert functor of `X` is separated over `S`. The cited result assumes
that `X` is separated over `S`. -/
@[stacks 0B98]
theorem isSeparated_of_representsHilbertFunctorOfRank : IsSeparated H.hom := by
  let T : Over S := Over.mk (pullback.fst H.hom H.hom ≫ H.hom)
  let f₁ : T ⟶ H := Over.homMk (pullback.fst H.hom H.hom) rfl
  let f₂ : T ⟶ H := Over.homMk (pullback.snd H.hom H.hom) pullback.condition.symm
  let δ : H ⟶ T := Over.homMk (pullback.diagonal H.hom) (by simp [T])
  have hδ₁ : δ ≫ f₁ = 𝟙 H := by ext; simp [δ, f₁]
  have hδ₂ : δ ≫ f₂ = 𝟙 H := by ext; simp [δ, f₂]
  obtain ⟨W, j, hj, h⟩ := hH.exists_isClosedImmersion_comp_eq_iff f₁ f₂
  obtain ⟨k, hk⟩ := (h H δ).mpr (hδ₁.trans hδ₂.symm)
  have hjf : j ≫ f₁ = j ≫ f₂ := (h W j).mp ⟨𝟙 W, Category.id_comp j⟩
  have hjδ : (j ≫ f₁) ≫ δ = j := by
    ext1
    refine pullback.hom_ext ?_ ?_
    · simp [δ, f₁]
    · simpa [δ, f₁, f₂] using congrArg CommaMorphism.left hjf
  have : Mono j := Over.mono_of_mono_left j
  have : IsIso k := ⟨j ≫ f₁, by rw [reassoc_of% hk, hδ₁],
    (cancel_mono j).mp (by rw [Category.assoc, hk, hjδ, Category.id_comp])⟩
  have hδ : k.left ≫ j.left = pullback.diagonal H.hom := congrArg CommaMorphism.left hk
  exact ⟨hδ ▸ inferInstance⟩

end DCAG.Hilbert

end
