/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/Localization/Resolutions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Localization.Resolution
public import Preliminaries.DerivedCategories.Localization.Pretriangulated

/-!
# Localization of a subcategory with enough resolutions

Let `W` be a saturated multiplicative system compatible with the triangulation of a pretriangulated
category `C`, and let `P` be a triangulated subcategory. The morphisms of `P` in `W` form such a
system in `P`. If every object of `C` has a left resolution by `P`, then the localizations of `P`
and `C` are equivalent.

## Main results

* `isSaturated_and_isCompatibleWithTriangulation_inverseImage_ι_and_isLocalizedEquivalence`

## References

* [Stacks Project, Tag 0GSL](https://stacks.math.columbia.edu/tag/0GSL)
-/

@[expose] public section

universe v₁ v₂ v u₁ u₂ u

/-! ### Localizing a subcategory with enough resolutions -/

section Resolutions

open CategoryTheory Limits MorphismProperty Pretriangulated

section Localizer

variable {C₁ : Type u₁} {C₂ : Type u₂} [Category.{v₁} C₁] [Category.{v₂} C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂} (Φ : LocalizerMorphism W₁ W₂)
  [Φ.IsInduced] [Φ.functor.Full] [Φ.HasLeftResolutions]

/-- Every morphism of `W₂` into an object of `C₁` is dominated by a morphism of `W₁`. -/
private lemma exists_leftResolution_map_eq [W₂.IsMultiplicative] {Z : C₂} {X : C₁}
    (s : Z ⟶ Φ.functor.obj X) (hs : W₂ s) :
    ∃ (ρ : Φ.LeftResolution Z) (u : ρ.X₁ ⟶ X), Φ.functor.map u = ρ.w ≫ s ∧ W₁ u := by
  let ρ : Φ.LeftResolution Z := Classical.arbitrary _
  exact ⟨ρ, Φ.functor.preimage (ρ.w ≫ s), by simp,
    Φ.inverseImage_eq.le _ (by simpa using W₂.comp_mem _ _ ρ.hw hs)⟩

variable [W₂.HasRightCalculusOfFractions]

private lemma full_localizedFunctor : (Φ.localizedFunctor W₁.Q W₂.Q).Full := by
  let G := Φ.localizedFunctor W₁.Q W₂.Q
  have e : Φ.functor ⋙ W₂.Q ≅ W₁.Q ⋙ G := CatCommSq.iso Φ.functor W₁.Q W₂.Q G
  refine G.full_of_comp_essSurj W₁.Q fun X₁ X₂ φ ↦ ?_
  obtain ⟨ψ, hψ⟩ := Localization.exists_rightFraction W₂.Q W₂ (e.hom.app X₁ ≫ φ ≫ e.inv.app X₂)
  obtain ⟨ρ, u, hu, huW⟩ := exists_leftResolution_map_eq Φ ψ.s ψ.hs
  let g : W₁.RightFraction X₁ X₂ := ⟨u, huW, Φ.functor.preimage (ρ.w ≫ ψ.f)⟩
  have hφ : e.hom.app X₁ ≫ φ = ψ.map W₂.Q (Localization.inverts _ _) ≫ e.hom.app X₂ := by
    simp [← hψ]
  have := Localization.inverts W₁.Q W₁ _ huW
  refine ⟨g.map W₁.Q (Localization.inverts _ _), ?_⟩
  rw [← cancel_epi (G.map (W₁.Q.map g.s)), ← G.map_comp, RightFraction.map_s_comp_map,
    ← cancel_epi (e.hom.app ρ.X₁)]
  refine (e.hom.naturality g.f).symm.trans (.trans ?_ (e.hom.naturality_assoc g.s φ))
  rw [hφ]
  simp only [g, hu, Functor.comp_map, Functor.map_preimage, Functor.map_comp, Category.assoc,
    RightFraction.map_s_comp_map_assoc]

variable [Φ.functor.Faithful]

private lemma faithful_localizedFunctor [W₁.HasLeftCalculusOfFractions] :
    (Φ.localizedFunctor W₁.Q W₂.Q).Faithful := by
  let G := Φ.localizedFunctor W₁.Q W₂.Q
  have e : Φ.functor ⋙ W₂.Q ≅ W₁.Q ⋙ G := CatCommSq.iso Φ.functor W₁.Q W₂.Q G
  refine Functor.faithful_of_comp_of_hasLeftCalculusOfFractions W₁.Q W₁ G fun X₁ X₂ f g h ↦ ?_
  have h₂ : W₂.Q.map (Φ.functor.map f) = W₂.Q.map (Φ.functor.map g) :=
    (cancel_mono (e.hom.app X₂)).1 ((e.hom.naturality f).trans
      (congr(_ ≫ $h).trans (e.hom.naturality g).symm))
  obtain ⟨Z, s, hs, fac⟩ := (map_eq_iff_precomp W₂.Q W₂ _ _).1 h₂
  obtain ⟨ρ, u, hu, huW⟩ := exists_leftResolution_map_eq Φ s hs
  have := Localization.inverts W₁.Q W₁ _ huW
  rw [← cancel_epi (W₁.Q.map u), ← W₁.Q.map_comp, ← W₁.Q.map_comp]
  exact congr(W₁.Q.map $(Φ.functor.map_injective (by
    simp only [Functor.map_comp, hu, Category.assoc, fac])))

/-- A fully faithful functor with left resolutions induces an equivalence of localizations. -/
private lemma isLocalizedEquivalence_of_hasLeftResolutions [W₁.HasLeftCalculusOfFractions] :
    Φ.IsLocalizedEquivalence := by
  let G := Φ.localizedFunctor W₁.Q W₂.Q
  have : G.Full := full_localizedFunctor Φ
  have : G.Faithful := faithful_localizedFunctor Φ
  have : G.EssSurj := by
    have h := Φ.essSurj_of_hasLeftResolutions W₂.Q
    refine ⟨fun Y ↦ ?_⟩
    obtain ⟨X, ⟨i⟩⟩ := h.mem_essImage Y
    exact ⟨W₁.Q.obj X, ⟨((CatCommSq.iso Φ.functor W₁.Q W₂.Q G).app X).symm ≪≫ i⟩⟩
  have : G.IsEquivalence := { }
  exact LocalizerMorphism.IsLocalizedEquivalence.mk' Φ W₁.Q W₂.Q G

end Localizer

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (P : ObjectProperty C) [P.IsTriangulated] (W : MorphismProperty C)

/-- Let `W` be a saturated multiplicative system compatible with the triangulation of `C`, and let
`P` be a triangulated subcategory. The morphisms of `P` in `W` form a saturated multiplicative
system compatible with the triangulation of `P`. If every object of `C` has a left resolution by
`P`, then the inclusion of `P` induces an equivalence of the localizations. -/
@[stacks 0GSL, sga "4½ Etat_0 2.4.2" "(a)"]
theorem isSaturated_and_isCompatibleWithTriangulation_inverseImage_ι_and_isLocalizedEquivalence
    (hW : W.IsSaturated) [W.IsCompatibleWithTriangulation] :
    (W.inverseImage P.ι).IsSaturated ∧
      (W.inverseImage P.ι).IsCompatibleWithTriangulation ∧
      (({ functor := P.ι, map := le_rfl } :
            LocalizerMorphism (W.inverseImage P.ι) W).HasLeftResolutions →
        ({ functor := P.ι, map := le_rfl } :
          LocalizerMorphism (W.inverseImage P.ι) W).IsLocalizedEquivalence) := by
  have := hW.hasLeftCalculusOfFractions
  have := hW.hasRightCalculusOfFractions
  have hQ : W.Q.IsTriangulated := Triangulated.Localization.isTriangulated_functor W.Q W
  have key : W.inverseImage P.ι = (isomorphisms W.Localization).inverseImage (P.ι ⋙ W.Q) :=
    congr(MorphismProperty.inverseImage $(hW.invertedClosure_eq.symm) P.ι)
  have h12 := Functor.isSaturated_and_isCompatibleWithTriangulation_inverseImage_isomorphisms
    (P.ι ⋙ W.Q)
  rw [← key] at h12
  refine ⟨h12.1, h12.2, fun hres ↦ ?_⟩
  have := h12.1.hasLeftCalculusOfFractions
  have : ({ functor := P.ι, map := le_rfl } :
      LocalizerMorphism (W.inverseImage P.ι) W).IsInduced := ⟨rfl⟩
  exact isLocalizedEquivalence_of_hasLeftResolutions _

end CategoryTheory.ObjectProperty

end Resolutions

end
