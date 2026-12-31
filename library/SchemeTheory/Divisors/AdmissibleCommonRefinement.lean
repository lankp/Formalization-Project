/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/AdmissibleCommonRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.AdmissibleExtension
public import SchemeTheory.Divisors.Transform.InverseImageCentre
public import SchemeTheory.MoreOnFlatness.Blowup.Separation

/-!
# Sections and strict transforms for admissible blowups

Let `V` be an open of a scheme `X`. A `V`-admissible blowup has a section over every open subscheme
of `V`, and the strict transform of a scheme `Z` over `X` along it is an admissible blowup of `Z`
for the inverse image of `V`.

## Main results

* `AlgebraicGeometry.exists_section_of_isAdmissibleBlowup`
* `AlgebraicGeometry.isAdmissibleBlowup_strictTransformToSource`
* `AlgebraicGeometry.isClosedImmersion_lift_of_isProper`: the graph of two morphisms after proper
  modifications.

## References

* [Stacks Project, Tag 0F3X](https://stacks.math.columbia.edu/tag/0F3X)
* [Stacks Project, Tag 080E](https://stacks.math.columbia.edu/tag/080E)
* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
* [Stacks Project, Tag 01W6](https://stacks.math.columbia.edu/tag/01W6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- If `b` is an isomorphism over `V`, then every open immersion with image in `V` lifts along `b`.
-/
theorem exists_lift_of_isIso_morphismRestrict {X Y Z : Scheme.{u}} (b : Y ⟶ X) (V : X.Opens)
    [IsIso (b ∣_ V)] (j : Z ⟶ X) [IsOpenImmersion j] (hj : j.opensRange ≤ V) :
    ∃ v : Z ⟶ Y, v ≫ b = j := by
  have hrange : Set.range j.base ⊆ Set.range V.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact hj
  refine ⟨IsOpenImmersion.lift V.ι j hrange ≫ inv (b ∣_ V) ≫ (b ⁻¹ᵁ V).ι, ?_⟩
  calc IsOpenImmersion.lift V.ι j hrange ≫ inv (b ∣_ V) ≫ (b ⁻¹ᵁ V).ι ≫ b
      = IsOpenImmersion.lift V.ι j hrange ≫ inv (b ∣_ V) ≫ (b ∣_ V) ≫ V.ι := by
        rw [morphismRestrict_ι]
    _ = IsOpenImmersion.lift V.ι j hrange ≫ V.ι := by
        rw [IsIso.inv_hom_id_assoc]
    _ = j := IsOpenImmersion.lift_fac _ _ _

/-- Every open immersion with image in `V` lifts along a `V`-admissible blowup. -/
theorem exists_section_of_isAdmissibleBlowup {X X' Z : Scheme.{u}} {V : X.Opens} {b : X' ⟶ X}
    (hb : DCAG.Blowup.IsAdmissibleBlowup V b) (j : Z ⟶ X) [IsOpenImmersion j]
    (hj : j.opensRange ≤ V) : ∃ v : Z ⟶ X', v ≫ b = j := by
  obtain ⟨I, hfp, hdisj, e, he⟩ := (DCAG.Blowup.isAdmissibleBlowup_iff V b).mp hb
  have hsub : (V : Set X) ⊆ (I.support : Set X)ᶜ := fun x hx hc ↦
    Set.disjoint_left.mp hdisj hx hc
  have _ : IsIso (blowUpToBase I ∣_ V) :=
    isIso_blowUpToBase_restrict_of_subset_compl_support I V hsub
  obtain ⟨v₀, hv₀⟩ := exists_lift_of_isIso_morphismRestrict (blowUpToBase I) V j hj
  have hinv : e.inv ≫ b = blowUpToBase I := by rw [← he, Iso.inv_hom_id_assoc]
  exact ⟨v₀ ≫ e.inv, by rw [Category.assoc, hinv, hv₀]⟩

/-- Let `p : Z ⟶ X` be a morphism and `I` a center on `X` of finite presentation that does not meet
`V`. The strict transform of `Z` is a `p⁻¹ V`-admissible blowup of `Z`. -/
theorem isAdmissibleBlowup_strictTransformToSource {X Z : Scheme.{u}} (p : Z ⟶ X) (V : X.Opens)
    (I : X.IdealSheafData) (hI : FinitePresentation I.subschemeι)
    (hd : Disjoint (V : Set X) (I.support : Set X)) :
    DCAG.Blowup.IsAdmissibleBlowup (p ⁻¹ᵁ V)
      ((DCAG.StrictTransform.ideal p (blowUpToBase I) (exceptionalIdeal I)).subschemeι ≫
        pullback.fst p (blowUpToBase I)) := by
  refine (DCAG.Blowup.isAdmissibleBlowup_iff _ _).mpr
    ⟨I.comap p, finitePresentation_comap_subschemeι I p hI, ?_,
      (Over.forget Z).mapIso (strictTransformBlowUpIso p I), ?_⟩
  · rw [Set.disjoint_left]
    intro x hx hx'
    have h1 : p.base x ∈ (V : Set X) := hx
    have h2 : p.base x ∈ (I.support : Set X) := by
      have h : x ∈ ((I.comap p).support : Set Z) := hx'
      rwa [Scheme.IdealSheafData.support_comap] at h
    exact Set.disjoint_left.mp hd h1 h2
  · exact Over.w (strictTransformBlowUpIso p I).hom

/-- Let `s` be a section of `q : Z ⟶ X` over an open of `X` over which `q` is an isomorphism. The
image of `s` is the inverse image of this open. -/
theorem opensRange_eq_preimage_of_isIso_pullbackSnd {U Z X : Scheme.{u}}
    (s : U ⟶ Z) (q : Z ⟶ X) (j : U ⟶ X) [IsOpenImmersion s] [IsOpenImmersion j]
    (hs : s ≫ q = j) [IsIso (pullback.snd q j.opensRange.ι)] :
    s.opensRange = q ⁻¹ᵁ j.opensRange := by
  have hcond : s ≫ q = j.isoOpensRange.hom ≫ j.opensRange.ι := by
    rw [Scheme.Hom.isoOpensRange_hom_ι, hs]
  set l : U ⟶ pullback q j.opensRange.ι := pullback.lift s j.isoOpensRange.hom hcond with hl
  have hlsnd : l ≫ pullback.snd q j.opensRange.ι = j.isoOpensRange.hom := by
    rw [hl, pullback.lift_snd]
  have hiso : IsIso (l ≫ pullback.snd q j.opensRange.ι) := by rw [hlsnd]; infer_instance
  have hliso : IsIso l := IsIso.of_isIso_comp_right l (pullback.snd q j.opensRange.ι)
  have hlfst : l ≫ pullback.fst q j.opensRange.ι = s := by rw [hl, pullback.lift_fst]
  have hsurj : Function.Surjective l.base := (Scheme.homeoOfIso (asIso l)).surjective
  apply TopologicalSpace.Opens.ext
  change Set.range s.base = q.base ⁻¹' (j.opensRange : Set X)
  rw [← hlfst]
  change Set.range ((pullback.fst q j.opensRange.ι).base ∘ l.base) = _
  rw [Set.range_comp, Set.range_eq_univ.mpr hsurj, Set.image_univ,
    Scheme.Pullback.range_fst]
  simp

/-- Let `p₁ : Z ⟶ X₁` and `p₂ : Z ⟶ X₂` be morphisms over `S` such that `(p₁, p₂)` is a closed
immersion, `b₁ : Y₁ ⟶ X₁` and `b₂ : Y₂ ⟶ X₂` separated and `c : W ⟶ Z` proper. If `j₁` and `j₂` are
lifts of `c ≫ p₁` and `c ≫ p₂` to `Y₁` and `Y₂` and `j₁` is a monomorphism, then `(j₁, j₂)` is a
closed immersion. -/
theorem isClosedImmersion_lift_of_isProper {S X₁ X₂ Y₁ Y₂ Z W : Scheme.{u}}
    (f₁ : X₁ ⟶ S) (f₂ : X₂ ⟶ S) [IsSeparated f₁] [IsSeparated f₂]
    (p₁ : Z ⟶ X₁) (p₂ : Z ⟶ X₂) (hp : p₁ ≫ f₁ = p₂ ≫ f₂)
    [IsClosedImmersion (pullback.lift p₁ p₂ hp)]
    (b₁ : Y₁ ⟶ X₁) (b₂ : Y₂ ⟶ X₂) [IsSeparated b₁] [IsSeparated b₂]
    (c : W ⟶ Z) [IsProper c]
    (j₁ : W ⟶ Y₁) (j₂ : W ⟶ Y₂) [Mono j₁]
    (h₁ : j₁ ≫ b₁ = c ≫ p₁) (h₂ : j₂ ≫ b₂ = c ≫ p₂) :
    ∃ h : j₁ ≫ (b₁ ≫ f₁) = j₂ ≫ (b₂ ≫ f₂),
      IsClosedImmersion (pullback.lift j₁ j₂ h) := by
  have h : j₁ ≫ (b₁ ≫ f₁) = j₂ ≫ (b₂ ≫ f₂) := by
    rw [← Category.assoc, h₁, Category.assoc, hp, ← Category.assoc, ← h₂, Category.assoc]
  set k := pullback.lift j₁ j₂ h with hk
  set m := pullback.map (b₁ ≫ f₁) (b₂ ≫ f₂) f₁ f₂ b₁ b₂ (𝟙 S) (by simp) (by simp) with hm
  have hmsep : IsSeparated m := by
    have he : m ≫ (pullback.fst f₁ f₂ ≫ f₁) =
        pullback.fst (b₁ ≫ f₁) (b₂ ≫ f₂) ≫ (b₁ ≫ f₁) := by
      rw [hm]
      simp [pullback.map]
    have h' : IsSeparated (m ≫ (pullback.fst f₁ f₂ ≫ f₁)) := by
      rw [he]; infer_instance
    exact IsSeparated.of_comp m (pullback.fst f₁ f₂ ≫ f₁)
  have he : k ≫ m = c ≫ pullback.lift p₁ p₂ hp := by
    apply pullback.hom_ext <;>
      simp [hk, hm, pullback.map,
        h₁, h₂]
  have _ : IsProper (k ≫ m) := by rw [he]; infer_instance
  have _ : IsProper k := IsProper.of_comp k m
  have hmono : Mono (k ≫ pullback.fst (b₁ ≫ f₁) (b₂ ≫ f₂)) := by
    rw [hk, pullback.lift_fst]
    infer_instance
  have _ : Mono k := mono_of_mono k (pullback.fst (b₁ ≫ f₁) (b₂ ≫ f₂))
  exact ⟨h, (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨inferInstance, inferInstance⟩⟩

end AlgebraicGeometry

end
