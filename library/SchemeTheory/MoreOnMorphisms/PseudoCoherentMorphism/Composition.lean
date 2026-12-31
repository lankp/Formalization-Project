/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PseudoCoherentMorphism/Composition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.Morphisms.PseudoCoherent

/-!
# Composition and cancellation of pseudo-coherent morphisms

## Main results

* `AlgebraicGeometry.pseudoCoherent_comp`: a composite of pseudo-coherent morphisms is
  pseudo-coherent.
* `AlgebraicGeometry.pseudoCoherent_of_comp`: if `f ≫ g` and `g` are pseudo-coherent, so is `f`.

## References

* [Stacks Project, Tag 0681](https://stacks.math.columbia.edu/tag/0681)
* [Stacks Project, Tag 0683](https://stacks.math.columbia.edu/tag/0683)
* [Stacks Project, Tag 067D](https://stacks.math.columbia.edu/tag/067D)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace RingHom

/-- If the ring maps `f` and `g ∘ f` are pseudo-coherent, so is `g`. -/
theorem PseudoCoherent.of_comp {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    (f : R →+* A) (g : A →+* B) (hf : PseudoCoherent f) (hfg : PseudoCoherent (g.comp f)) :
    PseudoCoherent g := by
  algebraize_only [f, g, g.comp f]
  exact hf.of_restrictScalars hfg

end RingHom

namespace AlgebraicGeometry

/-- Pseudo-coherent morphisms of schemes are stable under composition.  See also [SGA 6, III 1.14].
-/
instance pseudoCoherent_isStableUnderComposition :
    MorphismProperty.IsStableUnderComposition @PseudoCoherent :=
  HasRingHomProperty.stableUnderComposition RingHom.pseudoCoherent_stableUnderComposition

/-- A composite of pseudo-coherent morphisms of schemes is pseudo-coherent. -/
@[stacks 0681]
instance pseudoCoherent_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [hf : PseudoCoherent f] [hg : PseudoCoherent g] : PseudoCoherent (f ≫ g) :=
  MorphismProperty.comp_mem _ f g hf hg

/-- If `f ≫ g` and `g` are pseudo-coherent, so is `f`.  See also [SGA 6, III 1.14]. -/
@[stacks 0683]
theorem pseudoCoherent_of_comp {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    [PseudoCoherent (f ≫ g)] [PseudoCoherent g] : PseudoCoherent f := by
  rw [HasRingHomProperty.iff_exists_appLE (P := @PseudoCoherent)
    RingHom.pseudoCoherent_stableUnderCompositionWithLocalizationAway.left]
  intro x
  have hmem : g.base (f.base x) ∈ (⨆ W : S.affineOpens, (W : S.Opens)) := by
    rw [iSup_affineOpens_eq_top]; trivial
  obtain ⟨W, hxW⟩ := Opens.mem_iSup.mp hmem
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open
      (show f.base x ∈ g ⁻¹ᵁ (W : S.Opens) from hxW) (g ⁻¹ᵁ (W : S.Opens)).2
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ f ⁻¹ᵁ V from hxV) (f ⁻¹ᵁ V).2
  refine ⟨⟨V, hV⟩, ⟨U, hU⟩, hxU, hUV, RingHom.PseudoCoherent.of_comp
    (g.appLE (W : S.Opens) V hVW).hom (f.appLE V U hUV).hom
    (HasRingHomProperty.appLE @PseudoCoherent g ‹_› W ⟨V, hV⟩ hVW) ?_⟩
  have h := HasRingHomProperty.appLE @PseudoCoherent (f ≫ g) ‹_› W ⟨U, hU⟩
    (hUV.trans ((Opens.map f.base).map (homOfLE hVW)).le)
  rwa [← Scheme.Hom.appLE_comp_appLE f g (W : S.Opens) V U hVW hUV, CommRingCat.hom_comp] at h

end AlgebraicGeometry
