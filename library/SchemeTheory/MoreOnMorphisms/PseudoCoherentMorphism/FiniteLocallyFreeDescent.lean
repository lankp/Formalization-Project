/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PseudoCoherentMorphism/FiniteLocallyFreeDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.FiniteFreeDescent
public import SchemeTheory.Descent.MorphismProperty.FaithfullyFlatRing
public import SchemeTheory.MoreOnMorphisms.Morphisms.PseudoCoherent
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen

/-!
# Descent of pseudo-coherence along a finite locally free morphism

## Main results

* `AlgebraicGeometry.pseudoCoherent_of_comp_surjective_finiteLocallyFree`: if `h` is surjective and
  finite locally free and `h ≫ f` is pseudo-coherent, then so is `f`.

## References

* [Stacks Project, Tag 0699](https://stacks.math.columbia.edu/tag/0699)
* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
* [Stacks Project, Tag 067H](https://stacks.math.columbia.edu/tag/067H)
-/

@[expose] public section

open CategoryTheory DCAG.Morphisms

universe u

namespace AlgebraicGeometry

/-- Let `h : T ⟶ W` be a surjective finite locally free morphism of affine schemes with `Γ(T, ⊤)`
free over `Γ(W, ⊤)`, and `Y` affine.  If `h ≫ f : T ⟶ Y` is pseudo-coherent, so is `f`. -/
theorem pseudoCoherent_of_comp_surjective_finiteLocallyFree_of_isAffine
    {T W Y : Scheme.{u}} [IsAffine T] [IsAffine W] [IsAffine Y]
    (h : T ⟶ W) (f : W ⟶ Y) (hsurj : Surjective h) (hh : IsFiniteLocallyFree h)
    (hfree : letI := h.appTop.hom.toAlgebra; Module.Free Γ(W, ⊤) Γ(T, ⊤))
    (hcomp : PseudoCoherent (h ≫ f)) : PseudoCoherent f := by
  have : IsFiniteLocallyFree h := hh
  rw [HasRingHomProperty.iff_of_isAffine (P := @PseudoCoherent)]
  algebraize [f.appTop.hom, h.appTop.hom, h.appTop.hom.comp f.appTop.hom]
  have : Module.Free Γ(W, ⊤) Γ(T, ⊤) := hfree
  have : Module.FaithfullyFlat Γ(W, ⊤) Γ(T, ⊤) :=
    RingHom.faithfullyFlat_algebraMap_iff.mp
      ((Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine h).mp
        ⟨IsFiniteLocallyFree.flat h, hsurj⟩)
  have : Module.Finite Γ(W, ⊤) Γ(T, ⊤) := by
    have := IsFiniteLocallyFree.isFinite h
    exact RingHom.finite_algebraMap.mp h.finite_appTop
  have hcomp' : RingHom.PseudoCoherent (h.appTop.hom.comp f.appTop.hom) := by
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
      HasRingHomProperty.appTop (P := @PseudoCoherent) (h ≫ f) hcomp
  exact hcomp'.of_finite_free_faithfullyFlat

/-- Let `h : T ⟶ W` be finite locally free.  Then a point of an open `O` of `W` has an affine open
neighbourhood `V` in `O` such that `Γ(h⁻¹ V, ⊤)` is free over `Γ(V, ⊤)`. -/
private theorem exists_isAffineOpen_free_appTop {T W : Scheme.{u}} (h : T ⟶ W)
    (hh : IsFiniteLocallyFree h) {O : W.Opens} {w : W} (hw : w ∈ O) :
    ∃ V : W.Opens, IsAffineOpen V ∧ w ∈ V ∧ V ≤ O ∧
      letI := (h ∣_ V).appTop.hom.toAlgebra
      Module.Free Γ(V.toScheme, ⊤) Γ((h ⁻¹ᵁ V).toScheme, ⊤) := by
  obtain ⟨O', hwO', I, -, ⟨e⟩⟩ := ((isFiniteLocallyFree_iff_pointwise h).mp hh).2 w
  obtain ⟨V, hV, hwV, hVle⟩ := exists_isAffineOpen_mem_and_subset
    (show w ∈ O' ⊓ O from ⟨hwO', hw⟩)
  have hr : Set.range V.ι.base ⊆ Set.range O'.ι.base := by
    simpa [Scheme.Opens.range_ι] using hVle.trans inf_le_left
  obtain ⟨e₁⟩ := DCAG.Modules.nonempty_restrictIsoFree_of_range_subset O'.ι V.ι
    (pushforwardStructureSheaf h) I hr e
  have : IsAffine V.toScheme := hV
  have : IsFinite h := IsFiniteLocallyFree.isFinite h
  have : IsAffine (h ⁻¹ᵁ V).toScheme := hV.preimage h
  exact ⟨V, hV, hwV, hVle.trans inf_le_right,
    (module_finite_and_free_of_pushforwardStructureSheaf_iso_free (h ∣_ V) I
      ((pushforwardStructureSheafRestrictIso h V).symm ≪≫ e₁)).2⟩

/-- Let `h` be surjective and finite locally free.  If `h ≫ f` is pseudo-coherent, so is `f`. -/
theorem pseudoCoherent_of_comp_surjective_finiteLocallyFree
    {T W Y : Scheme.{u}} (h : T ⟶ W) (f : W ⟶ Y) (hsurj : Surjective h)
    (hh : IsFiniteLocallyFree h) (hcomp : PseudoCoherent (h ≫ f)) : PseudoCoherent f := by
  have : IsZariskiLocalAtSource (@PseudoCoherent.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.PseudoCoherent)
  have hroi : MorphismProperty.Respects
      (@PseudoCoherent.{u} : MorphismProperty Scheme.{u}) @IsOpenImmersion :=
    HasRingHomProperty.respects_isOpenImmersion (P := @PseudoCoherent.{u})
      (Q := @RingHom.PseudoCoherent)
      RingHom.pseudoCoherent_stableUnderCompositionWithLocalizationAway.1
  have : MorphismProperty.RespectsRight
      (@PseudoCoherent.{u} : MorphismProperty Scheme.{u}) @IsOpenImmersion :=
    hroi.toRespectsRight
  have : IsZariskiLocalAtTarget (@IsFiniteLocallyFree : MorphismProperty Scheme.{u}) :=
    isFiniteLocallyFree_isZariskiLocalAtTarget
  rw [IsZariskiLocalAtSource.iff_exists_resLE (P := @PseudoCoherent.{u})]
  intro w
  obtain ⟨U, hU, hfw, -⟩ := exists_isAffineOpen_mem_and_subset
    (show f.base w ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨V, hV, hwV, hle, hfree⟩ :=
    exists_isAffineOpen_free_appTop h hh (show w ∈ f ⁻¹ᵁ U from hfw)
  have : IsAffine V.toScheme := hV
  have : IsAffine U.toScheme := hU
  have : IsFinite h := IsFiniteLocallyFree.isFinite h
  have : IsAffine (h ⁻¹ᵁ V).toScheme := hV.preimage h
  have hcompV : PseudoCoherent ((h ∣_ V) ≫ f.resLE U V hle) := by
    rw [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.resLE_comp_resLE]
    exact IsZariskiLocalAtSource.resLE _ hcomp
  exact ⟨U, V, hwV, hle, pseudoCoherent_of_comp_surjective_finiteLocallyFree_of_isAffine (h ∣_ V)
    (f.resLE U V hle) (IsZariskiLocalAtTarget.restrict hsurj V)
    (IsZariskiLocalAtTarget.restrict hh V) hfree hcompV⟩

end AlgebraicGeometry
