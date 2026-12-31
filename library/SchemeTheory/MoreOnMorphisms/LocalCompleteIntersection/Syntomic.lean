/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/LocalCompleteIntersection/Syntomic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Affine
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Composition

/-!
# Syntomic morphisms are the flat local complete intersection morphisms

## Main results

* `AlgebraicGeometry.isLocalCompleteIntersectionMorphism_of_syntomic`
* `AlgebraicGeometry.syntomic_of_flat_of_isLocalCompleteIntersectionMorphism`
* `AlgebraicGeometry.syntomic_iff_flat_and_isLocalCompleteIntersectionMorphism`: a morphism is
  syntomic if and only if it is flat and a local complete intersection morphism.

## References

* [Stacks Project, Lemma 37.62.8 (Tag 069K)](https://stacks.math.columbia.edu/tag/069K)
* [Stacks Project, Lemma 15.34.5 (Tag 07D3)](https://stacks.math.columbia.edu/tag/07D3)
* [Stacks Project, Lemma 37.62.5 (Tag 07DB)](https://stacks.math.columbia.edu/tag/07DB)
* [Stacks Project, Lemma 37.62.7 (Tag 069J)](https://stacks.math.columbia.edu/tag/069J)
* [Stacks Project, Lemma 37.62.10 (Tag 069M)](https://stacks.math.columbia.edu/tag/069M)
* [Stacks Project, Lemma 37.62.9 (Tag 069L)](https://stacks.math.columbia.edu/tag/069L)
* [Stacks Project, Lemma 31.23.10 (Tag 067T)](https://stacks.math.columbia.edu/tag/067T)
* [Stacks Project, Lemma 31.22.2 (Tag 063K)](https://stacks.math.columbia.edu/tag/063K)
* [Stacks Project, Lemma 29.40.2 (Tag 04II)](https://stacks.math.columbia.edu/tag/04II)
-/

@[expose] public section

open CategoryTheory
open DCAG.AlgebraicGeometry.RegularIdealSheaf

universe u

namespace AlgebraicGeometry

/-- A syntomic morphism of schemes is a local complete intersection morphism. -/
theorem isLocalCompleteIntersectionMorphism_of_syntomic {X S : Scheme.{u}} {f : X ⟶ S}
    (hf : Syntomic f) : IsLocalCompleteIntersectionMorphism f := by
  have : LocallyOfFinitePresentation f := locallyOfFinitePresentation hf
  intro x
  obtain ⟨V, hV, hfxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := f.base x) (U := ⊤) trivial
  obtain ⟨U, hU, hxU, hUV : _ ≤ f ⁻¹ᵁ V⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (f ⁻¹ᵁ V : X.Opens) from hfxV)
  lift V to S.affineOpens using hV
  lift U to X.affineOpens using hU
  have : IsAffine U.1.toScheme := U.2
  have : IsAffine V.1.toScheme := V.2
  obtain ⟨n, j, _, hjfac⟩ := exists_immersion_affineSpace (f.resLE V.1 U.1 hUV)
  have hfac : U.1.ι ≫ f =
      j ≫ (AffineSpace (ULift.{u} (Fin n)) V.1.toScheme ↘ V.1.toScheme) ≫ V.1.ι := by
    rw [← Category.assoc, hjfac, Scheme.Hom.resLE_comp_ι]
  have hsyn : Syntomic
      (j ≫ (AffineSpace (ULift.{u} (Fin n)) V.1.toScheme ↘ V.1.toScheme) ≫ V.1.ι) := by
    rw [← hfac]
    exact MorphismProperty.comp_mem _ _ _ (syntomic_of_isOpenImmersion U.1.ι) hf
  have hjreg : IsKoszulRegularImmersion j :=
    isKoszulRegularImmersion_of_isRegularImmersion j
      (DCAG.AlgebraicGeometry.isRegularImmersion_of_syntomic_of_smooth j
        ((AffineSpace (ULift.{u} (Fin n)) V.1.toScheme ↘ V.1.toScheme) ≫ V.1.ι) hsyn)
  exact ⟨finiteTypeAt_of_locallyOfFiniteType f x, U.1, hxU,
    AffineSpace (ULift.{u} (Fin n)) V.1.toScheme, j,
    (AffineSpace (ULift.{u} (Fin n)) V.1.toScheme ↘ V.1.toScheme) ≫ V.1.ι, inferInstance, hjreg,
    inferInstance, hfac⟩

/-- A syntomic morphism of schemes is flat and a local complete intersection morphism. -/
@[stacks 069K]
theorem flat_and_isLocalCompleteIntersectionMorphism_of_syntomic {X S : Scheme.{u}} {f : X ⟶ S}
    (hf : Syntomic f) : Flat f ∧ IsLocalCompleteIntersectionMorphism f :=
  ⟨flat hf, isLocalCompleteIntersectionMorphism_of_syntomic hf⟩

/-- A flat local complete intersection morphism of schemes is syntomic. -/
theorem syntomic_of_flat_of_isLocalCompleteIntersectionMorphism {X S : Scheme.{u}} {f : X ⟶ S}
    (hflat : Flat f) (hlci : IsLocalCompleteIntersectionMorphism f) : Syntomic f := by
  intro x
  obtain ⟨V, U, hxU, hUV, -⟩ := (hlci x).1
  have : IsAffine U.1.toScheme := U.2
  have : IsAffine V.1.toScheme := V.2
  have hflatTop : (f.resLE V.1 U.1 hUV).appTop.hom.Flat := by
    rw [← HasRingHomProperty.iff_of_isAffine (P := @Flat)]
    infer_instance
  have hlciTop : (f.resLE V.1 U.1 hUV).appTop.hom.IsLocalCompleteIntersection :=
    (isLocalCompleteIntersectionMorphism_iff_appTop _).mp
      (isLocalCompleteIntersectionMorphism_resLE f hlci V.1 U.1 hUV)
  exact ⟨U, hxU, V, hUV, (RingHom.syntomic_respectsIso.arrow_mk_iso_iff
      (arrowResLEAppIso f V.1 U.1 hUV)).mp
    ((RingHom.syntomic_iff _).mpr
      ((RingHom.syntomic_iff_flat_and_isLocalCompleteIntersection _).mpr ⟨hflatTop, hlciTop⟩))⟩

/-- A morphism of schemes is syntomic if and only if it is flat and a local complete intersection
morphism. -/
@[stacks 069K]
theorem syntomic_iff_flat_and_isLocalCompleteIntersectionMorphism {X S : Scheme.{u}} (f : X ⟶ S) :
    Syntomic f ↔ Flat f ∧ IsLocalCompleteIntersectionMorphism f :=
  ⟨flat_and_isLocalCompleteIntersectionMorphism_of_syntomic,
    fun ⟨h1, h2⟩ ↦ syntomic_of_flat_of_isLocalCompleteIntersectionMorphism h1 h2⟩

end AlgebraicGeometry
