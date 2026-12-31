/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/LocalCompleteIntersection/Composition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.ImmersionIntoSmooth
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.RegularImmersion
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.SmoothTarget
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
import SchemeTheory.MorphismsOfSchemes.FiniteTypeAtLocally

/-!
# Composition of local complete intersection morphisms

## Main results

* `AlgebraicGeometry.isLocalCompleteIntersectionMorphism_comp`: a composition of local complete
  intersection morphisms is one (Tag 069J).
* `AlgebraicGeometry.isLocalCompleteIntersectionMorphism_of_isOpenImmersion`: an open immersion is a
  local complete intersection morphism.
* `AlgebraicGeometry.isLocalCompleteIntersectionMorphism_resLE`: restriction to opens of the source
  and the target.

## References

* [Stacks Project, Lemma 37.62.7 (Tag 069J)](https://stacks.math.columbia.edu/tag/069J)
* [Stacks Project, Definition 37.62.2 (Tag 069F)](https://stacks.math.columbia.edu/tag/069F)
* [Stacks Project, Lemma 29.40.2 (Tag 04II)](https://stacks.math.columbia.edu/tag/04II)
* [Stacks Project, Lemma 31.23.11 (Tag 067U)](https://stacks.math.columbia.edu/tag/067U)
* [Stacks Project, Lemma 31.22.7 (Tag 067Q)](https://stacks.math.columbia.edu/tag/067Q)
* [Stacks Project, Lemma 31.22.4 (Tag 067P)](https://stacks.math.columbia.edu/tag/067P)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

universe u

open DCAG.AlgebraicGeometry.RegularIdealSheaf

namespace AlgebraicGeometry

/-- A smooth morphism from an affine scheme followed by a Koszul-regular immersion factors as a
Koszul-regular immersion followed by a smooth morphism. -/
private theorem exists_isKoszulRegularImmersion_comp_smooth {A V P : Scheme.{u}} [IsAffine A]
    (ρ : A ⟶ V) [Smooth ρ] (i : V ⟶ P) [hi : IsImmersion i] (hreg : IsKoszulRegularImmersion i) :
    ∃ (Q : Scheme.{u}) (j : A ⟶ Q) (τ : Q ⟶ P) (_ : IsImmersion j),
      IsKoszulRegularImmersion j ∧ Smooth τ ∧ j ≫ τ = ρ ≫ i := by
  obtain ⟨n, h, _, hhρ⟩ := exists_immersion_affineSpace ρ
  let N := ULift.{u} (Fin n)
  have : Smooth (h ≫ (AffineSpace N V ↘ V)) := by
    rw [hhρ]
    infer_instance
  have hregh : IsKoszulRegularImmersion h := isKoszulRegularImmersion_of_isRegularImmersion h
    (DCAG.AlgebraicGeometry.isRegularImmersion_of_smooth_of_smooth h (AffineSpace N V ↘ V))
  -- The base change of `i` to affine space is Koszul-regular by flatness.
  let m : AffineSpace N V ⟶ AffineSpace N P := AffineSpace.map N i
  have hsq := AffineSpace.isPullback_map (n := N) i
  have : IsImmersion m := MorphismProperty.of_isPullback hsq.flip hi
  have hregm : IsKoszulRegularImmersion m :=
    DCAG.AlgebraicGeometry.isKoszulRegularImmersion_of_isPullback_of_flat hsq hreg
  refine ⟨AffineSpace N P, h ≫ m, AffineSpace N P ↘ P, inferInstance,
    DCAG.AlgebraicGeometry.isKoszulRegularImmersion_comp h m hregh hregm, inferInstance, ?_⟩
  rw [Category.assoc, AffineSpace.map_over, ← Category.assoc, hhρ]

/-- A composition of local complete intersection morphisms is a local complete intersection
morphism. -/
@[stacks 069J]
theorem isLocalCompleteIntersectionMorphism_comp {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    (hf : IsLocalCompleteIntersectionMorphism f)
    (hg : IsLocalCompleteIntersectionMorphism g) :
    IsLocalCompleteIntersectionMorphism (f ≫ g) := by
  have : LocallyOfFiniteType f :=
    LocallyOfFiniteType.of_forall_finiteTypeAt f fun x ↦ (hf x).1
  have : LocallyOfFiniteType g :=
    LocallyOfFiniteType.of_forall_finiteTypeAt g fun y ↦ (hg y).1
  refine fun x ↦ ⟨finiteTypeAt_of_locallyOfFiniteType (f ≫ g) x, ?_⟩
  obtain ⟨-, (U : X.Opens), hxU, A, i, ρ, _, hi, _, hf'⟩ := hf x
  obtain ⟨-, (V : Y.Opens), hyV, P, k, π, _, hk, _, hg'⟩ := hg (f x)
  have hmem : i ⟨x, hxU⟩ ∈ ρ ⁻¹ᵁ V := by
    change (i ≫ ρ) ⟨x, hxU⟩ ∈ V
    rw [← hf']
    exact hyV
  obtain ⟨B, hB, hxB, (hBV : B ≤ ρ ⁻¹ᵁ V)⟩ := exists_isAffineOpen_mem_and_subset hmem
  have : IsAffine B.toScheme := hB
  obtain ⟨Q, j, τ, _, hj, _, hjτ⟩ :=
    exists_isKoszulRegularImmersion_comp_smooth (ρ.resLE V B hBV) k hk
  let q : (i ⁻¹ᵁ B).toScheme ⟶ X := (i ⁻¹ᵁ B).ι ≫ U.ι
  refine ⟨q.opensRange, ⟨⟨_, hxB⟩, rfl⟩, Q,
    q.isoOpensRange.symm.hom ≫ i.resLE B (i ⁻¹ᵁ B) le_rfl ≫ j, τ ≫ π, inferInstance,
    DCAG.AlgebraicGeometry.isKoszulRegularImmersion_iso_hom_comp q.isoOpensRange.symm _
      (DCAG.AlgebraicGeometry.isKoszulRegularImmersion_comp _ j
        (isKoszulRegularImmersion_resLE i hi B) hj), inferInstance, ?_⟩
  rw [← cancel_epi q.isoOpensRange.hom, Scheme.Hom.isoOpensRange_hom_ι_assoc]
  simp only [q, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hjτ, ← hg', Scheme.Hom.resLE_comp_ι_assoc, Scheme.Hom.resLE_comp_ι_assoc,
    reassoc_of% hf']

/-- An open immersion of schemes is a local complete intersection morphism. -/
theorem isLocalCompleteIntersectionMorphism_of_isOpenImmersion {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] : IsLocalCompleteIntersectionMorphism j :=
  isLocalCompleteIntersectionMorphism_of_isKoszulRegularImmersion j
    (isKoszulRegularImmersion_of_isOpenImmersion j)

/-- The restriction of a local complete intersection morphism to an open of its source lying over an
open of its target is a local complete intersection morphism. -/
theorem isLocalCompleteIntersectionMorphism_resLE {X S : Scheme.{u}} (f : X ⟶ S)
    (hf : IsLocalCompleteIntersectionMorphism f) (V : S.Opens) (U : X.Opens)
    (hUV : U ≤ f ⁻¹ᵁ V) : IsLocalCompleteIntersectionMorphism (f.resLE V U hUV) :=
  isLocalCompleteIntersectionMorphism_of_comp_of_smooth (f.resLE V U hUV) V.ι
    (by
      rw [Scheme.Hom.resLE_comp_ι f hUV]
      exact isLocalCompleteIntersectionMorphism_comp U.ι f
        (isLocalCompleteIntersectionMorphism_of_isOpenImmersion U.ι) hf)

end AlgebraicGeometry
