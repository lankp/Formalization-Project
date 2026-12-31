/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/DescentDatumLegsPreimage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineSourceEtaleDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.Descent.AffineHomEtaleDatum
public import SchemeTheory.Descent.DescentDatumStepThreeToFive
public import SchemeTheory.Descent.IntersectionEmbeddingBaseChange

/-!
# The image of an invariant open is an invariant open

Let `f : X ⟶ S` be a flat morphism of affine schemes, `D` a descent datum relative to `f` whose
scheme `V` over `X` is ind-quasi-affine, `E ⊆ V` an invariant intersection of quasi-compact opens
and `W ⊆ E` an invariant open. The image of `W` in the spectrum of the functions on `E` has the same
preimage under the spectra of the two ring homomorphisms `Γ(E) ⟶ Γ(X ×[S] E)`.

## Main results

* `AlgebraicGeometry.DescentDatum.preimage_specMap_legs_subsetΓSpecImage`: the two preimages agree.

## References

* [Stacks Project, Tag 0API](https://stacks.math.columbia.edu/tag/0API)
* [Stacks Project, Tag 0APJ](https://stacks.math.columbia.edu/tag/0APJ)
* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

namespace DescentDatum

variable {S X : Scheme.{u}} {f : X ⟶ S} (D : DescentDatum f)

/-- If the gluing isomorphism and its inverse preserve the preimages of `A ⊆ V` in `V ×[S] X` and
`X ×[S] V`, then the preimages of `A` under the two morphisms `X ×[S] V ⟶ V` agree. -/
private lemma preimage_inv_comp_fst (A : Set D.over.left)
    (h₁ : (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' A) ⊆
      ⇑D.transitionPullbackIso.hom ⁻¹' (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' A))
    (h₂ : (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' A) ⊆
      ⇑D.transitionPullbackIso.inv ⁻¹' (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' A)) :
    ⇑(D.transitionPullbackIso.inv ≫ pullback.fst (D.over.hom ≫ f) f) ⁻¹' A =
      ⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' A := by
  refine Set.Subset.antisymm (fun z hz ↦ ?_) h₂
  have e : D.transitionPullbackIso.hom (D.transitionPullbackIso.inv z) = z :=
    (Scheme.homeoOfIso D.transitionPullbackIso).apply_symm_apply z
  have h : pullback.snd f (D.over.hom ≫ f)
      (D.transitionPullbackIso.hom (D.transitionPullbackIso.inv z)) ∈ A := h₁ hz
  rwa [e] at h

/-- Let `f` be a flat morphism of affine schemes, `D` a descent datum relative to `f` whose scheme
`V` is ind-quasi-affine over the source of `f`, `E ⊆ V` an invariant intersection of quasi-compact
opens and `W ⊆ E` an invariant open. Then the image of `W` in the spectrum of the functions on `E`
has the same preimage under the spectra of the two ring homomorphisms from the functions on `E`. -/
theorem preimage_specMap_legs_subsetΓSpecImage [IsAffine S] [IsAffine X] [Flat f]
    [IsIndQuasiAffineHom D.over.hom]
    (E : Set D.over.left) {I : Type u} [Nonempty I] (U : I → D.over.left.Opens)
    (hU : ∀ i, IsCompact (U i : Set D.over.left))
    (hE : E = ⋂ i, (U i : Set D.over.left)) (hEinv : D.IsTransitionInvariantSet E)
    (W : D.over.left.Opens) (hWinv : D.IsTransitionInvariant W)
    (hWE : (W : Set D.over.left) ⊆ E) :
    (Spec.map (Scheme.sectionsRingOnSubsetMap (pullback.fst (D.over.hom ≫ f) f) E
          (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) (Set.Subset.refl _) ≫
        (D.transitionSectionsIso E
          (D.subset_preimage_transitionPullbackIso_hom E hEinv)
          (D.subset_preimage_transitionPullbackIso_inv E hEinv)).hom)).base ⁻¹'
        subsetΓSpecImage D.over.left E (W : Set D.over.left) =
      (Spec.map (Scheme.sectionsRingOnSubsetMap (pullback.snd f (D.over.hom ≫ f)) E
          (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) (Set.Subset.refl _))).base ⁻¹'
        subsetΓSpecImage D.over.left E (W : Set D.over.left) := by
  have hV : IsIndQuasiAffine D.over.left := isIndQuasiAffine_of_isIndQuasiAffineHom_hom D.over
  have h₁ := D.subset_preimage_transitionPullbackIso_hom E hEinv
  have h₂ := D.subset_preimage_transitionPullbackIso_inv E hEinv
  have hpre {P : Scheme.{u}} (q : P ⟶ D.over.left) :
      ⇑q ⁻¹' E = ⋂ i, ((q ⁻¹ᵁ U i : P.Opens) : Set P) :=
    (congrArg (⇑q ⁻¹' ·) hE).trans Set.preimage_iInter
  have hsq : IsPullback (D.transitionPullbackIso.inv ≫ pullback.fst (D.over.hom ≫ f) f)
      (D.transitionPullbackIso.inv ≫ pullback.snd (D.over.hom ≫ f) f) (D.over.hom ≫ f) f :=
    .of_iso_pullback ⟨by simp only [Category.assoc, pullback.condition]⟩
      D.transitionPullbackIso.symm rfl rfl
  rw [D.sectionsRingOnSubsetMap_comp_transitionSectionsIso_hom E h₁ h₂,
    preimage_specMap_sectionsRingOnSubsetMap_subsetΓSpecImage hsq U hU E _ (W : Set D.over.left) hE
      ((D.preimage_inv_comp_fst E h₁ h₂).symm.trans (hpre _)) h₂ hWE W.2,
    preimage_specMap_sectionsRingOnSubsetMap_subsetΓSpecImage
      (IsPullback.of_hasPullback f (D.over.hom ≫ f)).flip U hU E _ (W : Set D.over.left) hE (hpre _)
      (Set.Subset.refl _) hWE W.2]
  exact congrArg _ (D.preimage_inv_comp_fst W (D.mem_of_isTransitionInvariant W hWinv)
    (D.mem_of_isTransitionInvariant' W hWinv))

end DescentDatum

end AlgebraicGeometry

end

end
