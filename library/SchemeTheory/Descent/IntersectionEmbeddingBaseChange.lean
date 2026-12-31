/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/IntersectionEmbeddingBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.IntersectionOpenImage
public import SchemeTheory.Descent.StageEmbeddingBaseChange
public import SchemeTheory.MoreOnGroupoidSchemes.SectionsRingOnSubsetFunctorial

/-!
# Images of opens in the spectrum of an intersection, under flat base change

Consider a Cartesian square of schemes
``` Z ---k---→ T |          | p          g ↓          ↓ Y ---πY--→ S ``` with `S` and `T` affine,
`g` flat and `Y` ind-quasi-affine. Let `E ⊆ Y` be an intersection of quasi-compact opens and `W ⊆ E`
an open of `Y`. The preimage of the image of `W` in the spectrum of the functions on `E` is the
image of `p⁻¹(W)` in the spectrum of the functions on `p⁻¹(E)`.

## Main results

* `AlgebraicGeometry.preimage_specMap_sectionsRingOnSubsetMap_subsetΓSpecImage`: the statement
  above.

## References

* [Stacks Project, Tag 0API](https://stacks.math.columbia.edu/tag/0API)
* [Stacks Project, Tag 0APJ](https://stacks.math.columbia.edu/tag/0APJ)
* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u v

namespace AlgebraicGeometry

/-- Let `f : X ⟶ Y` be a morphism, `V` an open of `Y`, `E ⊆ V` and `E' ⊆ f⁻¹(E)`. The restriction
of functions from `V` to `E` followed by the pullback to `E'` is the pullback to `f⁻¹(V)`
followed by the restriction to `E'`. -/
lemma Scheme.openToSubset_comp_sectionsRingOnSubsetMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) (E : Set Y) (hE : E ⊆ (V : Set Y)) (E' : Set X) (h : E' ⊆ f.base ⁻¹' E) :
    Y.openToSubset V E hE ≫ Scheme.sectionsRingOnSubsetMap f E E' h =
      f.appLE V (f ⁻¹ᵁ V) le_rfl ≫ X.openToSubset (f ⁻¹ᵁ V) E' (fun _ hx ↦ hE (h hx)) :=
  Scheme.stageToSubset_comp_sectionsRingOnSubsetMap f (fun _ : PUnit.{u + 1} ↦ V) E
    (fun _ ↦ hE) E' h ⟨PUnit.unit⟩

/-- The preimage under the spectrum of a composite is the iterated preimage. -/
private lemma preimage_specMap_comp {A B C : CommRingCat.{u}} (a : A ⟶ B) (b : B ⟶ C)
    (O : Set (Spec A)) :
    (Spec.map (a ≫ b)).base ⁻¹' O = (Spec.map b).base ⁻¹' ((Spec.map a).base ⁻¹' O) := by
  rw [Spec.map_comp]
  exact Set.preimage_comp

/-- Let `E` be the intersection of quasi-compact opens `U i` of an ind-quasi-affine scheme and
`W ⊆ E` open. The preimage in the spectrum of the functions on `E` of the image of `W` in
`Spec Γ(U i)` is the image of `W`. -/
private lemma preimage_specMap_openToSubset_image_toSpecΓ {X : Scheme.{u}} [IsIndQuasiAffine X]
    {I : Type v} [Nonempty I] (U : I → X.Opens) (hU : ∀ i, IsCompact (U i : Set X)) (i : I)
    (W : Set X) (hW : IsOpen W) (hWE : W ⊆ ⋂ j, (U j : Set X)) :
    (Spec.map (X.openToSubset (U i) (⋂ j, (U j : Set X))
        (Set.iInter_subset (fun j ↦ (U j : Set X)) i))).base ⁻¹'
          ((U i).toSpecΓ.base '' {x : U i | (x : X) ∈ W}) =
      subsetΓSpecImage X (⋂ j, (U j : Set X)) W := by
  classical
  obtain ⟨pX, -, -, -, -, hpre, hstage, -⟩ := exists_iInter_iso_iInter_in_specΓ U hU
  have h := hpre i W hW hWE
  rw [hstage i] at h
  exact h

variable {S T Y Z : Scheme.{u}} [IsAffine S] [IsAffine T]
    {πY : Y ⟶ S} {g : T ⟶ S} {p : Z ⟶ Y} {k : Z ⟶ T}

/-- Let `Z = Y ×[S] T` with `S` and `T` affine, `T` flat over `S` and `Y` ind-quasi-affine, and
let `p : Z ⟶ Y` be the projection. Let `E` be the intersection of a nonempty family of
quasi-compact opens of `Y`, `E'` that of their preimages and `W ⊆ E` an open of `Y`. The preimage
of the image of `W` in the spectrum of the functions on `E` is the image of `p⁻¹(W)` in the
spectrum of the functions on `E'`. -/
theorem preimage_specMap_sectionsRingOnSubsetMap_subsetΓSpecImage
    (H : IsPullback p k πY g) [Flat g] [IsIndQuasiAffine Y]
    {I : Type v} [Nonempty I] (U : I → Y.Opens) (hU : ∀ i, IsCompact (U i : Set Y))
    (E : Set Y) (E' : Set Z) (W : Set Y) (hE : E = ⋂ i, (U i : Set Y))
    (hE' : E' = ⋂ i, ((p ⁻¹ᵁ U i : Z.Opens) : Set Z)) (h : E' ⊆ p.base ⁻¹' E)
    (hWE : W ⊆ E) (hW : IsOpen W) :
    (Spec.map (Scheme.sectionsRingOnSubsetMap p E E' h)).base ⁻¹' subsetΓSpecImage Y E W =
      subsetΓSpecImage Z E' (p.base ⁻¹' W) := by
  classical
  subst hE'
  subst hE
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_isIndQuasiAffine Y
  have hpaff : IsAffineHom p := MorphismProperty.IsStableUnderBaseChange.of_isPullback H.flip
    inferInstance
  have : IsIndQuasiAffine Z := IsIndQuasiAffine.of_isAffineHom p
  have hUZ : ∀ i, IsCompact ((p ⁻¹ᵁ U i : Z.Opens) : Set Z) := fun i ↦
    (inferInstance : QuasiCompact p).isCompact_preimage _ (U i).2 (hU i)
  let i : I := Classical.arbitrary I
  have hWZ : p.base ⁻¹' W ⊆ ⋂ j, ((p ⁻¹ᵁ U j : Z.Opens) : Set Z) := fun z hz ↦
    Set.mem_iInter.mpr fun j ↦ Set.mem_iInter.mp (hWE hz) j
  have hcomp : Y.openToSubset (U i) (⋂ j, (U j : Set Y))
        (Set.iInter_subset (fun j ↦ (U j : Set Y)) i) ≫
      Scheme.sectionsRingOnSubsetMap p (⋂ j, (U j : Set Y))
        (⋂ j, ((p ⁻¹ᵁ U j : Z.Opens) : Set Z)) h =
      p.appLE (U i) (p ⁻¹ᵁ U i) le_rfl ≫
        Z.openToSubset (p ⁻¹ᵁ U i) (⋂ j, ((p ⁻¹ᵁ U j : Z.Opens) : Set Z))
          (Set.iInter_subset (fun j ↦ ((p ⁻¹ᵁ U j : Z.Opens) : Set Z)) i) :=
    Scheme.openToSubset_comp_sectionsRingOnSubsetMap p (U i) _ _ _ h
  rw [← preimage_specMap_openToSubset_image_toSpecΓ U hU i W hW hWE,
    ← preimage_specMap_openToSubset_image_toSpecΓ (fun j ↦ p ⁻¹ᵁ U j) hUZ i _
      (hW.preimage p.base.hom.continuous) hWZ,
    ← preimage_specMap_comp, hcomp, preimage_specMap_comp,
    preimage_specMap_appLE_image_toSpecΓ H (U i) (hU i) W hW]

end AlgebraicGeometry

end

end
