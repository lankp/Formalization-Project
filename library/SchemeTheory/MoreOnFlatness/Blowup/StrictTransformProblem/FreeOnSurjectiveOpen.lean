/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformProblem/FreeOnSurjectiveOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.CompositionModule
public import SchemeTheory.Divisors.OpenSourceFlat
public import SchemeTheory.Divisors.StrictTransformComparison

/-!
# Modules that are locally free on an open surjecting onto the base

## Main definitions

* `AlgebraicGeometry.FreeOnSurjectiveOpen`: the morphism `g : Y ⟶ T` is flat and the module `G` on
  `Y` is finite locally free near every point of an open of `Y` that surjects onto `T`.

## Main results

* `AlgebraicGeometry.freeOnSurjectiveOpen_iff_of_iso`,
  `AlgebraicGeometry.freeOnSurjectiveOpen_of_cover`,
  `AlgebraicGeometry.freeOnSurjectiveOpen_strictTransform`: the condition is invariant under
  isomorphism, local on the base and stable under strict transforms.

## References

* [Stacks Project, Tag 080F](https://stacks.math.columbia.edu/tag/080F)
* [Stacks Project, Tag 0811](https://stacks.math.columbia.edu/tag/0811)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The morphism `g : Y ⟶ T` is flat, and `G` is finite locally free near every point of an open of
`Y` that surjects onto `T`. -/
def FreeOnSurjectiveOpen {Y T : Scheme.{u}} (g : Y ⟶ T) (G : Y.Modules) : Prop :=
  Flat g ∧ ∃ V : Y.Opens,
    (∀ y : Y, y ∈ V → ∃ r : ℕ, FreeAtPointOfRank G y r) ∧
      Function.Surjective (V.ι ≫ g).base

/-- The condition says that `g` is flat and that over every point of `T` there is a point near which
`G` is finite locally free. -/
theorem freeOnSurjectiveOpen_iff {Y T : Scheme.{u}} (g : Y ⟶ T) (G : Y.Modules) :
    FreeOnSurjectiveOpen g G ↔
      Flat g ∧ ∀ t : T, ∃ (y : Y) (r : ℕ), FreeAtPointOfRank G y r ∧ g y = t := by
  refine and_congr_right fun _ ↦ ⟨fun ⟨V, hV, h⟩ t ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨v, hv⟩ := h t
    obtain ⟨r, hr⟩ := hV (V.ι v) v.2
    exact ⟨V.ι v, r, hr, hv⟩
  · refine ⟨⟨⋃ r, {y | FreeAtPointOfRank G y r},
      isOpen_iUnion fun r ↦ isOpen_setOf_freeAtPointOfRank G r⟩, fun y hy ↦ ?_, fun t ↦ ?_⟩
    · exact Set.mem_iUnion.mp hy
    · obtain ⟨y, r, hy, rfl⟩ := h t
      exact ⟨⟨y, Set.mem_iUnion.mpr ⟨r, hy⟩⟩, rfl⟩

/-! ### Invariance under isomorphism -/

/-- The condition is transported along isomorphisms. -/
theorem FreeOnSurjectiveOpen.map {Y T Y₂ T₂ : Scheme.{u}} {g : Y ⟶ T} {g₂ : Y₂ ⟶ T₂}
    {G : Y.Modules} {G₂ : Y₂.Modules} (eY : Y ≅ Y₂) (eT : T ≅ T₂)
    (hw : g ≫ eT.hom = eY.hom ≫ g₂) (e : G ≅ (Scheme.Modules.pullback eY.hom).obj G₂)
    (h : FreeOnSurjectiveOpen g G) : FreeOnSurjectiveOpen g₂ G₂ := by
  have : MorphismProperty.RespectsIso @Flat :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [freeOnSurjectiveOpen_iff] at h ⊢
  refine ⟨(MorphismProperty.arrow_mk_iso_iff (P := @Flat) (Arrow.isoMk eY eT hw.symm)).mp h.1,
    fun t ↦ ?_⟩
  obtain ⟨y, r, hr, hy⟩ := h.2 (eT.inv t)
  refine ⟨eY.hom y, r, freeAtPointOfRank_of_isOpenImmersion eY.hom G₂ y r
    (freeAtPointOfRank_of_moduleIso e hr), ?_⟩
  rw [← Scheme.Hom.comp_apply, ← hw, Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply,
    eT.inv_hom_id]
  rfl

/-- The condition depends only on the isomorphism class of the morphism and the module. -/
theorem freeOnSurjectiveOpen_iff_of_iso {Y T Y₂ T₂ : Scheme.{u}} (g : Y ⟶ T) (g₂ : Y₂ ⟶ T₂)
    (G : Y.Modules) (G₂ : Y₂.Modules) (eY : Y ≅ Y₂) (eT : T ≅ T₂)
    (hw : g ≫ eT.hom = eY.hom ≫ g₂) (e : G ≅ (Scheme.Modules.pullback eY.hom).obj G₂) :
    FreeOnSurjectiveOpen g G ↔ FreeOnSurjectiveOpen g₂ G₂ := by
  refine ⟨.map eY eT hw e, .map eY.symm eT.symm ?_ ?_⟩
  · exact (Iso.comp_inv_eq eT).mpr (by rw [Iso.symm_hom, Category.assoc, hw, eY.inv_hom_id_assoc])
  · exact ((Scheme.Modules.pullback eY.inv).mapIso e ≪≫
      (Scheme.Modules.pullbackComp eY.inv eY.hom).app G₂ ≪≫
      (Scheme.Modules.pullbackCongr eY.inv_hom_id).app G₂ ≪≫
      (Scheme.Modules.pullbackId Y₂).app G₂).symm

/-! ### Locality on the base -/

/-- The condition holds if it holds over every member of an open covering of the base. -/
theorem freeOnSurjectiveOpen_of_cover {Y T : Scheme.{u}} (g : Y ⟶ T) (G : Y.Modules)
    {ι : Type} (W : ι → T.Opens) (hcover : (⋃ i, (W i : Set T)) = Set.univ)
    (h : ∀ i, FreeOnSurjectiveOpen (pullback.snd g (W i).ι)
      ((Scheme.Modules.pullback (pullback.fst g (W i).ι)).obj G)) :
    FreeOnSurjectiveOpen g G := by
  have : MorphismProperty.RespectsIso @Flat :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : IsZariskiLocalAtTarget @Flat := HasRingHomProperty.instIsZariskiLocalAtTarget @Flat
  simp only [freeOnSurjectiveOpen_iff] at h ⊢
  refine ⟨IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Flat) W
    (TopologicalSpace.Opens.ext ((TopologicalSpace.Opens.coe_iSup W).trans hcover))
    fun i ↦ ?_, fun t ↦ ?_⟩
  · have hi := (h i).1
    rwa [← pullbackRestrictIsoRestrict_hom_morphismRestrict g (W i),
      MorphismProperty.cancel_left_of_respectsIso (P := @Flat)] at hi
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover.ge (Set.mem_univ t))
    obtain ⟨y, r, hr, hy⟩ := (h i).2 ⟨t, hi⟩
    refine ⟨pullback.fst g (W i).ι y, r, freeAtPointOfRank_of_isOpenImmersion _ G y r hr, ?_⟩
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact congrArg (W i).ι hy

/-! ### Stability under the strict transform -/

/-- If the condition holds for `G`, then it holds for the base change of `Y` to a blowup of `T` and
the strict transform of `G` there. -/
theorem freeOnSurjectiveOpen_sheaf {Y T : Scheme.{u}} (g : Y ⟶ T) (G : Y.Modules)
    [G.IsQuasicoherent] (I : T.IdealSheafData) (h : FreeOnSurjectiveOpen g G) :
    FreeOnSurjectiveOpen (pullback.snd g (blowUpToBase I))
      (DCAG.StrictTransform.sheaf g (blowUpToBase I) (exceptionalIdeal I) G) := by
  rw [freeOnSurjectiveOpen_iff] at h ⊢
  obtain ⟨_, h⟩ := h
  refine ⟨inferInstance, fun t ↦ ?_⟩
  obtain ⟨y, r, hr, hy⟩ := h (blowUpToBase I t)
  obtain ⟨z, rfl, hz⟩ := Scheme.Pullback.exists_preimage_pullback y t hy
  exact ⟨z, r, freeAtPointOfRank_strictTransformSheaf g I G z r hr, hz⟩

/-- The strict transform of a flat scheme is its base change to the blowup. -/
theorem isIso_strictTransform_subschemeι {Y T : Scheme.{u}} (g : Y ⟶ T) [Flat g]
    (I : T.IdealSheafData) :
    IsIso (DCAG.StrictTransform.ideal g (blowUpToBase I) (exceptionalIdeal I)).subschemeι := by
  rw [show DCAG.StrictTransform.ideal g (blowUpToBase I) (exceptionalIdeal I) = ⊥ from
    strictTransformIdeal_eq_bot_of_flat_at_exceptional g I fun x _ ↦ Flat.stalkMap g x]
  infer_instance

/-- For a flat morphism the condition for the strict transform is that for the base change to the
blowup. -/
theorem freeOnSurjectiveOpen_strictTransform_iff_sheaf {Y T : Scheme.{u}} (g : Y ⟶ T) [Flat g]
    (G : Y.Modules) (I : T.IdealSheafData) :
    FreeOnSurjectiveOpen (DCAG.Blowup.strictTransformMap g I)
        (DCAG.Blowup.strictTransformModule g I G) ↔
      FreeOnSurjectiveOpen (pullback.snd g (blowUpToBase I))
        (DCAG.StrictTransform.sheaf g (blowUpToBase I) (exceptionalIdeal I) G) := by
  have := isIso_strictTransform_subschemeι g I
  refine (freeOnSurjectiveOpen_iff_of_iso (strictTransformToBlowUp g I) _
    (strictTransformBlowUpModule g I G) _ (DCAG.Blowup.strictTransformIso g I) (blowUpIso I) ?_
    (DCAG.Blowup.pullbackStrictTransformModuleIso g I G).symm).symm.trans
      (freeOnSurjectiveOpen_iff_of_iso (strictTransformToBlowUp g I) _ _ _
        (asIso (DCAG.StrictTransform.ideal g (blowUpToBase I) (exceptionalIdeal I)).subschemeι)
        (Iso.refl _) (Category.comp_id _) (Iso.refl _))
  rw [DCAG.Blowup.strictTransformIso_hom_strictTransformMap]
  simp only [strictTransformToBlowUp, Category.assoc]

/-- The condition is stable under strict transforms. -/
theorem freeOnSurjectiveOpen_strictTransform {Y T : Scheme.{u}} (g : Y ⟶ T) (G : Y.Modules)
    [G.IsQuasicoherent] (I : T.IdealSheafData) (h : FreeOnSurjectiveOpen g G) :
    FreeOnSurjectiveOpen (DCAG.Blowup.strictTransformMap g I)
      (DCAG.Blowup.strictTransformModule g I G) :=
  have := h.1
  (freeOnSurjectiveOpen_strictTransform_iff_sheaf g G I).mpr (freeOnSurjectiveOpen_sheaf g G I h)

end AlgebraicGeometry
