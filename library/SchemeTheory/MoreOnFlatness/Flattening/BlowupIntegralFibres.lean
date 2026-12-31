/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/BlowupIntegralFibres0811.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.MoreOnFlatness.Flattening.BlowupIntegralFibresRankDecomposition
public import SchemeTheory.MoreOnMorphisms.FiberRank.FlatFibreFiniteFree

/-!
# Flattening by blowups for families with geometrically integral fibres

## Main results

* `AlgebraicGeometry.exists_isAdmissibleBlowup_opens_finitelyLocallyFree_surjective`: let `S` be a
  quasi-compact and quasi-separated scheme, `f : X ⟶ S` affine, flat and of finite presentation with
  geometrically integral fibres, `U` a quasi-compact open of `S` and `F` a quasi-coherent module of
  finite type on `X` that is of finite presentation over `U` and flat over `S` at the generic points
  of the fibres over `U`. After some `U`-admissible blowup of `S` the strict transform of `F` is
  finite locally free on an open that surjects onto the blowup.

## References

* [Stacks Project, Tag 080P](https://stacks.math.columbia.edu/tag/080P)
* [Stacks Project, Tag 080Q](https://stacks.math.columbia.edu/tag/080Q)
* [Stacks Project, Tag 080Y](https://stacks.math.columbia.edu/tag/080Y)
* [Stacks Project, Tag 0810](https://stacks.math.columbia.edu/tag/0810)
* [Stacks Project, Tag 0811](https://stacks.math.columbia.edu/tag/0811)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- If `F` is of finite presentation over the open `U` of `S`, then so is its base change to `U`. -/
private theorem isFinitePresentation_pullback_fst_of_restrict {S X : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) (U : S.Opens) (hFU : (F.restrict (f ⁻¹ᵁ U).ι).IsFinitePresentation) :
    ((Scheme.Modules.pullback (pullback.fst f U.ι)).obj F).IsFinitePresentation :=
  (SheafOfModules.isFinitePresentation.{u, u, u} _).prop_of_iso
    ((Scheme.Modules.pullback (pullbackRestrictIsoRestrict f U).hom).mapIso
        ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app F) ≪≫
      (Scheme.Modules.pullbackComp (pullbackRestrictIsoRestrict f U).hom (f ⁻¹ᵁ U).ι).app F ≪≫
      (Scheme.Modules.pullbackCongr (pullbackRestrictIsoRestrict_hom_ι f U)).app F)
    (DCAG.AlgebraicGeometry.ModuleLimits.isFinitePresentation_pullback _ _)

/-- Let `f : X ⟶ S` be of finite presentation with geometrically integral fibres and `F` a
quasi-coherent module on `X` of finite presentation over an open `U` of `S`.  If `F` is flat over
`S` at a point over `U` whose closure contains its fibre, then `F` is finite locally free near this
point.  See also [Stacks, Tag 080Q]. -/
theorem exists_freeAtPointOfRank_of_isFlatOverAt_over_open {S X : Scheme.{u}} (f : X ⟶ S)
    [GeometricallyIntegral f] (hf : AlgebraicGeometry.FinitePresentation f)
    (F : X.Modules) [F.IsQuasicoherent] (U : S.Opens)
    (hFU : (F.restrict (f ⁻¹ᵁ U).ι).IsFinitePresentation)
    (x : X) (hxU : f.base x ∈ U) (hgen : f.base ⁻¹' {f.base x} ⊆ closure {x})
    (hflat : IsFlatOverAt f.toLRSHom.toShHom F x) :
    ∃ r : ℕ, FreeAtPointOfRank F x r := by
  have hpb := IsPullback.of_hasPullback f U.ι
  have : GeometricallyIntegral (pullback.snd f U.ι) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb ‹GeometricallyIntegral f›
  have := isFinitePresentation_pullback_fst_of_restrict f F U hFU
  obtain ⟨z, rfl⟩ : ∃ z, pullback.fst f U.ι z = x :=
    ⟨(pullbackRestrictIsoRestrict f U).inv ⟨x, hxU⟩,
      congrArg (fun k : (f ⁻¹ᵁ U).toScheme ⟶ X ↦ k ⟨x, hxU⟩)
        (pullbackRestrictIsoRestrict_inv_fst f U)⟩
  have hflatz : IsFlatOverAt (pullback.snd f U.ι).toLRSHom.toShHom
      ((Scheme.Modules.pullback (pullback.fst f U.ι)).obj F) z := by
    let G : SheafOfModules.{u} (structureSheafRing X.toRingedSpace) := F
    have hG : G.IsQuasicoherent := ‹F.IsQuasicoherent›
    exact modulePullback_isFlatOverAt hpb G z hflat
  obtain ⟨V, hzV, n, ⟨e⟩⟩ := Scheme.Modules.exists_iso_free_over_of_flat_over_at_of_flat_fiber_stalk
    (pullback.snd f U.ι) (.of_isPullback hpb hf)
    ((Scheme.Modules.pullback (pullback.fst f U.ι)).obj F) z hflatz
    (flat_fibre_stalk_of_fibre_subset_closure (pullback.snd f U.ι) _ z
      (fibre_subset_closure_pullback_of_isOpenImmersion f U.ι z hgen))
  exact ⟨n, freeAtPointOfRank_of_isOpenImmersion (pullback.fst f U.ι) F z n
    (freeAtPointOfRank_of_over_iso_free _ hzV n e)⟩

/-- Let `S` be a quasi-compact and quasi-separated scheme, `f : X ⟶ S` affine, flat and of finite
presentation with geometrically integral fibres, `U` a quasi-compact open of `S` and `F` a
quasi-coherent module of finite type on `X` that is of finite presentation over `U` and flat over
`S` at the points over `U` whose closure contains their fibre.  There are an ideal of finite
presentation on `S` with support outside `U` and an open of the base change of `X` to its blowup,
such that the open surjects onto the blowup and the strict transform of `F` is finite locally free
on it. -/
@[stacks 0811]
theorem exists_isAdmissibleBlowup_opens_finitelyLocallyFree_surjective
    {S X : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S] (f : X ⟶ S)
    [IsAffineHom f] [Flat f] [GeometricallyIntegral f]
    (hf : AlgebraicGeometry.FinitePresentation f)
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (U : S.Opens)
    (hU : IsCompact (U : Set S))
    (hFU : (F.restrict (f ⁻¹ᵁ U).ι).IsFinitePresentation)
    (hflat : ∀ x : X, f.base x ∈ U → f.base ⁻¹' {f.base x} ⊆ closure {x} →
      IsFlatOverAt f.toLRSHom.toShHom F x) :
    ∃ I : S.IdealSheafData,
      FinitePresentation I.subschemeι ∧
      Disjoint (U : Set S) (I.support : Set S) ∧
      DCAG.Blowup.IsAdmissibleBlowup U (blowUpToBase I) ∧
      ∃ V : (DCAG.StrictTransform.baseChange f (blowUpToBase I)).Opens,
        (∀ z : DCAG.StrictTransform.baseChange f (blowUpToBase I), z ∈ V →
          ∃ (W : (DCAG.StrictTransform.baseChange f (blowUpToBase I)).Opens) (n : ℕ),
            z ∈ W ∧ W ≤ V ∧
            Nonempty ((DCAG.StrictTransform.sheaf f (blowUpToBase I)
              (exceptionalIdeal I) F).restrict W.ι ≅
                SheafOfModules.free.{u} (ULift.{u} (Fin n)))) ∧
        Function.Surjective (V.ι ≫ pullback.snd f (blowUpToBase I)).base := by
  let D : FlatteningSituation.{u} :=
    { S := S, X := X, f := f, finitePresentation := hf, F := F, U := U, compact_U := hU
      finitePresentation_restrict := hFU
      free_at_generic := fun x hx hgen ↦
        exists_freeAtPointOfRank_of_isFlatOverAt_over_open f hf F U hFU x hx hgen
          (hflat x hx hgen) }
  obtain ⟨A, hA⟩ := D.exists_hasRankIn
  obtain ⟨I, hI, hIU, hP⟩ := FlatteningSituation.isSolvable_of_hasRankIn A.card D A le_rfl hA
  obtain ⟨-, V, hV, hVs⟩ := (freeOnSurjectiveOpen_strictTransform_iff_sheaf f F I).mp hP
  refine ⟨I, hI, hIU, (DCAG.Blowup.isAdmissibleBlowup_iff U (blowUpToBase I)).mpr
    ⟨I, hI, hIU, Iso.refl _, Category.id_comp _⟩, V, fun z hz ↦ ?_, hVs⟩
  obtain ⟨n, hn⟩ := hV z hz
  obtain ⟨W, hzW, hWV, h⟩ := exists_restrict_iso_free_le_of_freeAtPointOfRank
    (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F) z n V hz hn
  exact ⟨W, n, hzW, hWV, h⟩

end AlgebraicGeometry
