/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIntegral/NowhereDenseGenericFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.DenseFlatLocus
public import SchemeTheory.MoreOnMorphisms.FibreDimensionSpecialization
public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.FibreDimension
public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.FibrePoints
public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.Topology
public import SchemeTheory.MoreOnMorphisms.SourceMap
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Bounded
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Reduction

/-!
# Nowhere dense generic fibre

## Main results

* `AlgebraicGeometry.exists_open_isNowhereDense_fiber`: let `f : X ⟶ Y` be of finite type with `Y`
  irreducible.  If a closed subset of `X` is nowhere dense in the generic fibre, it is nowhere dense
  in the fibres over a nonempty open of `Y`.

## References

* [Stacks Project, Tag 054X](054X)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The morphism of fibres given by `i` maps the point of the fibre given by `t` to that given by `i
t`. -/
private theorem fiberMap_asFiber {T X S : Scheme.{u}} (i : T ⟶ X) (f : X ⟶ S) (t : T) :
    f.fiberMap i (f (i t)) ((i ≫ f).asFiber t) = f.asFiber (i t) :=
  (f.fiberι (f (i t))).isEmbedding.injective
    ((f.fiberι_fiberMap i (f (i t)) ((i ≫ f).asFiber t)).trans
      ((congrArg i ((i ≫ f).fiberι_asFiber t)).trans (f.fiberι_asFiber (i t)).symm))

/-- The fibres of a morphism of finite type are Noetherian spaces. -/
private theorem noetherianSpace_fiber {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f]
    [QuasiCompact f] (y : Y) : NoetherianSpace (f.fiber y) :=
  have := isLocallyNoetherian_fiber_of_locallyOfFiniteType f y
  have : IsNoetherian (f.fiber y) := {}
  inferInstance

/-- Let `g` be flat over the open `V`.  Then a generalization of `g t`, for `g t ∈ V`, is the image
of a generalization of `t`. -/
private theorem exists_specializes_of_flat_resLE {T Y : Scheme.{u}} (g : T ⟶ Y) {V : Y.Opens}
    (hV : Flat (g.resLE V (g ⁻¹ᵁ V) le_rfl)) {t : T} (ht : g t ∈ V) {η : Y} (h : η ⤳ g t) :
    ∃ t', t' ⤳ t ∧ g t' = η := by
  have : Flat ((g ⁻¹ᵁ V).ι ≫ g) := by
    rw [← Scheme.Hom.resLE_comp_ι g le_rfl]
    infer_instance
  obtain ⟨z, hz, hzη⟩ := Flat.generalizingMap ((g ⁻¹ᵁ V).ι ≫ g)
    (show η ⤳ ((g ⁻¹ᵁ V).ι ≫ g) ⟨t, ht⟩ from h)
  exact ⟨(g ⁻¹ᵁ V).ι z, hz.map (g ⁻¹ᵁ V).ι.continuous, hzη⟩

/-- Let `g` be flat and of finite presentation over the open `V`, and let `t` be a generic point of
a component of its fibre, over a point of `V`.  Then the fibres of `g` have the same local dimension
at `t` and at its generalizations. -/
private theorem topologicalKrullDimAt_asFiber_eq_of_specializes {T Y : Scheme.{u}} (g : T ⟶ Y)
    {V : Y.Opens} (hflat : Flat (g.resLE V (g ⁻¹ᵁ V) le_rfl))
    (hfp : LocallyOfFinitePresentation (g.resLE V (g ⁻¹ᵁ V) le_rfl)) {t' t : T} (h : t' ⤳ t)
    (ht : g t ∈ V) (hgen : g.asFiber t ∈ genericPoints (g.fiber (g t))) :
    topologicalKrullDimAt (g.fiber (g t')) (g.asFiber t') =
      topologicalKrullDimAt (g.fiber (g t)) (g.asFiber t) := by
  let j := (g ⁻¹ᵁ V).ι
  have : Flat (j ≫ g) := by
    rw [← Scheme.Hom.resLE_comp_ι g le_rfl]
    infer_instance
  have : LocallyOfFinitePresentation (j ≫ g) := by
    rw [← Scheme.Hom.resLE_comp_ι g le_rfl]
    infer_instance
  let z : (g ⁻¹ᵁ V).toScheme := ⟨t, ht⟩
  let z' : (g ⁻¹ᵁ V).toScheme := ⟨t', (h.map g.continuous).mem_open V.2 ht⟩
  have hz : z' ⤳ z := j.isOpenEmbedding.isInducing.specializes_iff.mp h
  have hgen' : (j ≫ g).asFiber z ∈ genericPoints ((j ≫ g).fiber (g t)) :=
    genericPoints_preimage_of_isOpenImmersion (g.fiberMap j (g t))
      ((congrArg (· ∈ genericPoints (g.fiber (g t))) (fiberMap_asFiber j g z)).mpr hgen)
  exact (fiberDimensionAt_comp_openImmersion j g z').symm.trans
    ((topologicalKrullDimAt_fiber_eq_of_specialization_of_mem_genericPoints (j ≫ g) hz hgen').trans
      (fiberDimensionAt_comp_openImmersion j g z))

/-- Let `i : T ⟶ X` be a closed immersion, and let `i t` be a generic point of a component of the
fibre of `f`.  Then `t` is one of the fibre of `i ≫ f`, with the same local dimension. -/
private theorem asFiber_comp_mem_genericPoints_of_isClosedImmersion {T X Y : Scheme.{u}} (i : T ⟶ X)
    [IsClosedImmersion i] (f : X ⟶ Y) [LocallyOfFiniteType f] {t : T}
    (h : f.asFiber (i t) ∈ genericPoints (f.fiber (f (i t)))) :
    (i ≫ f).asFiber t ∈ genericPoints ((i ≫ f).fiber (f (i t))) ∧
      topologicalKrullDimAt ((i ≫ f).fiber (f (i t))) ((i ≫ f).asFiber t) =
        topologicalKrullDimAt (f.fiber (f (i t))) (f.asFiber (i t)) := by
  have ht := fiberMap_asFiber i f t
  have h' : f.fiberMap i (f (i t)) ((i ≫ f).asFiber t) ∈ genericPoints (f.fiber (f (i t))) :=
    ht.symm ▸ h
  have hgen := genericPoints_preimage_of_isClosedImmersion (f.fiberMap i (f (i t))) h'
  exact ⟨hgen, ht ▸ topologicalKrullDimAt_eq_of_isClosedImmersion_genericPoints
    (f.fiberMap i (f (i t))) (Y.residueField (f (i t))) ((i ≫ f).fiberToSpecResidueField _)
    (f.fiberToSpecResidueField _) hgen h'⟩

/-- Let `i : T ⟶ X` be a closed immersion, and let the fibres of `i ≫ f` and `f` have the same local
dimension at `t` and `i t`.  Then the image of `i` contains an irreducible component of the fibre of
`f` at `i t`. -/
private theorem exists_irreducibleComponent_subset_of_topologicalKrullDimAt_eq {T X Y : Scheme.{u}}
    (i : T ⟶ X) [IsClosedImmersion i] (f : X ⟶ Y) [LocallyOfFiniteType f] (t : T)
    (h : topologicalKrullDimAt ((i ≫ f).fiber (f (i t))) ((i ≫ f).asFiber t) =
      topologicalKrullDimAt (f.fiber (f (i t))) (f.asFiber (i t))) :
    ∃ C ∈ irreducibleComponents (f.fiber (f (i t))),
      C ⊆ f.fiberι (f (i t)) ⁻¹' Set.range i := by
  let φ := f.fiberMap i (f (i t))
  have : LocallyOfFiniteType ((i ≫ f).fiberToSpecResidueField (f (i t))) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd (i ≫ f) _))
  obtain ⟨B, hB, htB, hBdim⟩ :=
    exists_mem_irreducibleComponents_topologicalKrullDim_eq_topologicalKrullDimAt
      (Y.residueField (f (i t))) ((i ≫ f).fiber (f (i t)))
      ((i ≫ f).fiberToSpecResidueField (f (i t))) ((i ≫ f).asFiber t)
  let D : IrreducibleCloseds (f.fiber (f (i t))) := ⟨φ '' B, hB.1.image φ φ.continuous.continuousOn,
    φ.isClosedEmbedding.isClosedMap B (isClosed_of_mem_irreducibleComponents B hB)⟩
  have hD : topologicalKrullDim (D : Set (f.fiber (f (i t)))) = topologicalKrullDimAt _ _ :=
    ((φ.isEmbedding.homeomorphImage B).isHomeomorph.topologicalKrullDim_eq _).symm.trans
      (hBdim.trans h)
  obtain ⟨n, hn⟩ := exists_topologicalKrullDimAt_le (f.fiber (f (i t)))
    (Y.residueField (f (i t))) (f.fiberToSpecResidueField (f (i t))) (f.asFiber (i t))
  have hfin : topologicalKrullDim (D : Set (f.fiber (f (i t)))) ≠ ⊤ :=
    ((hD.le.trans hn).trans_lt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top n))).ne
  obtain ⟨C, hC, hDC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ D.isIrreducible
  have hCdim : topologicalKrullDim C ≤ topologicalKrullDim (D : Set (f.fiber (f (i t)))) := by
    rw [hD, topologicalKrullDimAt_eq_iSup_irreducibleComponents (Y.residueField (f (i t)))
      (f.fiber (f (i t))) (f.fiberToSpecResidueField (f (i t))) (f.asFiber (i t))]
    exact le_iSup_of_le C (le_iSup_of_le ⟨hC, hDC ⟨_, htB, fiberMap_asFiber i f t⟩⟩ le_rfl)
  have hDC' : D = ⟨C, hC.1, isClosed_of_mem_irreducibleComponents C hC⟩ := by_contra fun hne ↦
    hCdim.not_gt (topologicalKrullDim_coe_lt_coe_of_lt D _ (lt_of_le_of_ne hDC hne) hfin)
  refine ⟨C, hC, ?_⟩
  rw [← show (D : Set (f.fiber (f (i t)))) = C from congrArg IrreducibleCloseds.carrier hDC']
  rintro _ ⟨z, -, rfl⟩
  exact ⟨_, (f.fiberι_fiberMap i (f (i t)) z).symm⟩

/-- Let `i : T ⟶ X` be a closed immersion, and let the fibres of `i ≫ f` and `f` have the same local
dimension at `t` and `i t`.  Then the image of `i` is not nowhere dense in the fibre of `f` at `i
t`. -/
private theorem not_isNowhereDense_of_topologicalKrullDimAt_eq {T X Y : Scheme.{u}} (i : T ⟶ X)
    [IsClosedImmersion i] (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] (t : T)
    (h : topologicalKrullDimAt ((i ≫ f).fiber (f (i t))) ((i ≫ f).asFiber t) =
      topologicalKrullDimAt (f.fiber (f (i t))) (f.asFiber (i t))) :
    ¬ IsNowhereDense (f.fiberι (f (i t)) ⁻¹' Set.range i) := by
  obtain ⟨C, hC, hCi⟩ := exists_irreducibleComponent_subset_of_topologicalKrullDimAt_eq i f t h
  have := noetherianSpace_fiber f (f (i t))
  obtain ⟨O, hO, hOne, hOC⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C hC
  refine fun hnd ↦ ?_
  rw [IsNowhereDense, (i.isClosedEmbedding.isClosed_range.preimage
    (f.fiberι (f (i t))).continuous).closure_eq] at hnd
  exact (hOne.mono (hO.subset_interior_iff.mpr (hOC.trans hCi))).ne_empty hnd

/-- The case of a reduced base of `exists_open_isNowhereDense_fiber`. -/
theorem exists_open_isNowhereDense_fiber_of_isReduced {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsReduced Y] [LocallyOfFiniteType f] [QuasiCompact f] (Z : Set X)
    (hZ : IsClosed Z) (η : Y) (hη : IsGenericPoint η Set.univ)
    (hηZ : IsNowhereDense ((f.fiberι η) ⁻¹' Z)) :
    ∃ W : Set Y, IsOpen W ∧ W.Nonempty ∧ ∀ y ∈ W, IsNowhereDense ((f.fiberι y) ⁻¹' Z) := by
  obtain ⟨U, V, hU, hV, hflatF, hfpF, hflatG, hfpG⟩ :=
    exists_dense_opens_flat_source_and_closed f Z hZ
  let i := (Scheme.IdealSheafData.vanishingIdeal ⟨Z, hZ⟩).subschemeι
  have hi : Set.range i = Z := (Scheme.IdealSheafData.range_subschemeι _).trans
    (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
  refine ⟨(U : Set Y) ∩ (V : Set Y), U.2.inter V.2,
    ⟨η, hη.mem_of_isOpen_of_dense U.2 hU, hη.mem_of_isOpen_of_dense V.2 hV⟩, ?_⟩
  rintro y ⟨hyU, hyV⟩
  by_contra hnd
  have := noetherianSpace_fiber f y
  obtain ⟨p, hpZ, hp⟩ := exists_mem_genericPoints_of_not_isNowhereDense
    (hZ.preimage (f.fiberι y).continuous) hnd
  obtain ⟨t, ht⟩ := hi.ge hpZ
  obtain rfl : f (i t) = y := (congrArg f ht).trans (f.apply_fiberι y p)
  obtain rfl : p = f.asFiber (i t) :=
    (f.fiberι _).isEmbedding.injective (ht.symm.trans (f.fiberι_asFiber _).symm)
  obtain ⟨hgen, hdim⟩ := asFiber_comp_mem_genericPoints_of_isClosedImmersion i f hp
  obtain ⟨t', ht', rfl⟩ := exists_specializes_of_flat_resLE (i ≫ f) hflatG hyV
    (hη.specializes (Set.mem_univ ((i ≫ f) t)))
  have hdimG := topologicalKrullDimAt_asFiber_eq_of_specializes (i ≫ f) hflatG
    hfpG.locallyOfFinitePresentation ht' hyV hgen
  have hdimF := topologicalKrullDimAt_asFiber_eq_of_specializes f hflatF
    hfpF.locallyOfFinitePresentation (ht'.map i.continuous) hyU hp
  have hnot := not_isNowhereDense_of_topologicalKrullDimAt_eq i f t'
    (hdimG.trans (hdim.trans hdimF.symm))
  rw [hi] at hnot
  exact hnot hηZ

/-- Let `f : X ⟶ Y` be of finite type and `η` a generic point of `Y`.  If a closed subset of `X` is
nowhere dense in the fibre over `η`, then it is nowhere dense in the fibres over a nonempty open of
`Y`. -/
@[stacks 054X]
theorem exists_open_isNowhereDense_fiber {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] (Z : Set X) (hZ : IsClosed Z) (η : Y)
    (hη : IsGenericPoint η Set.univ) (hηZ : IsNowhereDense ((f.fiberι η) ⁻¹' Z)) :
    ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧
      ∀ y ∈ V, IsNowhereDense ((f.fiberι y) ⁻¹' Z) := by
  let r : Y.nilradical.subscheme ⟶ Y := Y.nilradical.subschemeι
  let a : pullback f r ⟶ X := pullback.fst f r
  have : IsReduced Y.nilradical.subscheme := isReduced_nilradical_subscheme Y
  have hr : UniversalHomeomorphism r := inferInstance
  have hbase : UniversalHomeomorphism a :=
    ⟨(MorphismProperty.universally_isStableUnderBaseChange
      (topologically @IsHomeomorph)).of_isPullback
        (IsPullback.of_hasPullback f r).flip hr.universally_isHomeomorph⟩
  have ha : IsHomeomorph a := hbase.universally_isHomeomorph _ _ _ IsPullback.of_id_snd
  have hb : IsHomeomorph r := hr.universally_isHomeomorph _ _ _ IsPullback.of_id_snd
  let e : Y.nilradical.subscheme ≃ₜ Y := hb.homeomorph r
  have key (y : Y.nilradical.subscheme) :=
    isNowhereDense_fiberι_preimage_iff_of_isHomeomorph f (pullback.snd f r) a r ha hb
      (fun x ↦ congrArg (fun h : pullback f r ⟶ Y ↦ h x) pullback.condition) y (a ⁻¹' Z) Z
      fun _ ↦ Iff.rfl
  obtain ⟨η, rfl⟩ := e.surjective η
  have hη' : IsGenericPoint η Set.univ := by
    simpa [e.symm.surjective.range_eq] using hη.image e.symm.continuous
  obtain ⟨V, hV, hVne, hVZ⟩ := exists_open_isNowhereDense_fiber_of_isReduced (pullback.snd f r)
    (a ⁻¹' Z) (hZ.preimage ha.continuous) η hη' ((key η).mpr hηZ)
  refine ⟨r '' V, hb.isOpenMap _ hV, hVne.image _, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (key y).mp (hVZ y hy)

end AlgebraicGeometry
