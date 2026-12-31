/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/ExtendingFromOpen/RelativeDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.SymbolicPower
public import Preliminaries.MoreOnAlgebra.Flat.Finiteness
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import SchemeTheory.MoreOnMorphisms.FibreDimensionSpecialization
public import SchemeTheory.MoreOnMorphisms.FibrewiseDenseRelativeDimension
public import SchemeTheory.MoreOnMorphisms.Flatness.FiniteNeighborhood
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageValuativeDiagram
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Equidimensional
public import SchemeTheory.Varieties.GeometricFieldChange.QuasiFiniteCodimensionOne

/-!
# The relative dimension over a dense open

Let `f : X ⟶ S` be a flat morphism locally of finite type and `U` a dense open of `S` over
which the relative dimension of `f` is at most `e`.  If `f` is locally of finite presentation or `U`
is retrocompact, then the relative dimension of `f` is at most `e`.

## Main results

* `AlgebraicGeometry.relativeDimensionLE_of_dense_open`

## References

* [Stacks Project, Tag 081L](https://stacks.math.columbia.edu/tag/081L)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing

universe u

namespace AlgebraicGeometry

/-- At the generic point of an irreducible component, the local dimension of a scheme locally of
finite type over a field is the dimension of the component. -/
private theorem topologicalKrullDimAt_eq_topologicalKrullDim_of_closure_eq
    (k : Type u) [Field k] (Y : Scheme.{u}) (q : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType q] {Z : Set Y} (hZ : Z ∈ irreducibleComponents Y)
    {η : Y} (hη : closure ({η} : Set Y) = Z) :
    topologicalKrullDimAt Y η = topologicalKrullDim Z := by
  rw [topologicalKrullDimAt_eq_iSup_irreducibleComponents k Y q η]
  refine le_antisymm (iSup_le fun W => iSup_le fun hW => ?_) ?_
  · have hZW : Z ⊆ W := by
      rw [← hη]
      exact closure_minimal (Set.singleton_subset_iff.mpr hW.2)
        (isClosed_of_mem_irreducibleComponents W hW.1)
    rw [Set.Subset.antisymm (hZ.2 hW.1.1 hZW) hZW]
  · exact le_iSup_of_le Z (le_iSup_of_le ⟨hZ, hη ▸ subset_closure (Set.mem_singleton η)⟩ le_rfl)

/-- The local dimension of a fibre at a point does not change along an equality of base points. -/
private theorem topologicalKrullDimAt_fiber_cast {X S : Scheme.{u}} (f : X ⟶ S) {s t : S}
    (h : s = t) (y : f.fiber s) :
    topologicalKrullDimAt (f.fiber t) (h ▸ y) = topologicalKrullDimAt (f.fiber s) y := by
  cases h
  rfl

/-- If a morphism has dense range, then every point of the target lies in its scheme-theoretic
image. -/
private theorem exists_imageι_eq_of_denseRange {X S : Scheme.{u}} (f : X ⟶ S)
    (hf : Dense (Set.range f)) (s : S) : ∃ z : f.image, f.imageι z = s := by
  have hsub : Set.range f ⊆ Set.range f.imageι := by
    rintro y ⟨x, rfl⟩
    refine ⟨f.toImage x, ?_⟩
    have h := congrArg (fun k : X ⟶ S => k x) (Scheme.Hom.toImage_imageι f)
    simpa only [Scheme.Hom.comp_apply] using h
  have hall : Set.univ ⊆ Set.range f.imageι :=
    calc
      Set.univ = closure (Set.range f) := hf.closure_eq.symm
      _ ⊆ closure (Set.range f.imageι) := closure_mono hsub
      _ = Set.range f.imageι := f.imageι.isClosedEmbedding.isClosed_range.closure_eq
  exact hall (Set.mem_univ s)

/-- A flat morphism locally of finite type to the spectrum of a valuation ring is locally of finite
presentation ([Stacks, Tag 053E]). -/
private theorem locallyOfFinitePresentation_of_flat_over_valuationRing
    {A : Type u} [CommRing A] [IsDomain A] [ValuationRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [Flat f] [LocallyOfFiniteType f] :
    LocallyOfFinitePresentation f := by
  refine (HasRingHomProperty.iff_of_source_openCover
    (P := @LocallyOfFinitePresentation) (f := f) X.affineCover).2 fun i => ?_
  let g := X.affineCover.f i ≫ f
  have : Flat g := inferInstance
  have : LocallyOfFiniteType g := inferInstance
  let R := Γ(Spec (.of A), ⊤)
  let B := Γ(X.affineCover.X i, ⊤)
  let e : A ≃+* R := (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv
  let _ : IsDomain R := e.isDomain_iff.mp inferInstance
  let _ : PreValuationRing R := ⟨fun a b => by
    obtain ⟨c, hc | hc⟩ := ValuationRing.cond (e.symm a) (e.symm b)
    · exact ⟨e c, Or.inl (by
        simpa only [map_mul, RingEquiv.apply_symm_apply] using congrArg e hc)⟩
    · exact ⟨e c, Or.inr (by
        simpa only [map_mul, RingEquiv.apply_symm_apply] using congrArg e hc)⟩⟩
  let _ : ValuationRing R := .mk
  let _ : Algebra R B := (g.appTop).hom.toAlgebra
  let _ : Algebra.FiniteType R B := RingHom.finiteType_algebraMap.mp
    (g.finiteType_appLE (isAffineOpen_top (Spec (.of A)))
      (isAffineOpen_top (X.affineCover.X i)) (by simp))
  exact (finitePresentation_of_flat_of_finiteType_of_valuationRing (A := R) (B := B) (M := B)).1
    (g.flat_appLE (isAffineOpen_top (Spec (.of A)))
      (isAffineOpen_top (X.affineCover.X i)) (by simp))

/-- A point of `X` over an open `U` of `S` is the image of a point of `X ×_S U`. -/
private theorem exists_pullback_fst_eq_of_mem {X S : Scheme.{u}} (f : X ⟶ S) (U : S.Opens)
    {y : X} (hy : f y ∈ U) : ∃ z, pullback.fst f U.ι z = y := by
  rw [← Set.mem_range, Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
  exact hy

/-- Let `f` be flat and locally of finite presentation, with relative dimension at most `e` over a
dense open of `S`.  If `f` has relative dimension `d` on a nonempty open of `X`, then `d ≤ e`. -/
private theorem relativeDimension_le_of_dense_open {X S : Scheme.{u}} (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] (U : S.Opens) (hU : Dense (U : Set S)) (e d : ℕ)
    (hfe : RelativeDimensionLE (pullback.snd f U.ι) e)
    (V : X.Opens) (hVdim : RelativeDimension (V.ι ≫ f) d) (hV : (V : Set X).Nonempty) :
    d ≤ e := by
  have : LocallyOfFiniteType (V.ι ≫ f) := inferInstance
  let _ : UniversallyOpen f := UniversallyOpen.of_flat f
  have himage : (f '' (V : Set X)).Nonempty := by
    obtain ⟨w, hw⟩ := hV
    exact ⟨f w, w, hw, rfl⟩
  obtain ⟨s, ⟨y, hyV, hys⟩, hsU⟩ := hU.inter_open_nonempty _ (f.isOpenMap _ V.2) himage
  have hyU : f y ∈ (U : Set S) := hys ▸ hsU
  obtain ⟨z, hzfst⟩ := exists_pullback_fst_eq_of_mem f U hyU
  have hbound : topologicalKrullDimAt (f.fiber (f ((pullback.fst f U.ι) z)))
      (f.asFiber ((pullback.fst f U.ι) z)) ≤ (e : WithBot ℕ∞) :=
    (topologicalKrullDimAt_fiber_eq_of_isPullback (IsPullback.of_hasPullback f U.ι) z).symm ▸
      (relativeDimensionLEAt_iff _ _ _).mp (hfe.at z)
  have hd : (d : WithBot ℕ∞) ≤ (e : WithBot ℕ∞) :=
    topologicalKrullDimAt_fiber_eq_of_relativeDimension f V d hVdim ((pullback.fst f U.ι) z)
      (by rw [hzfst]; exact hyV) ▸ hbound
  exact_mod_cast hd

/-- Let `f` be flat and locally of finite presentation.  In a fibre of `f` every point lies on an
irreducible component `Z` of dimension the local dimension there, and the generic point `y` of `Z`
lies in an open of `X` on which `f` has constant relative dimension. -/
private theorem exists_topologicalKrullDimAt_fiber_eq_and_mem {X S : Scheme.{u}} (f : X ⟶ S)
    [Flat f] [LocallyOfFinitePresentation f] (x : X) :
    ∃ (y : X) (d : ℕ) (V : X.Opens), y ∈ V ∧ RelativeDimension (V.ι ≫ f) d ∧
      topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) =
        topologicalKrullDimAt (f.fiber (f y)) (f.asFiber y) := by
  obtain ⟨V, hVdense, hVdim⟩ := exists_open_relativeDimension_fiberwise_dense f
  have : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd f (S.fromSpecResidueField (f x))))
  have : IsLocallyNoetherian (f.fiber (f x)) :=
    LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField (f x))
  obtain ⟨Z, hZ, hxZ, hZdim⟩ :=
    exists_mem_irreducibleComponents_topologicalKrullDim_eq_topologicalKrullDimAt
      (S.residueField (f x)) (f.fiber (f x)) (f.fiberToSpecResidueField (f x)) (f.asFiber x)
  obtain ⟨η, hηZ⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
  have hη : f.fiberι (f x) η ∈ ((iSup V : X.Opens) : Set X) :=
    Scheme.mem_of_mem_genericPoints_of_isOpen_of_dense (f.fiber (f x))
      ((iSup V : X.Opens).2.preimage (f.fiberι (f x)).continuous) (hVdense (f x))
      (show closure ({η} : Set (f.fiber (f x))) ∈ irreducibleComponents _ by rwa [hηZ])
  obtain ⟨d, hd⟩ := Opens.mem_iSup.mp hη
  have hbase : f (f.fiberι (f x) η) = f x := (f.fiberHomeo (f x) η).2
  have hcast : hbase ▸ f.asFiber (f.fiberι (f x) η) = η :=
    (f.fiberι (f x)).isEmbedding.injective (DCAG.Flatness.fiberι_cast_asFiber f _ hbase)
  refine ⟨f.fiberι (f x) η, d, V d, hd, hVdim d, ?_⟩
  rw [← hZdim, ← topologicalKrullDimAt_fiber_cast f hbase, hcast,
    topologicalKrullDimAt_eq_topologicalKrullDim_of_closure_eq (S.residueField (f x))
      (f.fiber (f x)) (f.fiberToSpecResidueField (f x)) hZ hηZ]

/-- [Stacks, Tag 081L] for a morphism locally of finite presentation. -/
private theorem relativeDimensionLE_of_dense_open_of_locallyOfFinitePresentation
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFiniteType f]
    [LocallyOfFinitePresentation f] (U : S.Opens) (hU : Dense (U : Set S)) (e : ℕ)
    (hfe : RelativeDimensionLE (pullback.snd f U.ι) e) : RelativeDimensionLE f e := by
  intro x
  obtain ⟨y, d, V, hy, hV, hxy⟩ := exists_topologicalKrullDimAt_fiber_eq_and_mem f x
  have hd := relativeDimension_le_of_dense_open f U hU e d hfe V hV ⟨y, hy⟩
  rw [relativeDimensionLEAt_iff, hxy,
    topologicalKrullDimAt_fiber_eq_of_relativeDimension f V d hV y hy]
  exact_mod_cast hd

/-- If `X ×_S U` has relative dimension at most `e` over `U`, then so has the base change of `X` to
a scheme `T` over `S`, over the inverse image of `U`. -/
private theorem relativeDimensionLE_pullback_snd_preimage {X S T : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (U : S.Opens) (e : ℕ) (hfe : RelativeDimensionLE (pullback.snd f U.ι) e)
    (p : T ⟶ S) :
    RelativeDimensionLE (pullback.snd (pullback.snd f p) (p ⁻¹ᵁ U).ι) e := by
  have h := (IsPullback.of_hasPullback (pullback.snd f p) (p ⁻¹ᵁ U).ι).paste_horiz
    (IsPullback.of_hasPullback f p)
  have hw : (pullback.fst (pullback.snd f p) (p ⁻¹ᵁ U).ι ≫ pullback.fst f p) ≫ f =
      (pullback.snd (pullback.snd f p) (p ⁻¹ᵁ U).ι ≫ p ∣_ U) ≫ U.ι := by
    rw [Category.assoc _ (p ∣_ U), morphismRestrict_ι]
    exact h.w
  have h' : IsPullback (pullback.lift _ _ hw) (pullback.snd (pullback.snd f p) (p ⁻¹ᵁ U).ι)
      (pullback.snd f U.ι) (p ∣_ U) :=
    .of_right (by rwa [pullback.lift_fst, morphismRestrict_ι]) (pullback.lift_snd ..)
      (.of_hasPullback f U.ι)
  intro q
  rw [relativeDimensionLEAt_iff, topologicalKrullDimAt_fiber_eq_of_isPullback h' q]
  exact (relativeDimensionLEAt_iff _ _ _).mp (hfe.at _)

/-- Every point of `S` is the image of the closed point under a morphism from the spectrum of a
valuation ring for which the inverse image of a given dense retrocompact open is dense. -/
private theorem exists_valuationRing_dense_preimage {S : Scheme.{u}} (U : S.Opens)
    (hU : Dense (U : Set S)) (hretro : IsRetrocompact (U : Set S)) (s : S) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A)
      (p : Spec (.of A) ⟶ S), p (closedPoint A) = s ∧
        Dense ((p ⁻¹ᵁ U : (Spec (.of A)).Opens) : Set (Spec (.of A))) := by
  have : QuasiCompact U.ι := quasiCompact_iff_isSpectralMap.2
    (IsRetrocompact_iff_isSpectralMap_subtypeVal.mp hretro)
  obtain ⟨z, hz⟩ := exists_imageι_eq_of_denseRange U.ι
    (by simpa only [Scheme.Opens.range_ι] using hU) s
  obtain ⟨A, hA, hAd, hAv, K, hK, hAK, hAF, g, h, hcomm, hclosed⟩ :=
    exists_valuationRing_of_image_point U.ι z
  refine ⟨A, hA, hAd, hAv, h ≫ U.ι.imageι, (congrArg U.ι.imageι hclosed).trans hz, ?_⟩
  let j : Spec (.of K) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A K))
  have hcommS : g ≫ U.ι = j ≫ h ≫ U.ι.imageι := by
    rw [← Category.assoc, ← hcomm, Category.assoc, Scheme.Hom.toImage_imageι]
  have hgen : j (genericPoint (Spec (.of K))) = genericPoint (Spec (.of A)) := by
    rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
    exact PrimeSpectrum.ext ((RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective A K))
  have hdense : Dense ({genericPoint (Spec (.of A))} : Set (Spec (.of A))) := fun t ↦
    specializes_iff_mem_closure.mp (genericPoint_specializes t)
  refine hdense.mono (Set.singleton_subset_iff.mpr ?_)
  change (h ≫ U.ι.imageι) (genericPoint (Spec (.of A))) ∈ (U : Set S)
  rw [← hgen, ← Scheme.Hom.comp_apply, ← hcommS]
  exact (g (genericPoint (Spec (.of K)))).property

/-- Let `f` be a flat morphism locally of finite type whose relative dimension over a dense open `U`
of the base is at most `e`.  If `f` is locally of finite presentation or `U` is retrocompact, then
the relative dimension of `f` is at most `e`. -/
@[stacks 081L]
theorem relativeDimensionLE_of_dense_open {X S : Scheme.{u}} (f : X ⟶ S)
    [Flat f] [LocallyOfFiniteType f] (U : S.Opens) (hU : Dense (U : Set S)) (e : ℕ)
    (hfe : RelativeDimensionLE (pullback.snd f U.ι) e)
    (hfin : LocallyOfFinitePresentation f ∨ IsRetrocompact (U : Set S)) :
    RelativeDimensionLE f e := by
  rcases hfin with hfp | hretro
  · exact relativeDimensionLE_of_dense_open_of_locallyOfFinitePresentation f U hU e hfe
  · intro x
    obtain ⟨A, _, _, _, p, hp, hdense⟩ := exists_valuationRing_dense_preimage U hU hretro (f x)
    have := locallyOfFinitePresentation_of_flat_over_valuationRing (pullback.snd f p)
    have hT := relativeDimensionLE_of_dense_open_of_locallyOfFinitePresentation (pullback.snd f p)
      (p ⁻¹ᵁ U) hdense e (relativeDimensionLE_pullback_snd_preimage f U e hfe p)
    obtain ⟨q, rfl, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := p) x
      (closedPoint A) hp.symm
    rw [relativeDimensionLEAt_iff,
      ← topologicalKrullDimAt_fiber_eq_of_isPullback (IsPullback.of_hasPullback f p) q]
    exact (relativeDimensionLEAt_iff _ _ _).mp (hT.at q)

end AlgebraicGeometry
