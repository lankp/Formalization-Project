/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DenseSchematicLocusBoundedChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FinitenessConditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BoundedChartTopStratum
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.ConstantFibreDegreeChart
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocus
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.MonomorphicFieldRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Groupoids.FiniteFlatQuotient.FppfQuotient
public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.QuasiAffineAndImmersion
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification

/-!
# The schematic locus of an algebraic space with a bounded affine chart

Let `X` be an algebraic space with a surjective étale chart by an affine scheme whose fibres are
universally bounded. Then `X` has a dense open subspace that is a scheme.

## Main results

* `AlgebraicGeometry.Space.exists_denseRange_isRepresentable_isOpenSubspace_of_boundedAffineChart`:
  the statement above
* `isRepresentable_of_presheafSurjective_presheafEtale_of_isFiniteLocallyFree_relation`, in the
  namespace `AlgebraicGeometry.Space`: an algebraic space `Z` with a surjective étale chart `V` is a
  scheme if `V ×_Z V ⟶ V` is finite locally free and every finite subset of `V` lies in an affine
  open subscheme
* `AlgebraicGeometry.Space.exists_chart_openSubspaceOfPoints`: an étale chart restricts to an étale
  chart of an open subspace
* `AlgebraicGeometry.Space.property_map_snd_of_isPullback`: the fibres of a base change of a
  morphism are fibres of the morphism

## References

* [Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY)
* [Stacks Project, Tag 03JI](https://stacks.math.columbia.edu/tag/03JI)
* [Stacks Project, Tag 03JL](https://stacks.math.columbia.edu/tag/03JL)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Morphisms

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The fibres of a base change -/

/-- Let `ψ : V ⟶ Z` be the base change of `φ : U ⟶ X` along `κ : Z ⟶ X`, and let `T` be a scheme
over `Z`. A property of morphisms of schemes that respects isomorphisms holds for the base change of
`ψ` to `T` if and only if it holds for the base change of `φ` to `T`. -/
theorem property_map_snd_of_isPullback (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {X Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U V : BigFppfOver B S hS}
    {φ : yoneda.obj U ⟶ X} (hφ : yoneda.relativelyRepresentable φ)
    {ψ : yoneda.obj V ⟶ Z} (hψ : yoneda.relativelyRepresentable ψ)
    {κ : Z ⟶ X} {j : V ⟶ U} (hsq : IsPullback ψ (yoneda.map j) κ φ)
    {T : BigFppfOver B S hS} (a : yoneda.obj T ⟶ Z) :
    P ((BigFppfOver.toScheme B S hS).map (hψ.snd a)) ↔
      P ((BigFppfOver.toScheme B S hS).map (hφ.snd (a ≫ κ))) :=
  property_map_iff_of_isPullback B S hS P hφ ((hψ.isPullback a).flip.paste_vert hsq).flip

/-! ### Finite sets of points of an open subscheme of an affine scheme -/

/-- A finite set of points of an open subscheme of an affine scheme lies in an affine open subscheme
(see [Stacks, Tag 01ZY]). -/
theorem exists_affineOpen_containing_finite_of_isOpenImmersion_isAffine {V U : Scheme.{u}}
    (i : V ⟶ U) [_root_.AlgebraicGeometry.IsOpenImmersion i] [IsAffine U]
    {E : Set V} (hE : E.Finite) : ∃ O : V.Opens, IsAffineOpen O ∧ E ⊆ O :=
  DCAG.AmpleCluster.exists_affineOpen_containing_finite_of_immersion_affine i hE

/-! ### Restricting a chart to an open subspace -/

/-- Let `U ⟶ X` be a surjective étale chart and `W` an open subset of `|X|`. The open subspace of
`X` with points `W` has a surjective étale chart by an open subscheme of `U`, its inverse image in
`U`. -/
theorem exists_chart_openSubspaceOfPoints {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U : BigFppfOver B S hS} (φ : yoneda.obj U ⟶ X)
    (hsurj : (MorphismProperty.inverseImage (@Surjective.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ)
    (hetale : (MorphismProperty.inverseImage (@Etale.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ)
    (W : Set (points B S hS X)) (hW : IsOpen W) :
    ∃ (V : BigFppfOver B S hS) (i : V ⟶ U)
      (ψ : yoneda.obj V ⟶ (openSubspaceOfPoints B S hS X W).toFunctor),
      _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map i) ∧
        IsPullback ψ (yoneda.map i) (openSubspaceOfPoints B S hS X W).ι φ ∧
        (MorphismProperty.inverseImage (@Surjective.{u})
          (BigFppfOver.toScheme B S hS)).presheaf ψ ∧
        (MorphismProperty.inverseImage (@Etale.{u})
          (BigFppfOver.toScheme B S hS)).presheaf ψ := by
  set Z := openSubspaceOfPoints B S hS X W with hZdef
  rw [isOpen_pointTopology_iff] at hW
  obtain ⟨V₀, hV₀, hpoints⟩ := hW U φ
  obtain ⟨V, i, hi, hirange, hiuniv⟩ := exists_restrict_bigFppfOver U ⟨V₀, hV₀⟩
  have hmono : Mono i := inverseImage_isOpenImmersion_le_monomorphisms i hi
  have hmi : Mono (yoneda.map i) := inferInstance
  have hkey : Subfunctor.range (yoneda.map i) = Z.preimage φ :=
    range_yoneda_map_eq_preimage_openSubspaceOfPoints B S hS W φ i V₀ hirange hiuniv hpoints
  have hiso := Subfunctor.isIso_lift hkey.le hkey.ge
  have hsq := Subfunctor.isPullback_fromPreimage Z φ
  have hpb : IsPullback (Subfunctor.lift (yoneda.map i) hkey.le ≫ Z.fromPreimage φ)
      (yoneda.map i) Z.ι φ :=
    hsq.of_iso' (asIso (Subfunctor.lift (yoneda.map i) hkey.le)) (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  have hbc : ∀ P : MorphismProperty (BigFppfOver B S hS), P.presheaf φ →
      P.presheaf (Subfunctor.lift (yoneda.map i) hkey.le ≫ Z.fromPreimage φ) := fun P h =>
    (MorphismProperty.relative_isStableUnderBaseChange P).of_isPullback hpb.flip h
  exact ⟨V, i, _, hi, hpb, hbc _ hsurj, hbc _ hetale⟩

/-! ### Representability by a finite locally free relation -/

/-- If the second projection `V ×_Z V ⟶ V` is finite locally free, then so is the first. -/
private theorem isFiniteLocallyFree_map_fst'_self
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {V : BigFppfOver B S hS} {ψ : yoneda.obj V ⟶ Z}
    (hrep : yoneda.relativelyRepresentable ψ)
    (hs : IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map (hrep.snd ψ))) :
    IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map (hrep.fst' ψ)) := by
  have he : (BigFppfOver.toScheme B S hS).map (hrep.symmetry hrep) ≫
      (BigFppfOver.toScheme B S hS).map (hrep.snd ψ) =
      (BigFppfOver.toScheme B S hS).map (hrep.fst' ψ) := by
    rw [← Functor.map_comp, hrep.symmetry_snd hrep]
  rw [← he]
  exact MorphismProperty.RespectsIso.precomp (@IsFiniteLocallyFree.{u}) _ _ hs

/-- Let `V ⟶ Z` be a surjective étale chart of an algebraic space such that `V ×_Z V ⟶ V` is finite
locally free and every finite subset of `V` lies in an affine open subscheme. Then `Z` is a scheme.
-/
theorem isRepresentable_of_presheafSurjective_presheafEtale_of_isFiniteLocallyFree_relation
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hZ : IsAlgebraicSpace B S hS Z)
    {V : BigFppfOver B S hS} (ψ : yoneda.obj V ⟶ Z)
    (hsurj : (MorphismProperty.inverseImage (@Surjective.{u})
      (BigFppfOver.toScheme B S hS)).presheaf ψ)
    (hetale : (MorphismProperty.inverseImage (@Etale.{u})
      (BigFppfOver.toScheme B S hS)).presheaf ψ)
    (hflf : IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map
      ((relativelyRepresentable_of_isAlgebraicSpace B S hS hZ ψ).snd ψ)))
    (haffine : ∀ E : Set ((BigFppfOver.toScheme B S hS).obj V), E.Finite →
      ∃ O : ((BigFppfOver.toScheme B S hS).obj V).Opens, IsAffineOpen O ∧ E ⊆ O) :
    Z.IsRepresentable := by
  let hrep := relativelyRepresentable_of_isAlgebraicSpace B S hS hZ ψ
  let t : hrep.pullback ψ ⟶ V := hrep.fst' ψ
  let s : hrep.pullback ψ ⟶ V := hrep.snd ψ
  let H : BigFppfOver B S hS ⥤ Over S := Over.post (X := B.obj hS) B.inclusion
  have hR : IsPullback (yoneda.map t) (yoneda.map s) ψ ψ := hrep.isPullback' ψ
  obtain ⟨M, π, hsize, hflfπ, hsurjπ, hpbπ⟩ :=
    GroupoidScheme.exists_schemeQuotient_of_isFiniteLocallyFree_relation B S hS (H.map t) (H.map s)
      (isFiniteLocallyFree_map_fst'_self B S hS hrep hflf) hflf
      (isEquivalenceRelation_of_isPullback B S hS ψ t s hR) V.left.2 haffine
  have hM : B.Contains M.left := hsize.trans_lt V.left.2
  obtain ⟨m, d, -, hmono, hfd⟩ :=
    exists_mono_yoneda_of_isPullback B S hS hZ.isSheaf ψ t s hR
      (U' := Over.mk (⟨M.hom⟩ : B.obj hM ⟶ B.obj hS)) π
      (IsFiniteLocallyFree.flat π.left) (IsFiniteLocallyFree.locallyOfFinitePresentation π.left)
      hsurjπ hpbπ
  have hψ : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (yoneda.map m ≫ d) :=
    hfd ▸ isLocallySurjective_of_surjective_etale B S hS ψ hsurj hetale
  have := Presheaf.isLocallySurjective_of_isLocallySurjective (BigFppfOver.topology B S hS)
    (yoneda.map m) d
  have hd : IsIso d := CategoryTheory.Presheaf.isIso_of_mono_of_isLocallySurjective
    (BigFppfOver.topology B S hS)
    (isAlgebraicSpace_yoneda B S hS _).isSheaf hZ.isSheaf d
  exact Functor.IsRepresentable.mk' (asIso d)

/-! ### The dense schematic locus -/

/-- Let `φ : U ⟶ X` be a surjective étale chart of an algebraic space by an affine scheme, and let
`W` be an open subset of `|X|` such that the fibre of `φ` over every field-valued point in `W` is
finite locally free of rank `d`. The open subspace of `X` with points `W` is a scheme. -/
private theorem isRepresentable_openSubspaceOfPoints
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {U : BigFppfOver B S hS} (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U))
    (φ : yoneda.obj U ⟶ X)
    (hsurj : (MorphismProperty.inverseImage (@Surjective.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ)
    (hetale : (MorphismProperty.inverseImage (@Etale.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ)
    {W : Set (points B S hS X)} (hW : IsOpen W) (d : ℕ)
    (hrank : ∀ q : FieldValuedPoint B S hS X, q.class B S hS X ∈ W →
      IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map
        ((relativelyRepresentable_of_isAlgebraicSpace B S hS hX φ).snd
          (yonedaEquiv.symm q.value))) d) :
    (openSubspaceOfPoints B S hS X W).toFunctor.IsRepresentable := by
  have hZ := isOpenSubspace_openSubspaceOfPoints B S hS hX W hW
  obtain ⟨V, i, ψ, hi, hpb, hψsurj, hψetale⟩ :=
    exists_chart_openSubspaceOfPoints B S hS φ hsurj hetale W hW
  have hV : Scheme.IsSeparated ((BigFppfOver.toScheme B S hS).obj V) := by
    refine ⟨?_⟩
    rw [← terminal.comp_from ((BigFppfOver.toScheme B S hS).map i)]
    infer_instance
  refine isRepresentable_of_presheafSurjective_presheafEtale_of_isFiniteLocallyFree_relation
    B S hS hZ.1 ψ hψsurj hψetale
    (isFiniteLocallyFree_map_snd_self_of_isSeparated_scheme B S hS hZ.1 ψ hψetale hV d fun p ↦ ?_)
    fun E hE ↦ exists_affineOpen_containing_finite_of_isOpenImmersion_isAffine
      ((BigFppfOver.toScheme B S hS).map i) hE
  refine (property_map_snd_of_isPullback B S hS (IsFiniteLocallyFreeOfRank.property.{u} d)
    (relativelyRepresentable_of_isAlgebraicSpace B S hS hX φ)
    (relativelyRepresentable_of_isAlgebraicSpace B S hS hZ.1 ψ) hpb (yonedaEquiv.symm p.value)).2 ?_
  rw [yonedaEquiv_symm_naturality_right]
  refine hrank (FieldValuedPoint.map B S hS _ (openSubspaceOfPoints B S hS X W).ι p) ?_
  exact (range_pointsMap_ι_openSubspaceOfPoints B S hS W).le ⟨p.class B S hS _, rfl⟩

/-- Let `X` be an algebraic space with a surjective étale chart by an affine scheme whose fibres are
universally bounded. Then `X` has a dense open subspace that is a scheme (see [Stacks, Tag 03JI]).
-/
theorem exists_denseRange_isRepresentable_isOpenSubspace_of_boundedAffineChart
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {U : BigFppfOver B S hS} (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U))
    (φ : yoneda.obj U ⟶ X)
    (hsurj : (MorphismProperty.inverseImage (@Surjective.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ)
    (hetale : (MorphismProperty.inverseImage (@Etale.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ)
    (hbdd : HasUniversallyBoundedFibers B S hS U φ) :
    ∃ G : Subfunctor X, IsOpenSubspace B S hS G ∧ G.toFunctor.IsRepresentable ∧
      DenseRange (pointsMap B S hS G.toFunctor G.ι) := by
  refine exists_denseRange_isRepresentable_isOpenSubspace_of_isAlgebraicSpace B S hS hX
    fun G hG hGne ↦ ?_
  obtain ⟨Y, d, -, -, hYopen, hYdeg, hmeet, hmiss⟩ :=
    exists_max_degree_stratum_of_hasUniversallyBounded B S hS hX φ
      (isFlat_of_presheafEtale B S hS hetale)
      (isLocallyOfFinitePresentation_of_presheafEtale B S hS hetale)
      (isSeparated_of_scheme_isSeparated B S hS inferInstance φ)
      (isLocallyQuasiFinite_of_presheafEtale B S hS hetale) hbdd _ hGne
  have hW := (isOpen_range_pointsMap_of_isOpenImmersion B S hS G.ι hG.2).inter
    (isOpen_range_pointsMap_of_isOpenImmersion B S hS (Y d).ι (hYopen d).2)
  have hY (e : ℕ) (q : FieldValuedPoint B S hS X) :=
    (exists_comp_ι_eq_iff_class_mem B S hS hX (hYopen e) q).symm.trans (hYdeg e q)
  refine ⟨_, le_of_range_pointsMap_ι_subset B S hS hG ?_,
    isOpenSubspace_openSubspaceOfPoints B S hS hX _ hW,
    isRepresentable_openSubspaceOfPoints B S hS hX hU φ hsurj hetale hW d fun q hq ↦
      isFiniteLocallyFreeOfRank_map_snd_fieldMorphism_of_degree_eq B S hS hX φ d q
        ((hY d q).1 hq.2) fun h ↦
          Set.eq_empty_iff_forall_notMem.1 hmiss _ ⟨hq.1, (hY (d + 1) q).2 h⟩, ?_⟩
  · rw [range_pointsMap_ι_openSubspaceOfPoints]
    exact Set.inter_subset_left
  · rwa [range_pointsMap_ι_openSubspaceOfPoints]

end AlgebraicGeometry.Space

end
