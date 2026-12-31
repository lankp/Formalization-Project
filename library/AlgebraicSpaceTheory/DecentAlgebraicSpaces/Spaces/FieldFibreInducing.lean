/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FieldFibreInducing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiCompactMonomorphicPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreEmbedding
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.LargeFieldPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsInducingTransfer
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import SchemeTheory.ConstructionsOfSchemes.RelativeDifferentialStalk.PullbackMono
public import SchemeTheory.MorphismsOfSchemes.FieldPointPreimmersion
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf

/-!
# The points of the fiber over a quasi-compact monomorphic field-valued point

Let `f : X ⟶ Y` be a morphism of algebraic spaces and `Spec k ⟶ Y` a quasi-compact monomorphism that
represents a point `y`.  Then `|X_k|` is homeomorphic to the fiber of `|f|` over `y`.

## Main definitions

* `AlgebraicGeometry.Space.homeomorphSetFibre`: the homeomorphism (Stacks 0AC8).

## Main results

* `AlgebraicGeometry.Space.isInducing_pointsMap_fst_fieldFibre`,
  `AlgebraicGeometry.Space.isEmbedding_pointsMap_fst_fieldFibre`: the map `|X_k| → |X|` is inducing,
  and an embedding.

## Implementation notes

The point `y` has an étale neighborhood `V ⟶ Y` in which it has exactly one preimage; here
quasi-compactness is used.  Then `L = V ×_Y Spec k` is the spectrum of a field and `L ⟶ V` a
preimmersion.  For an étale atlas `U` of `X` the scheme `P = U ×_Y V` is étale over `X`, and
`P ×_V L ⟶ P` is a preimmersion.  So the topology of `|X_k|` is that of the quotient of
`|P ×_V L| ⊆ |P|`, and `|P| → |X|` is open.

## References

* [Stacks Project, Tag 03JV](https://stacks.math.columbia.edu/tag/03JV)
* [Stacks Project, Tag 0AC8](https://stacks.math.columbia.edu/tag/0AC8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A monomorphism from a reduced scheme with exactly one point is a preimmersion. -/
private theorem isPreimmersion_of_mono_of_subsingleton {L V : Scheme.{u}} (f : L ⟶ V) [Mono f]
    [IsReduced L] [Subsingleton L] [Nonempty L] : IsPreimmersion f := by
  obtain ⟨l⟩ := ‹Nonempty L›
  have : _root_.AlgebraicGeometry.IsClosedImmersion (L.fromSpecResidueField l) :=
    isClosed_singleton_iff_isClosedImmersion.1 (isClosed_discrete _)
  have : Surjective (L.fromSpecResidueField l) :=
    ⟨fun _ ↦ ⟨IsLocalRing.closedPoint _, Subsingleton.elim _ _⟩⟩
  have : IsIso (L.fromSpecResidueField l) := isIso_of_isClosedImmersion_of_surjective _
  have := isPreimmersion_of_mono_of_field (L.residueField l) (L.fromSpecResidueField l ≫ f)
  rw [← IsIso.inv_hom_id_assoc (L.fromSpecResidueField l) f]
  infer_instance

/-- Let `p : Spec k ⟶ Y` be a quasi-compact field-valued point of an algebraic space.  There is an
étale morphism `V ⟶ Y` from a scheme with exactly one point over the image of `p`. -/
private theorem exists_etale_chart_existsUnique {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (p : FieldValuedPoint B S hS Y)
    (hqc : IsQuasiCompact B S hS (fieldMorphism B S hS Y p)) :
    ∃ (V : BigFppfOver B S hS) (b : yoneda.obj V ⟶ Y),
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf b ∧
      ∃! v, pointsMap B S hS _ b v = p.class B S hS Y := by
  obtain ⟨V, b, hV, hb, v₀, hv₀⟩ :=
    exists_affine_etale_chart_at_point B S hS Y hY (p.class B S hS Y)
  have hfin : (setFibre B S hS b p).Finite :=
    finite_fibre_pointsMap_of_isQuasiCompact_fieldMorphism B S hS p hqc (have := hV; inferInstance)
      b hb
  have := (schemePointsHomeomorph B S hS V).isEmbedding.t0Space
  obtain ⟨v, hv, O, hO, hvO, hOF⟩ := exists_isOpen_inter_eq_singleton hfin ⟨v₀, hv₀⟩
  obtain ⟨W, i, hi, hr, -⟩ := exists_restrict_bigFppfOver V
    ⟨_, (schemePointsHomeomorph B S hS V).isOpenMap O hO⟩
  have hmem (w) : pointsMap B S hS _ (yoneda.map i) w ∈ O := by
    obtain ⟨o, ho, h⟩ := hr.subset (Set.mem_range_self (pointsToScheme B S hS W w))
    rw [← pointsToScheme_pointsMap_yoneda] at h
    exact injective_pointsToScheme B S hS V h ▸ ho
  obtain ⟨w, hw⟩ := exists_pointsMap_yonedaMap_eq_of_mem_range B S hS i v
    (hr.symm ▸ Set.mem_image_of_mem _ hvO)
  have : Mono (yoneda.map i) :=
    have : Mono i := (BigFppfOver.toScheme B S hS).mono_of_mono_map inferInstance
    inferInstance
  refine ⟨W, yoneda.map i ≫ b, etale_comp_of_scheme B S hS i b inferInstance hb, w, ?_, fun w' h ↦
    pointsMap_injective_of_mono B S hS (yoneda.map i) (hw.symm ▸ hOF.subset ⟨hmem w', ?_⟩)⟩
  · exact (pointsMap_comp_apply B S hS _ _ w).trans (hw ▸ hv)
  · exact (pointsMap_comp_apply B S hS _ _ w').symm.trans h

/-- The fiber product of an étale morphism `b : V ⟶ Y` and `g : T ⟶ Y`, for schemes `V` and `T`,
is a scheme étale over `T`. -/
private theorem exists_isPullback_yoneda_map_of_presheaf_etale
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {V T : BigFppfOver B S hS} {b : yoneda.obj V ⟶ Y}
    (hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b) (g : yoneda.obj T ⟶ Y) :
    ∃ (P : BigFppfOver B S hS) (fP : P ⟶ V) (u : P ⟶ T),
      IsPullback (yoneda.map fP) (yoneda.map u) b g ∧
        Etale ((BigFppfOver.toScheme B S hS).map u) :=
  ⟨hb.rep.pullback g, yoneda.preimage (hb.rep.fst g), hb.rep.snd g, by
    rw [yoneda.map_preimage]
    exact hb.rep.isPullback g, hb.property_snd g⟩

/-- Let `p : Spec k ⟶ Y` be a monomorphic field-valued point and `b : V ⟶ Y` étale with exactly
one point over the image of `p`.  Then `V ×_Y Spec k ⟶ V` is a preimmersion of schemes. -/
private theorem exists_isPullback_isPreimmersion {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (p : FieldValuedPoint B S hS Y) (hmono : Mono (fieldMorphism B S hS Y p))
    {V : BigFppfOver B S hS} {b : yoneda.obj V ⟶ Y}
    (hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (hv : ∃! v, pointsMap B S hS _ b v = p.class B S hS Y) :
    ∃ (L : BigFppfOver B S hS) (l : L ⟶ V) (s : L ⟶ p.siteObject),
      IsPullback (yoneda.map l) (yoneda.map s) b (fieldMorphism B S hS Y p) ∧
        IsPreimmersion ((BigFppfOver.toScheme B S hS).map l) := by
  obtain ⟨L, l, s, h, hs⟩ :=
    exists_isPullback_yoneda_map_of_presheaf_etale B S hS hb (fieldMorphism B S hS Y p)
  have hl : Mono (yoneda.map l) := (MorphismProperty.monomorphisms _).of_isPullback h.flip hmono
  have : Mono l := yoneda.mono_of_mono_map hl
  have hL (w) : pointsMap B S hS _ b (pointsMap B S hS _ (yoneda.map l) w) = p.class B S hS Y := by
    rw [← pointsMap_comp_apply, h.w, pointsMap_comp_apply, FieldValuedPoint.pointsMap_eq_class]
  have : Subsingleton ((BigFppfOver.toScheme B S hS).obj L) :=
    (pointsEquivScheme B S hS L).symm.subsingleton_congr.2 ⟨fun w w' ↦
      pointsMap_injective_of_mono B S hS (yoneda.map l) (hv.unique (hL w) (hL w'))⟩
  obtain ⟨v, hv, -⟩ := hv
  obtain ⟨w, -, -⟩ := exists_points_of_isPullback B S hS h v
    ((p.tautological B S hS).class B S hS _)
    (hv.trans (FieldValuedPoint.pointsMap_eq_class B S hS p _).symm)
  have : Nonempty ((BigFppfOver.toScheme B S hS).obj L) := ⟨pointsToScheme B S hS L w⟩
  have : IsReduced ((BigFppfOver.toScheme B S hS).obj p.siteObject) :=
    inferInstanceAs (IsReduced (Spec (.of p.carrier)))
  have := isReduced_of_etale ((BigFppfOver.toScheme B S hS).map s)
  exact ⟨L, l, s, h, isPreimmersion_of_mono_of_subsingleton _⟩

/-- **Stacks 0AC8**, the topology.  Let `f : X ⟶ Y` be a morphism of algebraic spaces and
`p : Spec k ⟶ Y` a quasi-compact monomorphism.  Then `|X_k| → |X|` is inducing. -/
@[stacks 0AC8 "the induced topology"]
theorem isInducing_pointsMap_fst_fieldFibre {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (p : FieldValuedPoint B S hS Y) (hmono : Mono (fieldMorphism B S hS Y p))
    (hqc : IsQuasiCompact B S hS (fieldMorphism B S hS Y p)) :
    Topology.IsInducing (pointsMap B S hS (fieldFibre B S hS f p)
      (pullback.fst f (fieldMorphism B S hS Y p))) := by
  obtain ⟨V, b, hb, hv⟩ := exists_etale_chart_existsUnique B S hS hY p hqc
  obtain ⟨L, l, s, hL, hl⟩ := exists_isPullback_isPreimmersion B S hS p hmono hb hv
  obtain ⟨U, a, haS, haE⟩ := hX.exists_atlas
  obtain ⟨P, r, u, hP, hu⟩ := exists_isPullback_yoneda_map_of_presheaf_etale B S hS hb (a ≫ f)
  have hA := (((IsPullback.of_hasPullback r l).map yoneda).flip.paste_horiz hL.flip).flip
  rw [hP.w, ← Category.assoc] at hA
  have hZ := IsPullback.of_hasPullback f (fieldMorphism B S hS Y p)
  have hZA := hA.of_bot' hZ
  have hpre : IsPreimmersion ((BigFppfOver.toScheme B S hS).map (pullback.fst r l)) :=
    MorphismProperty.of_isPullback (P := @IsPreimmersion)
      ((IsPullback.of_hasPullback r l).map (BigFppfOver.toScheme B S hS)).flip hl
  refine isInducing_pointsMap_of_exists_points B S hS hZA.w.symm
    (isOpenMap_pointsMap_of_presheafEtale B S hS _ (etale_comp_of_scheme B S hS u a hu haE))
    (isEmbedding_pointsMap_yoneda B S hS _ (Scheme.Hom.isEmbedding _)).isInducing (fun z ↦ ?_)
    fun z o h ↦ (exists_points_of_isPullback B S hS hZA o z h.symm).imp fun _ ↦ And.symm
  obtain ⟨x, hx⟩ := isSurjective_of_presheafSurjective B S hS a haS
    (pointsMap B S hS _ (pullback.fst f (fieldMorphism B S hS Y p)) z)
  obtain ⟨v, hv, -⟩ := hv
  obtain ⟨o, -, ho⟩ := exists_points_of_isPullback B S hS hP v x <| by
    rw [hv, pointsMap_comp_apply, hx, ← pointsMap_comp_apply, pullback.condition,
      pointsMap_comp_apply, FieldValuedPoint.pointsMap_eq_class]
  obtain ⟨w, -, hw⟩ := exists_points_of_isPullback B S hS hZA o z
    (by rw [pointsMap_comp_apply, ho, hx])
  exact ⟨w, hw⟩

/-- **Stacks 0AC8**, the embedding.  Let `f : X ⟶ Y` be a morphism of algebraic spaces and
`p : Spec k ⟶ Y` a quasi-compact monomorphism.  Then `|X_k| → |X|` is an embedding. -/
theorem isEmbedding_pointsMap_fst_fieldFibre {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (p : FieldValuedPoint B S hS Y) (hmono : Mono (fieldMorphism B S hS Y p))
    (hqc : IsQuasiCompact B S hS (fieldMorphism B S hS Y p)) :
    Topology.IsEmbedding (pointsMap B S hS (fieldFibre B S hS f p)
      (pullback.fst f (yonedaEquiv.symm p.value))) :=
  isEmbedding_pointsMap_fst_fieldFibre_of_isInducing B S hS f p hmono
    (isInducing_pointsMap_fst_fieldFibre B S hS hX hY f p hmono hqc)

/-- **Stacks 0AC8**.  Let `f : X ⟶ Y` be a morphism of algebraic spaces and `p : Spec k ⟶ Y` a
quasi-compact monomorphism that represents a point `y`.  The map `|X_k| → |X|` is a homeomorphism
onto the fiber of `|f|` over `y`. -/
@[stacks 0AC8 "homeomorphism onto the set-theoretic fibre"]
noncomputable def homeomorphSetFibre {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (p : FieldValuedPoint B S hS Y) (hmono : Mono (fieldMorphism B S hS Y p))
    (hqc : IsQuasiCompact B S hS (fieldMorphism B S hS Y p)) :
    points B S hS (fieldFibre B S hS f p) ≃ₜ setFibre B S hS f p :=
  (isEmbedding_pointsMap_fst_fieldFibre B S hS hX hY f p hmono hqc).toHomeomorph.trans
    (Homeomorph.setCongr (range_pointsMap_fst_fieldFibre B S hS f p))

end AlgebraicGeometry.Space

end
