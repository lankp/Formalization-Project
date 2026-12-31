/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClopenPartFinite.lean,
EtaleClopenPart.lean, EtaleClopenPartFiniteness.lean, EtaleClopenPartUniversallyClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClopenPartRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringAffineCharts

/-!
# The image of an étale morphism that is finite over the base

Let `k : P ⟶ V` be a separated morphism, locally of finite type, from an algebraic space to an
affine scheme, and `z : T ⟶ P` an étale morphism from a scheme that is finite over `V`.

## Main results

* `isClopen_range_pointsMap_of_isEtale_of_isFinite`: the image of `z` is open and closed.
* `isFinite_openSubspaceOfPoints_ι_comp`: the image of `z` is finite over `V`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 082H
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {V T : BigFppfOver B S hS}

/-- Let `k : P ⟶ V` be separated and `z : T ⟶ P`.  Then `T ×_P T` is represented by a closed
subscheme of `T ×_V T`. -/
private theorem exists_isPullback_yoneda_of_isSeparated {k : P ⟶ yoneda.obj V}
    (hk : IsSeparated B S hS k) (z : yoneda.obj T ⟶ P) (ζ : T ⟶ V) (hζ : z ≫ k = yoneda.map ζ) :
    ∃ (R : BigFppfOver B S hS) (ρ : R ⟶ pullback ζ ζ),
      _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map ρ) ∧
      IsPullback (yoneda.map (ρ ≫ pullback.fst ζ ζ)) (yoneda.map (ρ ≫ pullback.snd ζ ζ)) z z := by
  have sq := (IsPullback.of_hasPullback ζ ζ).map yoneda
  let g : yoneda.obj (pullback ζ ζ) ⟶ pullback k k :=
    pullback.lift (yoneda.map (pullback.fst ζ ζ) ≫ z) (yoneda.map (pullback.snd ζ ζ) ≫ z)
      (by rw [Category.assoc, Category.assoc, hζ, sq.w])
  have hw : hk.rep.fst g ≫ pullback.diagonal k = yoneda.map (hk.rep.snd g) ≫ g := hk.rep.w g
  have h₁ : hk.rep.fst g = yoneda.map (hk.rep.snd g ≫ pullback.fst ζ ζ) ≫ z := by
    have h := hw =≫ pullback.fst k k
    rwa [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc, pullback.lift_fst,
      ← Category.assoc, ← Functor.map_comp] at h
  have h₂ : hk.rep.fst g = yoneda.map (hk.rep.snd g ≫ pullback.snd ζ ζ) ≫ z := by
    have h := hw =≫ pullback.snd k k
    rwa [Category.assoc, pullback.diagonal_snd, Category.comp_id, Category.assoc, pullback.lift_snd,
      ← Category.assoc, ← Functor.map_comp] at h
  refine ⟨hk.rep.pullback g, hk.rep.snd g, hk.property_snd g, .of_isLimit' ⟨h₁.symm.trans h₂⟩ ?_⟩
  have hc (s : PullbackCone z z) : s.fst ≫ yoneda.map ζ = s.snd ≫ yoneda.map ζ := by
    rw [← hζ, ← Category.assoc, s.condition, Category.assoc]
  have hl (s : PullbackCone z z) :
      (s.fst ≫ z) ≫ pullback.diagonal k = sq.lift s.fst s.snd (hc s) ≫ g := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc,
        pullback.lift_fst, sq.lift_fst_assoc]
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, Category.assoc,
        pullback.lift_snd, sq.lift_snd_assoc, s.condition]
  refine PullbackCone.IsLimit.mk _ (fun s ↦ (hk.rep.isPullback g).lift _ _ (hl s)) (fun s ↦ ?_)
    (fun s ↦ ?_) fun s m hm₁ hm₂ ↦ (hk.rep.isPullback g).hom_ext ?_ (sq.hom_ext ?_ ?_)
  · rw [Functor.map_comp, IsPullback.lift_snd_assoc, sq.lift_fst]
  · rw [Functor.map_comp, IsPullback.lift_snd_assoc, sq.lift_snd]
  · rw [IsPullback.lift_fst, h₁, ← Category.assoc, hm₁]
  · rw [IsPullback.lift_snd, sq.lift_fst, Category.assoc, ← Functor.map_comp, hm₁]
  · rw [IsPullback.lift_snd, sq.lift_snd, Category.assoc, ← Functor.map_comp, hm₂]

/-- Let `k : P ⟶ V` be separated with `V` affine and `z : T ⟶ P` étale with `T` finite over `V`.
Then `T ×_P T` is an affine scheme, finite and locally free over `T` by both projections. -/
private theorem exists_affine_isFiniteLocallyFree_kernelPair
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] {k : P ⟶ yoneda.obj V}
    (hk : IsSeparated B S hS k) {z : yoneda.obj T ⟶ P} (hz : IsEtale B S hS z) {ζ : T ⟶ V}
    (hζ : z ≫ k = yoneda.map ζ)
    [_root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map ζ)] :
    ∃ (R : BigFppfOver B S hS) (s t : R ⟶ T), IsPullback (yoneda.map s) (yoneda.map t) z z ∧
      IsAffine ((BigFppfOver.toScheme B S hS).obj R) ∧
      DCAG.Morphisms.IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map s) ∧
      DCAG.Morphisms.IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map t) := by
  have := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  obtain ⟨R, ρ, _, hR⟩ := exists_isPullback_yoneda_of_isSeparated B S hS hk z ζ hζ
  have sq := (IsPullback.of_hasPullback ζ ζ).map (BigFppfOver.toScheme B S hS)
  have hzE := presheaf_etale_of_isEtale B S hS hz
  have key (a : pullback ζ ζ ⟶ T)
      (ha : _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map a))
      (hE : (MorphismProperty.inverseImage (@Etale.{u})
        (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map (ρ ≫ a))) :
      DCAG.Morphisms.IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map (ρ ≫ a)) := by
    have : Etale ((BigFppfOver.toScheme B S hS).map (ρ ≫ a)) :=
      (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _).mp hE
    have : _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map (ρ ≫ a)) := by
      rw [Functor.map_comp]
      infer_instance
    exact isFiniteLocallyFree_of_etale_of_isFinite _
  have h₁ := MorphismProperty.of_isPullback (P := @_root_.AlgebraicGeometry.IsFinite) sq.flip ‹_›
  have h₂ := MorphismProperty.of_isPullback (P := @_root_.AlgebraicGeometry.IsFinite) sq ‹_›
  have hs := key _ h₁ (presheaf_of_isPullback B S hS hR.flip hzE)
  refine ⟨R, _, _, hR, ?_, hs, key _ h₂ (presheaf_of_isPullback B S hS hR hzE)⟩
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj T) :=
    isAffine_of_isAffineHom ((BigFppfOver.toScheme B S hS).map ζ)
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (pullback ζ ζ)) :=
    isAffine_of_isAffineHom ((BigFppfOver.toScheme B S hS).map (pullback.fst ζ ζ))
  exact isAffine_of_isAffineHom ((BigFppfOver.toScheme B S hS).map ρ)

/-- Let `k : P ⟶ V` be separated and `z : T ⟶ P` étale with `T` finite over `V`.  Then the image of
`z` is open and closed. -/
theorem isClopen_range_pointsMap_of_isEtale_of_isFinite (hP : IsAlgebraicSpace B S hS P)
    {k : P ⟶ yoneda.obj V} (hk : IsSeparated B S hS k) {z : yoneda.obj T ⟶ P}
    (hz : IsEtale B S hS z) (ζ : T ⟶ V) (hζ : z ≫ k = yoneda.map ζ)
    [_root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map ζ)] :
    _root_.IsClopen (Set.range (pointsMap B S hS (yoneda.obj T) z)) := by
  have hT := isAlgebraicSpace_yoneda B S hS T
  have hV := isAlgebraicSpace_yoneda B S hS V
  refine ⟨isClosed_range_of_comp_of_isSeparated B S hS hT hP hV z k ?_ hk,
    isOpen_range_pointsMap_of_isEtale B S hS z hT hP hz⟩
  rw [hζ]
  exact universallyClosed_of_isFinite B S hS hT hV (isFinite_of_presheaf_isFinite _
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ ζ).mpr ‹_›))

/-- A morphism `f : X ⟶ V` to a scheme that is isomorphic to a finite morphism of schemes is
finite. -/
private theorem isFinite_of_iso_yoneda {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ yoneda.obj V)
    (e : X ≅ yoneda.obj T) (j : T ⟶ V) (he : e.hom ≫ yoneda.map j = f)
    (hj : _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map j)) :
    IsFinite B S hS f := by
  refine isFinite_of_presheaf_isFinite _ ?_
  rw [← he]
  exact MorphismProperty.RespectsIso.precomp _ e.hom _
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ j).mpr hj)

/-- Let `W` be an open subspace of `P` that is represented by a scheme `V₀`, and `k : P ⟶ V` a
morphism to a scheme that is locally of finite type.  Then `V₀ ⟶ V` is locally of finite type. -/
private theorem locallyOfFiniteType_of_iso_yoneda (hP : IsAlgebraicSpace B S hS P)
    {k : P ⟶ yoneda.obj V} (hft : IsLocallyOfFiniteType B S hS k) {W : Subfunctor P}
    (hW : IsOpenSubspace B S hS W) (e : W.toFunctor ≅ yoneda.obj T) (j : T ⟶ V)
    (hj : yoneda.map j = e.inv ≫ W.ι ≫ k) :
    LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map j) := by
  have hV := isAlgebraicSpace_yoneda B S hS V
  have h : IsLocallyOfFiniteType B S hS (yoneda.map j) := by
    rw [hj]
    exact isLocallyOfFiniteType_comp' B S hS _ _ hW.1 hV
      (isLocallyOfFiniteType_of_isEtale' B S hS _ (isEtale_of_isIso B S hS e.inv))
      (isLocallyOfFiniteType_comp' B S hS _ k hP hV
        (isLocallyOfFiniteType_of_isEtale' B S hS _ (isEtale_ι_of_isOpenSubspace hW)) hft)
  exact h T V (𝟙 _) (𝟙 _) j (presheaf_etale_id B S hS T) (presheaf_etale_id B S hS V) (by simp)

/-- Let `k : P ⟶ V` be separated and locally of finite type with `V` affine, and `z : T ⟶ P` étale
with `T` finite over `V`.  Then the image of `z` is finite over `V`. -/
theorem isFinite_openSubspaceOfPoints_ι_comp (hP : IsAlgebraicSpace B S hS P)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] {k : P ⟶ yoneda.obj V}
    (hk : IsSeparated B S hS k) (hft : IsLocallyOfFiniteType B S hS k) {z : yoneda.obj T ⟶ P}
    (hz : IsEtale B S hS z) (ζ : T ⟶ V) (hζ : z ≫ k = yoneda.map ζ)
    [_root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map ζ)] :
    IsFinite B S hS ((openSubspaceOfPoints B S hS P
      (Set.range (pointsMap B S hS (yoneda.obj T) z))).ι ≫ k) := by
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj T) :=
    isAffine_of_isAffineHom ((BigFppfOver.toScheme B S hS).map ζ)
  have hopen := (isClopen_range_pointsMap_of_isEtale_of_isFinite B S hS hP hk hz ζ hζ).2
  obtain ⟨R, s, t, sq, hR, hs, ht⟩ := exists_affine_isFiniteLocallyFree_kernelPair B S hS hk hz hζ
  set W := openSubspaceOfPoints B S hS P (Set.range (pointsMap B S hS (yoneda.obj T) z))
  have hl : Subfunctor.lift z (range_le_openSubspaceOfPoints_range_pointsMap z) ≫ W.ι = z :=
    Subfunctor.lift_ι _ _
  obtain ⟨V₀, π, e, _, hπ⟩ := exists_iso_yoneda_lift_openSubspaceOfPoints_range B S hS hP z hz hopen
    ⟨R, s, t, IsPullback.of_comp_mono' W.ι (by rwa [hl]), hR, hs, ht⟩
  let j : V₀ ⟶ V := yoneda.preimage (e.inv ≫ W.ι ≫ k)
  have hj : yoneda.map j = e.inv ≫ W.ι ≫ k := yoneda.map_preimage _
  refine isFinite_of_iso_yoneda B S hS _ e j (by rw [hj, Iso.hom_inv_id_assoc]) ?_
  have : Surjective ((BigFppfOver.toScheme B S hS).map π) := by
    refine (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS (@Surjective.{u}) π).mp ?_
    rw [← hπ]
    exact MorphismProperty.RespectsIso.postcomp _ e.hom _
      (isOpenSubspace_etale_surjective_lift_openSubspaceOfPoints_range_yoneda B S hS hP T z
        (presheaf_etale_of_isEtale B S hS hz)).2.2.2
  have : _root_.AlgebraicGeometry.UniversallyClosed ((BigFppfOver.toScheme B S hS).map π ≫
      (BigFppfOver.toScheme B S hS).map j) := by
    have h : π ≫ j = ζ := yoneda.map_injective (by
      rw [Functor.map_comp, ← hπ, hj, Category.assoc, Iso.hom_inv_id_assoc]
      exact (Category.assoc _ _ _).symm.trans ((hl =≫ k).trans hζ))
    rw [← Functor.map_comp, h]; infer_instance
  have : _root_.AlgebraicGeometry.UniversallyClosed ((BigFppfOver.toScheme B S hS).map j) :=
    .of_comp_surjective ((BigFppfOver.toScheme B S hS).map π) _
  have := locallyOfFiniteType_of_iso_yoneda B S hS hP hft
    (isOpenSubspace_openSubspaceOfPoints B S hS hP _ hopen) e j hj
  exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨{}, inferInstance⟩

end AlgebraicGeometry.Space
