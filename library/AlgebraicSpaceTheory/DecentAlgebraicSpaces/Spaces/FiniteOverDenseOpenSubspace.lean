/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteOverDenseOpenSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.CodimensionZeroCriterion
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalMorphism.SchematicLocus
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericallyFinite
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FiniteProperQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticDensity.OpenSubspaceCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedAffineBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.QuasiSeparatedDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringBaseChange
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.FiniteOverDenseOpen

/-!
# Finiteness over a dense open subspace of the target

Let `f : X ⟶ Y` be a morphism of algebraic spaces, locally of finite type, with `Y` decent.  Let
the sets `X⁰` and `Y⁰` of points of codimension zero be finite and `f⁻¹(Y⁰) = X⁰`.  If `f` is
quasi-compact or separated, then `f` is finite over a dense open subspace of `Y`.

## Main results

* `AlgebraicGeometry.Space.exists_quasiCompact_openSubspace_covering_finite`: finitely many points
  lie in a quasi-compact open subspace.
* `AlgebraicGeometry.Space.exists_isDenseOpenSubspace_isFinite_pullback_snd`: the statement above
  (Stacks 0BBC).

## Implementation notes

It is enough to find for each `y ∈ Y⁰` an open neighborhood over which `f` is finite.  Since `y`
lies in the schematic locus of `Y`, the space `Y` may be replaced by an affine scheme `V` with
finitely many generic points.

* Let `X` be quasi-compact, `U ⟶ X` an affine atlas and `R = U ×_X U`.  Then `U` and `R` have
  finitely many generic points, which are the points over the generic points of `V`.  Since `R` is
  separated, `U ⟶ V` and `R ⟶ V` are finite over a dense open of `V` (Stacks 0BAI), and so is `X ⟶
  V`.
* Let `X` be separated over `V`.  A quasi-compact open `X' ⊆ X` with `X⁰ ⊆ X'` is finite over a
  neighborhood of `y`, and there it is closed in `X` and dense.

## References

* [Stacks Project, Tag 0BBC](https://stacks.math.columbia.edu/tag/0BBC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Fibers of a self-product -/

/-- Let `k : U ⟶ V` be quasi-compact, quasi-separated and locally of finite type, and `R ⟶ U ×_V
U` a monomorphism.  If `k` is finite over an affine open neighborhood of a generic point `v` of
`V`, then `R` has finitely many points over `v`. -/
private theorem finite_preimage_of_mono_selfPullback {R P U V : Scheme.{u}}
    {k : U ⟶ V} [LocallyOfFiniteType k] [QuasiCompact k] [QuasiSeparated k] {p q : P ⟶ U}
    (sq : IsPullback p q k k) (d : R ⟶ P) [Mono d] {v : V} (hv : v ∈ genericPoints V)
    (O : V.affineOpens) (hO : v ∈ O.1) [_root_.AlgebraicGeometry.IsFinite (k ∣_ O.1)] :
    ((d ≫ q ≫ k) ⁻¹' {v}).Finite := by
  have : LocallyOfFiniteType q := MorphismProperty.of_isPullback sq ‹_›
  have : QuasiCompact q := MorphismProperty.of_isPullback sq ‹_›
  have : QuasiSeparated q := MorphismProperty.of_isPullback sq ‹_›
  have : _root_.AlgebraicGeometry.IsFinite (q ∣_ k ⁻¹ᵁ O.1) := by
    have h := (isPullback_morphismRestrict q (k ⁻¹ᵁ O.1)).flip.paste_horiz sq
    rw [← morphismRestrict_ι] at h
    have hk := (isPullback_morphismRestrict k O.1).flip
    rw [← hk.lift_fst _ _ (h.w.trans (Category.assoc _ _ _).symm)] at h
    exact MorphismProperty.of_isPullback (P := @_root_.AlgebraicGeometry.IsFinite.{u})
      (.of_right h (hk.lift_snd _ _ _) hk) ‹_›
  have h : ((q ≫ k) ⁻¹' {v}).Finite :=
    (AlgebraicGeometry.finite_preimage_singleton_iff_exists_affine_open_isFinite_restrict
      (q ≫ k) v hv).2 ⟨O, hO, morphismRestrict_comp q k O.1 ▸
        MorphismProperty.comp_mem @_root_.AlgebraicGeometry.IsFinite.{u} _ _ this ‹_›⟩
  exact (h.preimage d.injective.injOn).subset fun r hr ↦ hr

/-- Let `k : U ⟶ V` be quasi-compact, quasi-separated and locally of finite type.  If the points
over the generic points of `V` are generic, then `k` is finite over an affine open neighborhood of
each generic point of `V`. -/
private theorem exists_affineOpens_isFinite_restrict_of_preimage_subset {U V : Scheme.{u}}
    (k : U ⟶ V) [LocallyOfFiniteType k] [QuasiCompact k] [QuasiSeparated k]
    (h : k ⁻¹' genericPoints V ⊆ genericPoints U) {v : V} (hv : v ∈ genericPoints V) :
    ∃ O : V.affineOpens, v ∈ O.1 ∧ _root_.AlgebraicGeometry.IsFinite (k ∣_ O.1) := by
  have hqf := ((AlgebraicGeometry.quasiFiniteAt_over_genericPoint_tfae k v hv).out 1 2).1
    ((Set.preimage_mono (Set.singleton_subset_iff.2 hv)).trans h)
  exact (AlgebraicGeometry.finite_preimage_singleton_iff_exists_affine_open_isFinite_restrict
    k v hv).1 ((AlgebraicGeometry.finite_setOf_mapsTo_and_quasiFiniteAt k v).subset
      fun x hx ↦ ⟨hx, hqf x hx⟩)

/-- If a scheme has finitely many generic points, then a dense open contains them. -/
private theorem mem_of_dense_of_finite_genericPoints {X : Scheme.{u}}
    (hX : (genericPoints X).Finite) {U : X.Opens} (hU : Dense (U : Set X))
    {x : X} (hx : x ∈ genericPoints X) : x ∈ U := by
  have := hX.to_subtype
  have : Finite (irreducibleComponents X) := .of_equiv _ genericPoints.equiv
  exact Space.mem_of_mem_genericPoints_of_dense U.isOpen hU (Set.toFinite _) hx

end AlgebraicGeometry

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] pointTopology

/-! ### Points of codimension zero -/

/-- Finitely many points of an algebraic space lie in a quasi-compact open subspace. -/
theorem exists_quasiCompact_openSubspace_covering_finite
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)
    (A : Set (points B S hS X)) (hA : A.Finite) :
    ∃ U : Subfunctor X,
      IsOpenSubspace B S hS U ∧
      IsQuasiCompactSpace B S hS U.toFunctor ∧
      A ⊆ Set.range (pointsMap B S hS U.toFunctor U.ι) := by
  choose N hN using fun x : points B S hS X ↦
    (hasBasis_nhds_isOpen_isCompact B S hS X hX x).ex_mem
  obtain ⟨U, hU, hr⟩ := exists_isOpenSubspace_range_pointsMap_eq B S hS hX (⋃ x ∈ A, N x)
    (isOpen_biUnion fun x _ ↦ (hN x).1)
  have : Mono U.ι := mono_of_presheaf_isOpenImmersion hU.2
  refine ⟨U, hU, (isQuasiCompactSpace_iff_compactSpace_points B S hS _ hU.1).2 ⟨?_⟩,
    hr ▸ fun x hx ↦ Set.mem_biUnion hx (hN x).2.2⟩
  rw [(Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_pointsMap B S hS U.ι)
    (pointsMap_injective_of_mono B S hS U.ι) (isOpenMap_pointsMap_of_isOpenImmersion B S hS U.ι
      hU.2)).isInducing.isCompact_iff, Set.image_univ, hr]
  exact hA.isCompact_biUnion fun x _ ↦ (hN x).2.1

/-- Let `Y` be a decent algebraic space with finitely many points of codimension zero.  Every such
point lies in an open subspace that is an affine scheme. -/
private theorem exists_affine_isOpenImmersion_of_localRingDimension_eq_zero
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    (hdecent : IsDecentSpace B S hS Y)
    (hfin : {y : points B S hS Y | localRingDimension B S hS y = 0}.Finite)
    {y : points B S hS Y} (hy : localRingDimension B S hS y = 0) :
    ∃ (V : BigFppfOver B S hS) (j : yoneda.obj V ⟶ Y) (q : points B S hS (yoneda.obj V)),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧ IsOpenImmersion B S hS j ∧
        pointsMap B S hS _ j q = y := by
  have : T0Space (points B S hS Y) := t0Space_points_of_isDecentSpace B S hS hY hdecent
  have : QuasiSober (points B S hS Y) := quasiSober_points_of_isDecentSpace B S hS hY hdecent
  have hgen (x) := mem_genericPoints_iff_localRingDimension_eq_zero B S hS hY hdecent x
  have : Finite (genericPoints (points B S hS Y)) :=
    (hfin.subset fun x hx ↦ (hgen x).1 hx).to_subtype
  have : Finite (irreducibleComponents (points B S hS Y)) := .of_equiv _ genericPoints.equiv
  let c := schematicGenericChart B S hS hY
    (exists_denseRange_isRepresentable_isOpenSubspace_of_isDecentSpace B S hS hY hdecent)
    (Set.toFinite _) y ((hgen y).2 hy)
  obtain ⟨_, ⟨A, hA, rfl⟩, hz, -⟩ :=
    ((BigFppfOver.toScheme B S hS).obj c.U).isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (pointsToScheme B S hS c.U c.point.class)) isOpen_univ
  obtain ⟨V, i, hi, hr, hV⟩ := BigFppfOver.exists_affineOpen_restrict B S hS c.U ⟨A, hA⟩
  obtain ⟨q, hq⟩ := exists_pointsMap_yonedaMap_eq_of_mem_range B S hS i c.point.class (hr.symm ▸ hz)
  exact ⟨V, yoneda.map i ≫ c.immersion, q, hV, isOpenImmersion_comp B S hS _ _
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
      (P := @_root_.AlgebraicGeometry.IsOpenImmersion.{u}) i).2 hi) c.isOpen,
    by rw [pointsMap_comp_apply, hq, c.mapsTo]⟩

/-- If `Y` has finitely many points of codimension zero, then a scheme that is an open subspace of
`Y` has finitely many generic points. -/
private theorem finite_genericPoints_of_isOpenImmersion {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y)
    (hfin : {y : points B S hS Y | localRingDimension B S hS y = 0}.Finite)
    {V : BigFppfOver B S hS} {j : yoneda.obj V ⟶ Y} (hj : IsOpenImmersion B S hS j) :
    (genericPoints ((BigFppfOver.toScheme B S hS).obj V)).Finite := by
  have : Mono j := mono_of_presheaf_isOpenImmersion hj
  refine ((hfin.preimage (pointsMap_injective_of_mono B S hS j).injOn).image
    (pointsToScheme B S hS V)).subset fun z hz ↦ ?_
  obtain ⟨p, rfl⟩ := surjective_pointsToScheme B S hS V z
  exact ⟨p, (localRingDimension_pointsMap_eq_zero_iff B S hS hY
    (presheaf_etale_of_isOpenImmersion B S hS hj) p).2 hz, rfl⟩

/-! ### Finiteness over an affine scheme -/

section Affine

variable {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hZ : IsAlgebraicSpace B S hS Z)
  {V : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
  (hV : (genericPoints ((BigFppfOver.toScheme B S hS).obj V)).Finite) {f : Z ⟶ yoneda.obj V}
  (hf : IsLocallyOfFiniteType B S hS f)
  (hgen : ∀ z, localRingDimension B S hS z = 0 ↔
    pointsToScheme B S hS V (pointsMap B S hS _ f z) ∈
      genericPoints ((BigFppfOver.toScheme B S hS).obj V))

omit [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] in
include hZ hgen in
/-- Let the points of codimension zero of `Z` be the points over the generic points of `V`.  Then
the same holds for each scheme that is étale over `Z`. -/
private theorem preimage_genericPoints_eq_of_etale {A : BigFppfOver B S hS} {a : yoneda.obj A ⟶ Z}
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a) {m : A ⟶ V} (hm : yoneda.map m = a ≫ f) :
    (BigFppfOver.toScheme B S hS).map m ⁻¹' genericPoints ((BigFppfOver.toScheme B S hS).obj V) =
      genericPoints ((BigFppfOver.toScheme B S hS).obj A) := by
  ext z
  obtain ⟨p, rfl⟩ := surjective_pointsToScheme B S hS A z
  rw [← localRingDimension_pointsMap_eq_zero_iff B S hS hZ ha, hgen, ← pointsMap_comp_apply, ← hm,
    pointsToScheme_pointsMap_yoneda, Set.mem_preimage]

omit [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] in
include hV in
/-- Let `U ⟶ Z ⟶ V` be morphisms with composite `k` and `R = U ×_Z U`, where `U` and `V` are
schemes.  If `V` has finitely many generic points and the points of `U` and of `R` over these are
the generic points, then `R` has finitely many generic points. -/
private theorem finite_genericPoints_kernelPair {R U : BigFppfOver B S hS} {s t : R ⟶ U}
    {g : yoneda.obj U ⟶ Z} (hR : IsPullback (yoneda.map s) (yoneda.map t) g g) {k : U ⟶ V}
    (hst : s ≫ k = t ≫ k) [LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map k)]
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map k)]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map k)]
    (hU : (BigFppfOver.toScheme B S hS).map k ⁻¹'
      genericPoints ((BigFppfOver.toScheme B S hS).obj V) ⊆
        genericPoints ((BigFppfOver.toScheme B S hS).obj U))
    (hgR : (BigFppfOver.toScheme B S hS).map (t ≫ k) ⁻¹'
      genericPoints ((BigFppfOver.toScheme B S hS).obj V) =
        genericPoints ((BigFppfOver.toScheme B S hS).obj R)) :
    (genericPoints ((BigFppfOver.toScheme B S hS).obj R)).Finite := by
  have : Mono (pullback.lift s t hst) := ⟨fun m n h ↦ by
    have h₁ := h =≫ pullback.fst k k
    have h₂ := h =≫ pullback.snd k k
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
    exact yoneda.map_injective (hR.hom_ext (by rw [← Functor.map_comp, h₁, Functor.map_comp])
      (by rw [← Functor.map_comp, h₂, Functor.map_comp]))⟩
  rw [← hgR]
  refine hV.preimage' fun η hη ↦ ?_
  obtain ⟨O, hO, _⟩ := exists_affineOpens_isFinite_restrict_of_preimage_subset _ hU hη
  have h := finite_preimage_of_mono_selfPullback
    ((IsPullback.of_hasPullback k k).map (BigFppfOver.toScheme B S hS))
    ((BigFppfOver.toScheme B S hS).map (pullback.lift s t hst)) hη O hO
  rwa [← Functor.map_comp, ← Functor.map_comp, pullback.lift_snd_assoc] at h

include hZ hV hf hgen in
/-- Let `V` be an affine scheme with finitely many generic points and `f : Z ⟶ V` locally of
finite type with `Z` quasi-compact.  Let the points of codimension zero of `Z` be the points over
the generic points of `V`. Then `f` is finite over an affine open neighborhood of each generic
point of `V`. -/
private theorem exists_affineOpens_isFinite_of_isQuasiCompactSpace
    (hqc : IsQuasiCompactSpace B S hS Z) {v : (BigFppfOver.toScheme B S hS).obj V}
    (hv : v ∈ genericPoints ((BigFppfOver.toScheme B S hS).obj V)) :
    ∃ O : ((BigFppfOver.toScheme B S hS).obj V).affineOpens, v ∈ O.1 ∧
      IsFinite B S hS (pullback.snd f (yoneda.map (openSiteObjectHom B S hS V O.1))) := by
  let T := BigFppfOver.toScheme B S hS
  obtain ⟨U, g, hU, hs, he⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS _ hZ).1 hqc
  have hRsep := isSeparated_scheme_pullback B S hS Z hZ U inferInstance g he
  rw [isEtale_iff_presheaf_of_yoneda] at he
  obtain ⟨k, hk⟩ := yoneda.map_surjective (g ≫ f)
  let t := he.1.snd g
  have hR : IsPullback (yoneda.map (he.1.fst' g)) (yoneda.map t) g g := he.1.isPullback' g
  have : LocallyOfFiniteType (T.map k) :=
    hf U V g (𝟙 _) k he (presheaf_etale_id B S hS V) (by rw [Category.comp_id, hk])
  have : Etale (T.map t) := he.2 g _ t hR
  have : LocallyOfFiniteType (T.map (t ≫ k)) := T.map_comp t k ▸ inferInstance
  have hgU := preimage_genericPoints_eq_of_etale B S hS hZ hgen he hk
  have hgR := preimage_genericPoints_eq_of_etale B S hS hZ hgen
    (etale_comp_of_scheme B S hS t g ‹_› he) (m := t ≫ k)
    (by rw [Functor.map_comp, hk, Category.assoc])
  have hRfin := finite_genericPoints_kernelPair B S hS hV hR (yoneda.map_injective (by
    rw [Functor.map_comp, Functor.map_comp, hk, hR.w_assoc])) hgU.subset hgR
  obtain ⟨D, hD, hDfin⟩ := AlgebraicGeometry.exists_dense_open_isFinite (T.map (t ≫ k)) hRfin hV hgR
    (.inr inferInstance)
  obtain ⟨O₁, hv₁, h₁⟩ :=
    exists_affineOpens_isFinite_restrict_of_preimage_subset (T.map k) hgU.subset hv
  obtain ⟨O, hO, hvO, hOD⟩ := exists_isAffineOpen_mem_and_subset (U := D ⊓ O₁.1)
    ⟨mem_of_dense_of_finite_genericPoints hV hD hv, hv₁⟩
  have : IsAffine (T.obj (openSiteObject B S hS V O)) := hO
  exact ⟨⟨O, hO⟩, hvO, isFinite_pullback_snd_of_atlas B S hS hZ hs he hf hR hk
    (isFinite_map_pullback_snd_opensSiteObjectInclusion B S hS k O
      (AlgebraicGeometry.isFinite_morphismRestrict_of_le _ (hOD.trans inf_le_right) h₁))
    (isFinite_map_pullback_snd_opensSiteObjectInclusion B S hS (t ≫ k) O
      (AlgebraicGeometry.isFinite_morphismRestrict_of_le _ (hOD.trans inf_le_left) hDfin))⟩

end Affine

/-- Let `p : P ⟶ V` be separated and `j : A ⟶ P` an open immersion whose image contains the points
of codimension zero of `P`.  If `j ≫ p` is finite, then `p` is finite. -/
private theorem isFinite_of_isOpenImmersion_comp {A P V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hA : IsAlgebraicSpace B S hS A) (hP : IsAlgebraicSpace B S hS P)
    (hV : IsAlgebraicSpace B S hS V) {j : A ⟶ P} (hj : IsOpenImmersion B S hS j) {p : P ⟶ V}
    (hp : IsSeparated B S hS p) (hjp : IsFinite B S hS (j ≫ p))
    (hzero : {x : points B S hS P | localRingDimension B S hS x = 0} ⊆
      Set.range (pointsMap B S hS A j)) : IsFinite B S hS p := by
  have hclosed := isClosed_range_of_comp_of_isSeparated B S hS hA hP hV j p
    ((isFinite_iff_isAffineHom_and_isProper B S hS hA hV _).1 hjp).2.2.2 hp
  have hsurj : Function.Surjective (pointsMap B S hS A j) := Set.range_eq_univ.1
    (hclosed.closure_eq ▸ ((codimensionZeroPoints_dense B S hS hP).mono hzero).closure_eq)
  have : IsIso j := isIso_of_presheaf_isOpenImmersion_of_presheafSurjective B S hS _ hj
    (presheafSurjective_of_isSurjective B S hS _ hj.rep hsurj)
  exact isFinite_of_isPullback B S hS (.of_horiz_isIso ⟨by simp⟩ :
    IsPullback (inv j) p (j ≫ p) (𝟙 _)) hjp

section Affine

variable {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hZ : IsAlgebraicSpace B S hS Z)
  {V : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
  (hV : (genericPoints ((BigFppfOver.toScheme B S hS).obj V)).Finite) {f : Z ⟶ yoneda.obj V}
  (hf : IsLocallyOfFiniteType B S hS f)
  (hgen : ∀ z, localRingDimension B S hS z = 0 ↔
    pointsToScheme B S hS V (pointsMap B S hS _ f z) ∈
      genericPoints ((BigFppfOver.toScheme B S hS).obj V))

include hZ hV hf hgen in
/-- Let `V` be an affine scheme with finitely many generic points and `f : Z ⟶ V` separated and
locally of finite type.  Let `Z` have finitely many points of codimension zero, and let these be
the points over the generic points of `V`.  Then `f` is finite over an affine open neighborhood of
each generic point of `V`. -/
private theorem exists_affineOpens_isFinite_of_isSeparated (hsep : IsSeparated B S hS f)
    (hfin : {z : points B S hS Z | localRingDimension B S hS z = 0}.Finite)
    {v : (BigFppfOver.toScheme B S hS).obj V}
    (hv : v ∈ genericPoints ((BigFppfOver.toScheme B S hS).obj V)) :
    ∃ O : ((BigFppfOver.toScheme B S hS).obj V).affineOpens, v ∈ O.1 ∧
      IsFinite B S hS (pullback.snd f (yoneda.map (openSiteObjectHom B S hS V O.1))) := by
  obtain ⟨U, hU, hUqc, hzero⟩ := exists_quasiCompact_openSubspace_covering_finite B S hS hZ _ hfin
  have hUe := isEtale_of_isOpenImmersion B S hS hU.2
  have hYV := isAlgebraicSpace_yoneda B S hS V
  obtain ⟨O, hvO, hO⟩ := exists_affineOpens_isFinite_of_isQuasiCompactSpace B S hS hU.1 hV
    (isLocallyOfFiniteType_comp B S hS hU.1 hZ hYV U.ι f
      (isLocallyOfFiniteType_of_isEtale B S hS hZ hUe) hf)
    (fun z ↦ by rw [← localRingDimension_pointsMap_of_etale B S hS hU.1 hZ U.ι hUe, hgen,
      pointsMap_comp_apply]) hUqc hv
  refine ⟨O, hvO, ?_⟩
  let i := yoneda.map (openSiteObjectHom B S hS V O.1)
  have hW := isAlgebraicSpace_yoneda B S hS (openSiteObject B S hS V O.1)
  have hP := isAlgebraicSpace_pullback B S hS f i hZ hW hYV
  have sq := IsPullback.of_hasPullback U.ι (pullback.fst f i)
  have := inverseImage_isStableUnderBaseChange B S hS (P := @Etale.{u}) inferInstance
  have hfst : IsEtale B S hS (pullback.fst f i) := isEtale_of_presheaf_etale B S hS
    ((MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback f i).flip ((presheaf_yoneda_map_etale_iff B S hS _).2
        (etale_map_opensSiteObjectInclusion B S hS O.1)))
  refine isFinite_of_isOpenImmersion_comp B S hS
    (isAlgebraicSpace_pullback B S hS _ _ hU.1 hP hZ) hP hW
    ((MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback sq hU.2)
    (isSeparated_pullback B S hS f i hsep) (isFinite_of_isPullback_of_isPullback B S hS
      (sq.paste_vert (.of_hasPullback f i)) (.of_hasPullback (U.ι ≫ f) i) hO) fun x hx ↦ ?_
  obtain ⟨w, hw⟩ := hzero ((localRingDimension_pointsMap_of_etale B S hS hP hZ _ hfst x).trans hx)
  obtain ⟨z, -, hz⟩ := exists_points_of_isPullback B S hS sq w x hw
  exact ⟨z, hz⟩

end Affine

/-! ### Finiteness over a dense open subspace -/

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `V ⊆ Y` be an open subspace whose points are those of the open subspaces `U i ⊆ Y`.  If `f`
is finite over each `U i`, then `f` is finite over `V`. -/
private theorem isFinite_pullback_snd_of_iUnion (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) {I : Type u} {U : I → Subfunctor Y}
    (hU : ∀ i, IsOpenSubspace B S hS (U i)) (hfin : ∀ i, IsFinite B S hS (pullback.snd f (U i).ι))
    {V : Subfunctor Y} (hV : IsOpenSubspace B S hS V)
    (hr : Set.range (pointsMap B S hS _ V.ι) = ⋃ i, Set.range (pointsMap B S hS _ (U i).ι)) :
    IsFinite B S hS (pullback.snd f V.ι) := by
  have hT (i) : IsOpenSubspace B S hS ((U i).preimage V.ι) :=
    isOpenSubspace_preimage B S hS V.ι (U i) hY hV.1 (hU i)
  have sq (i) := Subfunctor.isPullback_fromPreimage (U i) V.ι
  refine (isFinite_iff_zariskiCover B S hS _ (isAlgebraicSpace_pullback B S hS f V.ι hX hV.1 hY)
    hV.1).2 ⟨I, fun i ↦ (U i).preimage V.ι,
      (isZariskiCover_iff_iUnion_points B S hS _ hV.1 I _ hT).2 (Set.eq_univ_of_forall fun z ↦ ?_),
      fun i ↦ isFinite_of_isPullback_of_isPullback B S hS
        ((IsPullback.of_hasPullback (pullback.snd f V.ι) _).paste_horiz (.of_hasPullback f V.ι))
        (by
          rw [← (sq i).w]
          exact (IsPullback.of_hasPullback (pullback.snd f (U i).ι) _).paste_horiz
            (.of_hasPullback f (U i).ι))
        (isFinite_pullback_snd B S hS _ _ (hfin i))⟩
  obtain ⟨i, x, hx⟩ := Set.mem_iUnion.1 (hr.subset ⟨z, rfl⟩)
  obtain ⟨w, -, hw⟩ := exists_points_of_isPullback B S hS (sq i) x z hx
  exact Set.mem_iUnion.2 ⟨i, w, hw⟩

/-- If `f : X ⟶ Y` is finite over an open neighborhood of each of finitely many points, then `f`
is finite over one open subspace that contains these points. -/
private theorem exists_isOpenSubspace_isFinite_of_finite (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) {A : Set (points B S hS Y)} (hA : A.Finite)
    (h : ∀ y ∈ A, ∃ V : Subfunctor Y, IsOpenSubspace B S hS V ∧
      y ∈ Set.range (pointsMap B S hS _ V.ι) ∧ IsFinite B S hS (pullback.snd f V.ι)) :
    ∃ V : Subfunctor Y, IsOpenSubspace B S hS V ∧ A ⊆ Set.range (pointsMap B S hS _ V.ι) ∧
      IsFinite B S hS (pullback.snd f V.ι) := by
  choose U hU hmem hfin using h
  have := hA.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  let W (i : ULift.{u} (Fin n)) : Subfunctor Y := U _ (e.symm i.down).2
  obtain ⟨V, hV, hr⟩ := exists_isOpenSubspace_range_pointsMap_eq B S hS hY
    (⋃ i, Set.range (pointsMap B S hS _ (W i).ι))
    (isOpen_iUnion fun i ↦ isOpen_range_pointsMap_of_isOpenImmersion B S hS _ (hU _ _).2)
  refine ⟨V, hV, fun y hy ↦ ?_,
    isFinite_pullback_snd_of_iUnion B S hS hX hY f (fun i ↦ hU _ _) (fun i ↦ hfin _ _) hV hr⟩
  obtain ⟨i, hi⟩ := e.symm.surjective ⟨y, hy⟩
  obtain rfl : (e.symm i).1 = y := congrArg Subtype.val hi
  exact hr ▸ Set.mem_iUnion.2 ⟨⟨i⟩, hmem _ (e.symm i).2⟩

/-- Let `f : X ⟶ Y` be locally of finite type and quasi-compact or separated, with `Y` decent.
Suppose that `X` and `Y` have finitely many points of codimension zero, and that those of `X` are
the points over those of `Y`. Then `f` is finite over an open neighborhood of each point of
codimension zero of `Y`. -/
private theorem exists_isOpenSubspace_isFinite_of_localRingDimension_eq_zero
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hf : IsLocallyOfFiniteType B S hS f) (hdecent : IsDecentSpace B S hS Y)
    (hXzero : {x : points B S hS X | localRingDimension B S hS x = 0}.Finite)
    (hYzero : {y : points B S hS Y | localRingDimension B S hS y = 0}.Finite)
    (hpre : ∀ x, localRingDimension B S hS (pointsMap B S hS X f x) = 0 ↔
      localRingDimension B S hS x = 0)
    (h : IsQuasiCompact B S hS f ∨ IsSeparated B S hS f) {y : points B S hS Y}
    (hy : localRingDimension B S hS y = 0) :
    ∃ V : Subfunctor Y, IsOpenSubspace B S hS V ∧ y ∈ Set.range (pointsMap B S hS _ V.ι) ∧
      IsFinite B S hS (pullback.snd f V.ι) := by
  obtain ⟨V, j, q, _, hj, rfl⟩ :=
    exists_affine_isOpenImmersion_of_localRingDimension_eq_zero B S hS hY hdecent hYzero hy
  have hV := isAlgebraicSpace_yoneda B S hS V
  have hZ := isAlgebraicSpace_pullback B S hS f j hX hV hY
  have sq := IsPullback.of_hasPullback f j
  have hje := presheaf_etale_of_isOpenImmersion B S hS hj
  have hdim := localRingDimension_pointsMap_eq_zero_iff B S hS hY hje
  have hi : IsOpenImmersion B S hS (pullback.fst f j) :=
    (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback sq.flip hj
  have hfst := localRingDimension_pointsMap_of_etale B S hS hZ hX _
    (isEtale_of_isOpenImmersion B S hS hi)
  have : Mono (pullback.fst f j) := mono_of_presheaf_isOpenImmersion hi
  have hVfin := finite_genericPoints_of_isOpenImmersion B S hS hY hYzero hj
  have hgen (z) : localRingDimension B S hS z = 0 ↔ pointsToScheme B S hS V
      (pointsMap B S hS _ (pullback.snd f j) z) ∈
        genericPoints ((BigFppfOver.toScheme B S hS).obj V) := by
    rw [← hdim, ← pointsMap_apply_comm B S hS pullback.condition z, hpre, hfst]
  have hsnd := IsLocallyOfFiniteType.of_isPullback B S hS sq.flip hX hY hf
  obtain ⟨O, hq, hO⟩ := h.elim
    (fun h ↦ exists_affineOpens_isFinite_of_isQuasiCompactSpace B S hS hZ hVfin hsnd hgen
      (isQuasiCompactSpace_of_iso B S hS (pullbackSymmetry j f)
        (h _ hV (isQuasiCompact_yoneda_of_compact B S hS V inferInstance) j)) ((hdim q).1 hy))
    (fun h ↦ exists_affineOpens_isFinite_of_isSeparated B S hS hZ hVfin hsnd hgen
      (isSeparated_pullback B S hS f j h)
      ((hXzero.preimage (pointsMap_injective_of_mono B S hS _).injOn).subset
        fun z hz ↦ (hfst z).trans hz) ((hdim q).1 hy))
  exact exists_isOpenSubspace_isFinite_of_etale_chart B S hS hX hY f hje hq hO

/-- **Stacks 0BBC**.  Let `f : X ⟶ Y` be a morphism of algebraic spaces locally of finite type,
`X⁰` and `Y⁰` the sets of points of `X` and `Y` whose local rings have dimension zero, and `Y`
decent.  Let `X⁰` and `Y⁰` be finite with `f⁻¹(Y⁰) = X⁰`, and let `f` be quasi-compact or
separated.  Then there is a dense open subspace `V ⊆ Y` such that `f⁻¹(V) ⟶ V` is finite. -/
@[stacks 0BBC]
theorem exists_isDenseOpenSubspace_isFinite_pullback_snd
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y)
    (hlft : IsLocallyOfFiniteType B S hS f)
    (hYdecent : IsDecentSpace B S hS Y)
    (hXzero : Set.Finite {x : points B S hS X |
      localRingDimension B S hS x = 0})
    (hYzero : Set.Finite {y : points B S hS Y |
      localRingDimension B S hS y = 0})
    (hpreimage :
      (pointsMap B S hS X f) ⁻¹'
        {y : points B S hS Y |
          localRingDimension B S hS y = 0} =
        {x : points B S hS X |
          localRingDimension B S hS x = 0})
    (hqc_or_sep : IsQuasiCompact B S hS f ∨
      IsSeparated B S hS f) :
    letI : TopologicalSpace (points B S hS Y) :=
      pointTopology B S hS Y
    ∃ V : Subfunctor Y,
      IsOpenSubspace B S hS V ∧
        Dense (Set.range (pointsMap B S hS V.toFunctor V.ι)) ∧
          IsFinite B S hS (pullback.snd f V.ι) := by
  obtain ⟨V, hV, hzero, hfin⟩ := exists_isOpenSubspace_isFinite_of_finite B S hS hX hY f hYzero
    fun y hy ↦ exists_isOpenSubspace_isFinite_of_localRingDimension_eq_zero B S hS hX hY f hlft
      hYdecent hXzero hYzero (Set.ext_iff.1 hpreimage) hqc_or_sep hy
  exact ⟨V, hV, (codimensionZeroPoints_dense B S hS hY).mono hzero, hfin⟩

end AlgebraicGeometry.Space

end
