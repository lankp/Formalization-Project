/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GenericPointsFiniteComponents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiCompactMonomorphicPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableImpliesFiniteFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RepresentablePermanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocusDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.ReasonableFromGenericPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective
public import SchemeTheory.Varieties.Morphisms.Birational.RestrictOpen

/-!
# Decent algebraic spaces with finitely many irreducible components

For an algebraic space `X`, the following are equivalent:

1. `X` is decent, and its space of points has finitely many irreducible components;
2. the quasi-compact schemes étale over `X` have finitely many irreducible components, and `X` has
   finitely many points of codimension zero, each represented by a monomorphism from the spectrum of
   a field;
3. `X` has a dense open subspace that is a scheme with finitely many irreducible components, each of
   whose generic points is represented by a quasi-compact morphism from the spectrum of a field to
   `X`.

Such a space is reasonable, and its generic points are those of the dense open subspace.

## Main definitions

* `AlgebraicGeometry.Space.IsDecentWithFinitelyManyComponents`: condition (1)
* `AlgebraicGeometry.Space.HasFiniteEtaleComponentsAndCodimensionZeroPoints`: condition (2)
* `AlgebraicGeometry.Space.HasQuasiCompactGenericDenseOpenScheme`: condition (3)

## Main results

* `AlgebraicGeometry.Space.isDecentWithFinitelyManyComponents_tfae`: the equivalence
* `AlgebraicGeometry.Space.image_genericPoints_eq_genericPoints_of_denseRange`: the statement on
  generic points
* `AlgebraicGeometry.Space.isDecentSpace_of_isReasonableSpace`: a reasonable algebraic space is
  decent

## References

* [Stacks Project, Tag 0BB9](https://stacks.math.columbia.edu/tag/0BB9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

/-! ### Topological preliminaries -/

/-- A space with a finite dense subset has finitely many irreducible components. -/
private theorem finite_irreducibleComponents_of_dense {Y : Type*} [TopologicalSpace Y] {s : Set Y}
    (hs : s.Finite) (hd : Dense s) : (irreducibleComponents Y).Finite := by
  refine (hs.image fun x ↦ closure {x}).subset fun Z hZ ↦ ?_
  have hfin := hs.image fun x ↦ closure ({x} : Set Y)
  obtain ⟨_, hC, hZC⟩ := isIrreducible_iff_sUnion_isClosed.1 hZ.1 hfin.toFinset
    (fun C hC ↦ by
      obtain ⟨x, -, rfl⟩ := hfin.mem_toFinset.1 hC
      exact isClosed_closure)
    (fun z _ ↦ by
      rw [hfin.coe_toFinset, Set.sUnion_image, ← hs.closure_biUnion, Set.biUnion_of_singleton]
      exact hd z)
  obtain ⟨x, hx, rfl⟩ := hfin.mem_toFinset.1 hC
  exact ⟨x, hx, (hZC.antisymm (hZ.2 isIrreducible_singleton.closure hZC)).symm⟩

/-- In a space with finitely many irreducible components, every dense open subset contains the
generic points of the irreducible components. -/
theorem mem_of_mem_genericPoints_of_dense
    {Y : Type*} [TopologicalSpace Y] {V : Set Y} (hVopen : IsOpen V) (hVdense : Dense V)
    (hfin : (irreducibleComponents Y).Finite) {t : Y} (ht : t ∈ genericPoints Y) : t ∈ V := by
  have hne : (⋃₀ (irreducibleComponents Y \ {closure {t}}))ᶜ.Nonempty := by
    rw [← closure_nonempty_iff, closure_sUnion_irreducibleComponents_sdiff_singleton hfin _ ht]
    exact ⟨t, subset_closure rfl⟩
  obtain ⟨z, hzV, hz⟩ := hVdense.exists_mem_open
    (hfin.sdiff.isClosed_sUnion fun W hW ↦
      isClosed_of_mem_irreducibleComponents W hW.1).isOpen_compl hne
  refine (specializes_iff_mem_closure.2 ?_).mem_open hVopen hzV
  rw [← closure_sUnion_irreducibleComponents_sdiff_singleton hfin _ ht]
  exact subset_closure hz

/-! ### The three conditions -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] pointTopology

section Conditions

variable (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- Some morphism `Spec k ⟶ X` representing `x` is quasi-compact ([Stacks, Tag 03JV (5)]). -/
@[stacks 03JV "part (5)"]
def HasQuasiCompactFieldRepresentative (x : points B S hS X) : Prop :=
  ∃ p : FieldValuedPoint B S hS X,
    p.class B S hS X = x ∧ IsQuasiCompact B S hS (fieldMorphism B S hS X p)

/-- `X` is decent, and its space of points has finitely many irreducible components ([Stacks, Tag
0BB9 (1)]). -/
def IsDecentWithFinitelyManyComponents : Prop :=
  IsDecentSpace B S hS X ∧ (irreducibleComponents (points B S hS X)).Finite

/-- Every quasi-compact scheme étale over `X` has finitely many irreducible components ([Stacks, Tag
0BB9 (2)], first clause). -/
def HasFiniteEtaleIrreducibleComponents : Prop :=
  ∀ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X),
    CompactSpace ((BigFppfOver.toScheme B S hS).obj U) → IsEtale B S hS a →
      (irreducibleComponents ((BigFppfOver.toScheme B S hS).obj U)).Finite

/-- `X` has finitely many points of codimension zero ([Stacks, Tag 0BB9 (2)], second clause). -/
def HasFiniteCodimensionZeroPoints : Prop :=
  {x : points B S hS X | localRingDimension B S hS x = 0}.Finite

/-- Every point of codimension zero of `X` is represented by a monomorphism from the spectrum of a
field ([Stacks, Tag 0BB9 (2)], third clause). -/
def HasMonomorphicCodimensionZeroPoints : Prop :=
  ∀ x : points B S hS X, localRingDimension B S hS x = 0 →
    HasMonomorphicFieldRepresentative B S hS X x

/-- Every quasi-compact scheme étale over `X` has finitely many irreducible components, and `X` has
finitely many points of codimension zero, each represented by a monomorphism from the spectrum of a
field ([Stacks, Tag 0BB9 (2)]). -/
def HasFiniteEtaleComponentsAndCodimensionZeroPoints : Prop :=
  HasFiniteEtaleIrreducibleComponents B S hS X ∧
    HasFiniteCodimensionZeroPoints B S hS X ∧
      HasMonomorphicCodimensionZeroPoints B S hS X

/-- `X` has a dense open subspace that is a scheme with finitely many irreducible components, each
of whose generic points is represented by a quasi-compact morphism from the spectrum of a field to
`X` ([Stacks, Tag 0BB9 (3)]). -/
def HasQuasiCompactGenericDenseOpenScheme : Prop :=
  ∃ G : Subfunctor X, IsOpenSubspace B S hS G ∧ G.toFunctor.IsRepresentable ∧
    DenseRange (pointsMap B S hS G.toFunctor G.ι) ∧
    (irreducibleComponents (points B S hS G.toFunctor)).Finite ∧
      ∀ x' : points B S hS G.toFunctor, x' ∈ genericPoints (points B S hS G.toFunctor) →
        HasQuasiCompactFieldRepresentative B S hS X
          (pointsMap B S hS G.toFunctor G.ι x')

end Conditions

/-! ### Points of an open subspace that is a scheme -/

variable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The map on points of the inclusion of an open subspace is an open embedding. -/
theorem isOpenEmbedding_pointsMap_ι {G : Subfunctor X} (hG : IsOpenSubspace B S hS G) :
    Topology.IsOpenEmbedding (pointsMap B S hS G.toFunctor G.ι) :=
  .of_continuous_injective_isOpenMap
    (continuous_pointsMap B S hS G.ι) (pointsMap_injective_of_mono B S hS G.ι)
    (isOpenMap_pointsMap_of_isOpenImmersion B S hS G.ι hG.2)

/-- Let `y` be a generic point of an irreducible component of a scheme `U` étale over `X`. The image
of `y` in `X` has codimension zero. -/
private theorem localRingDimension_pointsMap_eq_zero (hX : IsAlgebraicSpace B S hS X)
    {U : BigFppfOver B S hS} {a : yoneda.obj U ⟶ X} (ha : IsEtale B S hS a)
    {y : points B S hS (yoneda.obj U)}
    (hy : pointsToScheme B S hS U y ∈ genericPoints ((BigFppfOver.toScheme B S hS).obj U)) :
    localRingDimension B S hS (pointsMap B S hS (yoneda.obj U) a y) = 0 :=
  (localRingDimension_eq_zero_iff_exists_etale_genericPoint B S hS hX _).2
    ⟨U, a, _, ha, chartPoint_pointsToScheme B S hS U a y, hy⟩

/-- A point of an open subspace that is a scheme is the generic point of an irreducible component if
its image in `X` has codimension zero. -/
theorem mem_genericPoints_of_localRingDimension_eq_zero_of_isOpenSubspace
    (hX : IsAlgebraicSpace B S hS X)
    {G : Subfunctor X} (hG : IsOpenSubspace B S hS G) (hrep : G.toFunctor.IsRepresentable)
    (x' : points B S hS G.toFunctor)
    (h : localRingDimension B S hS (pointsMap B S hS G.toFunctor G.ι x') = 0) :
    x' ∈ genericPoints (points B S hS G.toFunctor) := by
  let e := pointsHomeomorphOfIso B S hS G.toFunctor.reprW
  obtain ⟨y, rfl⟩ := e.surjective x'
  have hgen := (localRingDimension_eq_zero_iff_all_etale_genericPoints B S hS hX _).1 h
    G.toFunctor.reprX (G.toFunctor.reprW.hom ≫ G.ι) (pointsToScheme B S hS _ y)
    (isEtale_comp B S hS (isEtale_of_isIso B S hS _)
      (isEtale_of_presheaf_etale B S hS (presheaf_etale_of_isOpenImmersion B S hS hG.2)))
    (pointsMap_comp_apply B S hS G.toFunctor.reprW.hom G.ι y ▸ chartPoint_pointsToScheme B S hS _ _
      y)
  exact e.mem_genericPoints (((schemePointsHomeomorph B S hS _).mem_genericPoints_iff y).1 hgen)

/-- The image in `X` of a point of an open subspace that is a scheme is represented by a
monomorphism from the spectrum of a field. -/
theorem hasMonomorphicFieldRepresentative_pointsMap_ι_of_isRepresentable {G : Subfunctor X}
    (hrep : G.toFunctor.IsRepresentable) (x' : points B S hS G.toFunctor) :
    HasMonomorphicFieldRepresentative B S hS X (pointsMap B S hS G.toFunctor G.ι x') := by
  obtain ⟨y, rfl⟩ := (pointsHomeomorphOfIso B S hS G.toFunctor.reprW).surjective x'
  obtain ⟨r, rfl, hr⟩ := hasMonomorphicFieldRepresentative_yoneda B S hS G.toFunctor.reprX y
  refine ⟨FieldValuedPoint.map B S hS _ (G.toFunctor.reprW.hom ≫ G.ι) r, ?_, ?_⟩
  · exact (pointsMap_class B S hS _ _ r).symm.trans (pointsMap_comp_apply B S hS _ _ _)
  · rw [fieldMorphism_map]
    have hι : Mono G.ι := inferInstance
    exact mono_comp' hr (mono_comp' (mono_of_mono_fac G.toFunctor.reprW.hom_inv_id) hι)

/-! ### Condition (3) implies condition (2) -/

/-- The preimage of a dense open subspace in a scheme étale over `X` is open and dense. -/
private theorem isOpen_and_dense_preimage_range_pointsMap_ι
    {G : Subfunctor X} (hG : IsOpenSubspace B S hS G)
    (hdense : DenseRange (pointsMap B S hS G.toFunctor G.ι))
    (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X) (ha : IsEtale B S hS a) :
    IsOpen ((pointsMap B S hS (yoneda.obj U) a ∘ (schemePointsHomeomorph B S hS U).symm) ⁻¹'
        Set.range (pointsMap B S hS G.toFunctor G.ι)) ∧
      Dense ((pointsMap B S hS (yoneda.obj U) a ∘ (schemePointsHomeomorph B S hS U).symm) ⁻¹'
        Set.range (pointsMap B S hS G.toFunctor G.ι)) :=
  ⟨(isOpenEmbedding_pointsMap_ι B S hS hG).isOpen_range.preimage
      ((continuous_pointsMap B S hS a).comp (schemePointsHomeomorph B S hS U).symm.continuous),
    hdense.preimage ((AlgebraicGeometry.Space.isOpenMap_pointsMap_of_presheafEtale B S hS a
      (presheaf_etale_of_isEtale B S hS ha)).comp
      (schemePointsHomeomorph B S hS U).symm.isOpenMap)⟩

/-- The space of points of a sheaf represented by a scheme is a `T0` space. -/
private theorem t0Space_points_of_isRepresentable (hX : X.IsRepresentable) :
    T0Space (points B S hS X) :=
  ((schemePointsHomeomorph B S hS X.reprX).symm.trans
    (pointsHomeomorphOfIso B S hS X.reprW)).t0Space

/-- If `X` has a dense open subscheme as in `HasQuasiCompactGenericDenseOpenScheme`, then every
quasi-compact scheme étale over `X` has finitely many irreducible components. -/
theorem HasQuasiCompactGenericDenseOpenScheme.hasFiniteEtaleIrreducibleComponents
    (hX : IsAlgebraicSpace B S hS X) (h : HasQuasiCompactGenericDenseOpenScheme B S hS X) :
    HasFiniteEtaleIrreducibleComponents B S hS X := by
  obtain ⟨G, hG, hrep, hdense, hcomp, hqc⟩ := h
  intro U a hU ha
  obtain ⟨hVo, hVd⟩ := isOpen_and_dense_preimage_range_pointsMap_ι B S hS hG hdense U a ha
  have := t0Space_points_of_isRepresentable B S hS hrep
  have hfin : (⋃ x' ∈ genericPoints (points B S hS G.toFunctor),
      (pointsMap B S hS (yoneda.obj U) a ∘ (schemePointsHomeomorph B S hS U).symm) ⁻¹'
        {pointsMap B S hS G.toFunctor G.ι x'}).Finite := by
    refine (genericPoints.finite hcomp).biUnion fun x' hx' ↦ ?_
    obtain ⟨q, hq, hqc⟩ := hqc x' hx'
    rw [← hq, Set.preimage_comp]
    exact (finite_fibre_pointsMap_of_isQuasiCompact_fieldMorphism B S hS q hqc hU a
      (presheaf_etale_of_isEtale B S hS ha)).preimage
        (schemePointsHomeomorph B S hS U).symm.injective.injOn
  refine finite_irreducibleComponents_of_dense (hfin.subset ?_)
    ((dense_iff_closure_eq.2 genericPoints.closure).inter_of_isOpen_right hVd hVo)
  rintro y ⟨hy, x', hx'⟩
  obtain ⟨y, rfl⟩ := (schemePointsHomeomorph B S hS U).surjective y
  rw [Function.comp_apply, Homeomorph.symm_apply_apply] at hx'
  refine Set.mem_biUnion (mem_genericPoints_of_localRingDimension_eq_zero_of_isOpenSubspace
    B S hS hX hG hrep x' (hx' ▸ localRingDimension_pointsMap_eq_zero B S hS hX ha hy)) ?_
  simpa using hx'.symm

/-- Let `U` be a scheme étale over `X` with finitely many irreducible components. The images in `X`
of their generic points lie in every dense open subspace. -/
theorem mem_range_pointsMap_ι_of_mem_genericPoints
    {G : Subfunctor X} (hG : IsOpenSubspace B S hS G)
    (hdense : DenseRange (pointsMap B S hS G.toFunctor G.ι))
    (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X) (ha : IsEtale B S hS a)
    (hfin : (irreducibleComponents ((BigFppfOver.toScheme B S hS).obj U)).Finite)
    (p : points B S hS (yoneda.obj U))
    (hp : pointsToScheme B S hS U p ∈
      genericPoints ((BigFppfOver.toScheme B S hS).obj U)) :
    pointsMap B S hS (yoneda.obj U) a p ∈
      Set.range (pointsMap B S hS G.toFunctor G.ι) := by
  obtain ⟨hVo, hVd⟩ := isOpen_and_dense_preimage_range_pointsMap_ι B S hS hG hdense U a ha
  have := mem_of_mem_genericPoints_of_dense hVo hVd hfin hp
  rwa [Set.mem_preimage, Function.comp_apply,
    show (schemePointsHomeomorph B S hS U).symm (pointsToScheme B S hS U p) = p from
      (schemePointsHomeomorph B S hS U).symm_apply_apply p] at this

/-- If every quasi-compact scheme étale over `X` has finitely many irreducible components, every
point of codimension zero lies in every dense open subspace. -/
private theorem exists_pointsMap_ι_eq_of_localRingDimension_eq_zero
    (hX : IsAlgebraicSpace B S hS X) {G : Subfunctor X} (hG : IsOpenSubspace B S hS G)
    (hdense : DenseRange (pointsMap B S hS G.toFunctor G.ι))
    (hetale : HasFiniteEtaleIrreducibleComponents B S hS X) (x : points B S hS X)
    (hdim : localRingDimension B S hS x = 0) :
    ∃ x' : points B S hS G.toFunctor, pointsMap B S hS G.toFunctor G.ι x' = x := by
  obtain ⟨W, b, _, hb, p, rfl⟩ := exists_affine_etale_chart_at_point B S hS X hX x
  have hb := isEtale_of_presheaf_etale B S hS hb
  exact mem_range_pointsMap_ι_of_mem_genericPoints B S hS hG hdense W b hb
    (hetale W b inferInstance hb) p
    ((localRingDimension_eq_zero_iff_all_etale_genericPoints B S hS hX _).1 hdim W b _ hb
      (chartPoint_pointsToScheme B S hS W b p))

/-- If `X` has a dense open subscheme as in `HasQuasiCompactGenericDenseOpenScheme`, then `X` has
finitely many points of codimension zero. -/
theorem HasQuasiCompactGenericDenseOpenScheme.hasFiniteCodimensionZeroPoints
    (hX : IsAlgebraicSpace B S hS X) (h : HasQuasiCompactGenericDenseOpenScheme B S hS X) :
    HasFiniteCodimensionZeroPoints B S hS X := by
  have hetale := h.hasFiniteEtaleIrreducibleComponents B S hS hX
  obtain ⟨G, hG, hrep, hdense, hcomp, -⟩ := h
  have := t0Space_points_of_isRepresentable B S hS hrep
  refine ((genericPoints.finite hcomp).image (pointsMap B S hS G.toFunctor G.ι)).subset fun x hx ↦
    ?_
  obtain ⟨x', rfl⟩ :=
    exists_pointsMap_ι_eq_of_localRingDimension_eq_zero B S hS hX hG hdense hetale x hx
  exact ⟨x', mem_genericPoints_of_localRingDimension_eq_zero_of_isOpenSubspace B S hS hX hG hrep
    x' hx, rfl⟩

/-- If `X` has a dense open subscheme as in `HasQuasiCompactGenericDenseOpenScheme`, then every
point of codimension zero is represented by a monomorphism from the spectrum of a field. -/
theorem HasQuasiCompactGenericDenseOpenScheme.hasMonomorphicCodimensionZeroPoints
    (hX : IsAlgebraicSpace B S hS X) (h : HasQuasiCompactGenericDenseOpenScheme B S hS X) :
    HasMonomorphicCodimensionZeroPoints B S hS X := by
  have hetale := h.hasFiniteEtaleIrreducibleComponents B S hS hX
  obtain ⟨G, hG, hrep, hdense, -, -⟩ := h
  intro x hdim
  obtain ⟨x', rfl⟩ :=
    exists_pointsMap_ι_eq_of_localRingDimension_eq_zero B S hS hX hG hdense hetale x hdim
  exact hasMonomorphicFieldRepresentative_pointsMap_ι_of_isRepresentable B S hS hrep x'

/-- If `X` has a dense open subscheme as in `HasQuasiCompactGenericDenseOpenScheme`, then every
quasi-compact scheme étale over `X` has finitely many irreducible components, and `X` has finitely
many points of codimension zero, each represented by a monomorphism from the spectrum of a field
([Stacks, Tag 0BB9], (3) implies (2)). -/
theorem HasQuasiCompactGenericDenseOpenScheme.hasFiniteEtaleComponentsAndCodimensionZeroPoints
    (hX : IsAlgebraicSpace B S hS X) (h : HasQuasiCompactGenericDenseOpenScheme B S hS X) :
    HasFiniteEtaleComponentsAndCodimensionZeroPoints B S hS X :=
  ⟨h.hasFiniteEtaleIrreducibleComponents B S hS hX,
    h.hasFiniteCodimensionZeroPoints B S hS hX,
    h.hasMonomorphicCodimensionZeroPoints B S hS hX⟩

/-! ### Condition (1) implies condition (3) -/

/-- A decent algebraic space whose space of points has finitely many irreducible components has a
dense open subscheme with finitely many irreducible components, whose generic points are represented
by quasi-compact morphisms from spectra of fields ([Stacks, Tag 0BB9], (1) implies (3)). -/
theorem IsDecentWithFinitelyManyComponents.hasQuasiCompactGenericDenseOpenScheme
    (hX : IsAlgebraicSpace B S hS X) (h : IsDecentWithFinitelyManyComponents B S hS X) :
    HasQuasiCompactGenericDenseOpenScheme B S hS X := by
  obtain ⟨hdec, hfin⟩ := h
  obtain ⟨G, hG, hrep, hdense⟩ :=
    exists_denseRange_isRepresentable_isOpenSubspace_of_isDecentSpace B S hS hX hdec
  refine ⟨G, hG, hrep, hdense, finite_irreducibleComponents_of_isOpenEmbedding _
    (isOpenEmbedding_pointsMap_ι B S hS hG) hfin, fun x' _ ↦ ?_⟩
  obtain ⟨p, hpx, -, hqc⟩ := hdec (pointsMap B S hS G.toFunctor G.ι x')
  exact ⟨p, hpx, hqc⟩

/-! ### Condition (2) implies condition (1) -/

/-- A reasonable algebraic space is decent. -/
theorem isDecentSpace_of_isReasonableSpace
    (hX : IsAlgebraicSpace B S hS X) (hr : IsReasonableSpace B S hS X) :
    IsDecentSpace B S hS X :=
  (isDecentSpace_iff_hasFiniteChartAndRelationFibersAtEveryPoint B S hS X hX).2
    (hasFiniteChartAndRelationFibersAtEveryPoint_of_isReasonableSpace B S hS X hr)

/-- An algebraic space is reasonable if every quasi-compact scheme étale over it has finitely many
irreducible components, and it has finitely many points of codimension zero, each represented by a
monomorphism from the spectrum of a field ([Stacks, Tag 0BB9]). -/
@[stacks 0BB9 "reasonable"]
theorem HasFiniteEtaleComponentsAndCodimensionZeroPoints.isReasonableSpace
    (hX : IsAlgebraicSpace B S hS X)
    (h : HasFiniteEtaleComponentsAndCodimensionZeroPoints B S hS X) :
    IsReasonableSpace B S hS X :=
  isReasonableSpace_of_finite_irreducibleComponents_of_mono B S hS X hX
    (fun U hU f hf ↦ h.1 U f hU (isEtale_of_presheaf_etale B S hS hf)) h.2.2

/-- If every quasi-compact scheme étale over `X` has finitely many irreducible components, and `X`
has finitely many points of codimension zero, each represented by a monomorphism from the spectrum
of a field, then `X` is decent and its space of points has finitely many irreducible components
([Stacks, Tag 0BB9], (2) implies (1)). -/
theorem HasFiniteEtaleComponentsAndCodimensionZeroPoints.isDecentWithFinitelyManyComponents
    (hX : IsAlgebraicSpace B S hS X)
    (h : HasFiniteEtaleComponentsAndCodimensionZeroPoints B S hS X) :
    IsDecentWithFinitelyManyComponents B S hS X :=
  ⟨isDecentSpace_of_isReasonableSpace B S hS hX (h.isReasonableSpace B S hS hX),
    finite_irreducibleComponents_of_dense h.2.1 (codimensionZeroPoints_dense B S hS hX)⟩

/-! ### The equivalence -/

/-- For an algebraic space `X` the following are equivalent: `X` is decent with finitely many
irreducible components; the quasi-compact schemes étale over `X` have finitely many irreducible
components, and `X` has finitely many points of codimension zero, each represented by a monomorphism
from the spectrum of a field; `X` has a dense open subspace that is a scheme with finitely many
irreducible components, whose generic points are represented by quasi-compact morphisms from spectra
of fields to `X` ([Stacks, Tag 0BB9]). -/
@[stacks 0BB9]
theorem isDecentWithFinitelyManyComponents_tfae (hX : IsAlgebraicSpace B S hS X) :
    [IsDecentWithFinitelyManyComponents B S hS X,
      HasFiniteEtaleComponentsAndCodimensionZeroPoints B S hS X,
      HasQuasiCompactGenericDenseOpenScheme B S hS X].TFAE := by
  tfae_have 1 → 3 := fun h ↦ h.hasQuasiCompactGenericDenseOpenScheme B S hS hX
  tfae_have 3 → 2 := fun h ↦ h.hasFiniteEtaleComponentsAndCodimensionZeroPoints B S hS hX
  tfae_have 2 → 1 := fun h ↦ h.isDecentWithFinitelyManyComponents B S hS hX
  tfae_finish

/-- Let `X` be an algebraic space whose space of points has finitely many irreducible components,
and let `X'` be a dense open subspace. The generic points of the irreducible components of `X` are
those of `X'` ([Stacks, Tag 0BB9]). -/
@[stacks 0BB9 "generic points"]
theorem image_genericPoints_eq_genericPoints_of_denseRange {G : Subfunctor X}
    (hG : IsOpenSubspace B S hS G)
    (hdense : DenseRange (pointsMap B S hS G.toFunctor G.ι))
    (hfin : (irreducibleComponents (points B S hS X)).Finite) :
    pointsMap B S hS G.toFunctor G.ι '' genericPoints (points B S hS G.toFunctor) =
      genericPoints (points B S hS X) := by
  have hemb := isOpenEmbedding_pointsMap_ι B S hS hG
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun t ht ↦ hemb.mem_genericPoints ht)
    fun y hy ↦ ?_
  obtain ⟨t, rfl⟩ := mem_of_mem_genericPoints_of_dense hemb.isOpen_range hdense hfin hy
  exact ⟨t, hemb.mem_genericPoints_iff.1 hy, rfl⟩

end AlgebraicGeometry.Space

end
