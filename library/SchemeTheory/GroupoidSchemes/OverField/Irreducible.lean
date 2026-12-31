/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/OverField/Irreducible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.OverField.QuasiCompact
public import SchemeTheory.GroupoidSchemes.OverField.Separated
public import SchemeTheory.GroupoidSchemes.Subgroups.Defs
public import SchemeTheory.Varieties.Geometrically.ConnectedPoint
public import SchemeTheory.Varieties.Geometrically.ReducedProduct

/-!
# Connected group schemes over a field are irreducible

The underlying topological space of a connected group scheme over a field is irreducible.

## Main results

* `AlgebraicGeometry.irreducibleSpace_of_connectedSpace` states that a connected group scheme
  over a field is irreducible.

## References

* [Stacks Project, Tag 0B7Q](https://stacks.math.columbia.edu/tag/0B7Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.CartesianMonoidalCategory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.MonObj
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry

universe u

section Jacobson

variable {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
  [GrpObj (Over.mk f)] {Z : irreducibleComponents X}

/-- A morphism to a group scheme from a reduced irreducible scheme factors through the component
of the identity as soon as it takes the identity as a value. -/
private theorem exists_comp_componentOverι_eq_of_comp_eq_one
    (hZ : (η[Over.mk f]).left (IsLocalRing.closedPoint K) ∈ (Z : Set X))
    {A : Over (Spec (.of K))} [IsReduced A.left] [IrreducibleSpace A.left] (a : A ⟶ Over.mk f)
    {s : 𝟙_ (Over (Spec (.of K))) ⟶ A} (hs : s ≫ a = η[Over.mk f]) :
    ∃ b : A ⟶ componentOver f Z, b ≫ componentOverι f Z = a := by
  refine exists_comp_componentOverι_eq a ?_
  have hirr : IsIrreducible (Set.range a.left) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ a.left.continuous.continuousOn
  obtain ⟨C, hC, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hirr
  have he : (η[Over.mk f]).left (IsLocalRing.closedPoint K) ∈ Set.range a.left :=
    ⟨s.left (IsLocalRing.closedPoint K), congrArg
      (fun q : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk f ↦ q.left (IsLocalRing.closedPoint K)) hs⟩
  exact hsub.trans (congrArg Subtype.val
    ((existsUnique_irreducibleComponent_containing_identity f).unique (y₁ := ⟨C, hC⟩)
      (hsub he) hZ)).le

/-- The component of the identity is geometrically irreducible. -/
private theorem geometricallyIrreducible_componentOver_hom
    (hZ : (η[Over.mk f]).left (IsLocalRing.closedPoint K) ∈ (Z : Set X)) :
    GeometricallyIrreducible (componentOver f Z).hom :=
  geometricallyIrreducible_irreducibleComponent_of_identity K X f Z (by
    rintro _ ⟨s, rfl⟩
    rwa [tensorUnit_left_eq_closedPoint s])

/-- The component of the identity is a group scheme. -/
private theorem nonempty_grpObj_componentOver [IsAlgClosed K]
    (hZ : (η[Over.mk f]).left (IsLocalRing.closedPoint K) ∈ (Z : Set X)) :
    Nonempty (GrpObj (componentOver f Z)) := by
  let T := componentOver f Z
  let j : T ⟶ Over.mk f := componentOverι f Z
  have : IsClosedImmersion j.left :=
    inferInstanceAs (IsClosedImmersion (componentIdeal Z.1 Z.2).subschemeι)
  have : GeometricallyIrreducible T.hom := geometricallyIrreducible_componentOver_hom f hZ
  have : IrreducibleSpace (T ⊗ T).left :=
    inferInstanceAs (IrreducibleSpace ↥(pullback T.hom T.hom))
  have : IsReduced (T ⊗ T).left := isReduced_pullback_over_perfectField T.hom T.hom
  obtain ⟨e, he⟩ := exists_comp_componentOverι_eq_one hZ
  have hmul : lift e e ≫ (j ⊗ₘ j) ≫ μ[Over.mk f] = η[Over.mk f] := by
    rw [lift_map_assoc, he]
    simpa using lift_comp_one_left (𝟙 _) (η[Over.mk f])
  have hinv : e ≫ j ≫ ι[Over.mk f] = η[Over.mk f] := by
    rw [reassoc_of% he, GrpObj.one_inv]
  obtain ⟨H, i, -⟩ := (isClosedSubgroupScheme_iff_factor (Grp.mk (Over.mk f)) j).2
    ⟨⟨e, he⟩, exists_comp_componentOverι_eq_of_comp_eq_one f hZ _ hmul,
      exists_comp_componentOverι_eq_of_comp_eq_one f hZ _ hinv⟩
  exact ⟨GrpObj.ofIso i.symm⟩

/-- The component of the identity is quasi-compact. -/
private theorem compactSpace_componentOver_left [IsAlgClosed K]
    (hZ : (η[Over.mk f]).left (IsLocalRing.closedPoint K) ∈ (Z : Set X)) :
    CompactSpace (componentOver f Z).left :=
  have := (nonempty_grpObj_componentOver f hZ).some
  compactSpace_of_irreducibleSpace_grpObj K (componentOver f Z)

/-- Right translation by a rational point carries the component of the identity onto every
component through that point. -/
private theorem image_mulRight_hom_left
    (hZ : (η[Over.mk f]).left (IsLocalRing.closedPoint K) ∈ (Z : Set X))
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk f) (C : irreducibleComponents X)
    (hC : p.left (IsLocalRing.closedPoint K) ∈ (C : Set X)) :
    (GrpObj.mulRight p).hom.left '' (Z : Set X) = (C : Set X) := by
  let h : X ≃ₜ X := ((Over.forget _).mapIso (GrpObj.mulRight p)).hom.homeomorph
  have he : h ((η[Over.mk f]).left (IsLocalRing.closedPoint K)) =
      p.left (IsLocalRing.closedPoint K) := by
    have : η[Over.mk f] ≫ (GrpObj.mulRight p).hom = p := by
      simpa [comp_lift_assoc] using MonObj.lift_comp_one_left (𝟙 _) p
    exact congrArg (fun q ↦ q.left (IsLocalRing.closedPoint K)) this
  have hmem : h ⁻¹' (C : Set X) ∈ irreducibleComponents X :=
    preimage_mem_irreducibleComponents C.2 h.isOpenEmbedding
      ⟨_, hC, h.surjective _⟩
  have hZC : h ⁻¹' (C : Set X) = Z := congrArg Subtype.val
    ((existsUnique_irreducibleComponent_containing_identity f).unique (y₁ := ⟨_, hmem⟩)
      (Set.mem_preimage.2 (he ▸ hC)) hZ)
  exact hZC ▸ Set.image_preimage_eq _ h.surjective

variable [JacobsonSpace X]
  (hpt : ∀ x ∈ closedPoints X, ∃ p : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk f,
    p.left (IsLocalRing.closedPoint K) = x)

include hpt in
/-- Two components of a group scheme with rational closed points which meet are equal. -/
private theorem irreducibleComponent_eq_of_inter_nonempty {C D : irreducibleComponents X}
    (h : ((C : Set X) ∩ D).Nonempty) : C = D := by
  obtain ⟨x, ⟨hC, hD⟩, hx⟩ := nonempty_inter_closedPoints h
    ((isClosed_of_mem_irreducibleComponents _ C.2).inter
      (isClosed_of_mem_irreducibleComponents _ D.2)).isLocallyClosed
  obtain ⟨p, rfl⟩ := hpt x hx
  obtain ⟨Z, hZ, -⟩ := existsUnique_irreducibleComponent_containing_identity f
  exact Subtype.ext ((image_mulRight_hom_left f hZ p C hC).symm.trans
    (image_mulRight_hom_left f hZ p D hD))

variable (Z) in
/-- The action of an irreducible component of a group scheme on the group scheme by left
multiplication. -/
private noncomputable def componentAct : componentOver f Z ⊗ Over.mk f ⟶ Over.mk f :=
  lift (fst _ _ ≫ componentOverι f Z) (snd _ _) ≫ μ

omit [JacobsonSpace X] in
/-- The component of the identity carries every component into itself. -/
private theorem image_componentAct_preimage_subset
    (hZ : (η[Over.mk f]).left (IsLocalRing.closedPoint K) ∈ (Z : Set X))
    (C : irreducibleComponents X) :
    (componentAct f Z).left '' ((snd (componentOver f Z) (Over.mk f)).left ⁻¹' (C : Set X)) ⊆
      (C : Set X) := by
  have : GeometricallyIrreducible (componentOver f Z).hom :=
    geometricallyIrreducible_componentOver_hom f hZ
  let q := (snd (componentOver f Z) (Over.mk f)).left
  have : GeometricallyIrreducible q :=
    inferInstanceAs (GeometricallyIrreducible (pullback.snd (componentOver f Z).hom f))
  have : UniversallyOpen q :=
    inferInstanceAs (UniversallyOpen (pullback.snd (componentOver f Z).hom f))
  obtain ⟨e, he⟩ := exists_comp_componentOverι_eq_one hZ
  let s : Over.mk f ⟶ componentOver f Z ⊗ Over.mk f := lift (toUnit _ ≫ e) (𝟙 _)
  have h₁ : s ≫ snd _ _ = 𝟙 _ := lift_snd _ _
  have h₂ : s ≫ componentAct f Z = 𝟙 _ := by
    simp only [s, componentAct, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, he,
      lift_comp_one_left]
  refine C.2.2 ((q.isIrreducible_preimage q.isOpenMap C.2.1).image _
    (componentAct f Z).left.continuous.continuousOn) fun x hx ↦ ⟨s.left x, ?_, ?_⟩
  · rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← Over.comp_left, h₁]
    exact hx
  · exact congrArg (fun q : Over.mk f ⟶ Over.mk f ↦ q.left x) h₂

include hpt in
/-- A component meeting an open `U` is contained in the image of `U` under the action of the
component of the identity. -/
private theorem subset_image_componentAct_preimage
    (hZ : (η[Over.mk f]).left (IsLocalRing.closedPoint K) ∈ (Z : Set X))
    {U : Set X} (hU : IsOpen U) (C : irreducibleComponents X) (hCU : ((C : Set X) ∩ U).Nonempty) :
    (C : Set X) ⊆
      (componentAct f Z).left '' ((snd (componentOver f Z) (Over.mk f)).left ⁻¹' U) := by
  obtain ⟨x, ⟨hC, hxU⟩, hx⟩ := nonempty_inter_closedPoints hCU
    ((isClosed_of_mem_irreducibleComponents _ C.2).isLocallyClosed.inter hU.isLocallyClosed)
  obtain ⟨p, rfl⟩ := hpt x hx
  rw [← image_mulRight_hom_left f hZ p C hC]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨t, rfl⟩ := (range_componentOverι_left f Z).symm.subset hz
  let s : componentOver f Z ⟶ componentOver f Z ⊗ Over.mk f := lift (𝟙 _) (toUnit _ ≫ p)
  have h₁ : s ≫ snd _ _ = toUnit _ ≫ p := lift_snd _ _
  have h₂ : s ≫ componentAct f Z = componentOverι f Z ≫ (GrpObj.mulRight p).hom := by
    simp [s, componentAct, comp_lift_assoc]
  refine ⟨s.left t, ?_, ?_⟩
  · have h := (congrArg (fun q : _ ⟶ Over.mk f ↦ q.left t) h₁).trans
      (congrArg p.left (tensorUnit_left_eq_closedPoint _))
    exact (congrArg (· ∈ U) h).mpr hxU
  · exact congrArg (fun q : _ ⟶ Over.mk f ↦ q.left t) h₂

/-- In a scheme with quasi-separated space, a quasi-compact open stable under specialization is
closed. -/
private theorem isClosed_of_stableUnderSpecialization {Y : Scheme.{u}} [QuasiSeparatedSpace Y]
    {W : Y.Opens} (hW : IsCompact (W : Set Y)) (h : StableUnderSpecialization (W : Set Y)) :
    IsClosed (W : Set Y) := by
  have : CompactSpace W.toScheme := isCompact_iff_compactSpace.1 hW
  have hspec : SpecializingMap W.ι :=
    W.ι.isOpenEmbedding.isInducing.specializingMap (by rwa [Scheme.Opens.range_ι])
  simpa using ((isClosedMap_iff_specializingMap W.ι).2 hspec).isClosed_range

include hpt in
/-- If `U` is a quasi-compact open of a group scheme with rational closed points, then its image
under the action of the component of the identity is open and closed. -/
private theorem isClopen_image_componentAct_preimage [IsAlgClosed K]
    (hZ : (η[Over.mk f]).left (IsLocalRing.closedPoint K) ∈ (Z : Set X))
    (U : X.Opens) (hU : IsCompact (U : Set X)) :
    IsClopen ((componentAct f Z).left ''
      ((snd (componentOver f Z) (Over.mk f)).left ⁻¹' (U : Set X))) := by
  let W : X.Opens := ⟨_, isOpen_image_mul_of_open (Over.mk f) (componentOver f Z)
    (componentOverι f Z) U⟩
  have : CompactSpace (componentOver f Z).left := compactSpace_componentOver_left f hZ
  have : QuasiCompact (componentOver f Z).hom := inferInstance
  have : QuasiCompact (snd (componentOver f Z) (Over.mk f)).left :=
    inferInstanceAs (QuasiCompact (pullback.snd (componentOver f Z).hom f))
  have hW : IsCompact (W : Set X) :=
    ((snd (componentOver f Z) (Over.mk f)).left.isCompact_preimage hU).image
      (componentAct f Z).left.continuous
  have : X.IsSeparated := isSeparated_of_groupScheme_over_field (Grp.mk (Over.mk f))
  refine ⟨isClosed_of_stableUnderSpecialization (W := W) hW ?_, W.2⟩
  rintro _ y hxy ⟨d, hdU, rfl⟩
  let C : irreducibleComponents X := ⟨_, irreducibleComponent_mem_irreducibleComponents
    ((snd (componentOver f Z) (Over.mk f)).left d)⟩
  exact subset_image_componentAct_preimage f hpt hZ U.2 C ⟨_, mem_irreducibleComponent, hdU⟩
    (hxy.mem_closed (isClosed_of_mem_irreducibleComponents _ C.2)
      (image_componentAct_preimage_subset f hZ C ⟨d, mem_irreducibleComponent, rfl⟩))

include hpt in
/-- A connected group scheme over an algebraically closed field whose space is Jacobson with
rational closed points is irreducible. -/
@[sga "3 VIA 2.6.5" "(iii)"]
private theorem irreducibleSpace_of_connectedSpace_of_jacobsonSpace [IsAlgClosed K]
    [ConnectedSpace X] :
    IrreducibleSpace X := by
  obtain ⟨Z, hZ, -⟩ := existsUnique_irreducibleComponent_containing_identity f
  suffices h : (Z : Set X) = Set.univ from
    (irreducibleSpace_def X).2 (by rw [Set.top_eq_univ, ← h]; exact Z.2.1)
  refine Set.eq_univ_of_forall fun x ↦ by_contra fun hx ↦ ?_
  let C : irreducibleComponents X := ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩
  have hZC : (Z : Set X) ⊆ (C : Set X)ᶜ := fun y hy hyC ↦
    hx (irreducibleComponent_eq_of_inter_nonempty f hpt ⟨y, hy, hyC⟩ ▸ mem_irreducibleComponent)
  have hZcompact : IsCompact (Z : Set X) := by
    have := compactSpace_componentOver_left f hZ
    rw [← range_componentOverι_left f Z]
    exact isCompact_range (componentOverι f Z).left.continuous
  obtain ⟨U, hU, hUo, hZU, hUC⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between hZcompact
    (isClosed_of_mem_irreducibleComponents _ C.2).isOpen_compl hZC
  have : PreconnectedSpace ↥(Over.mk f).left := inferInstanceAs (PreconnectedSpace X)
  have huniv := (isClopen_image_componentAct_preimage f hpt hZ ⟨U, hUo⟩ hU).eq_univ
    ⟨_, subset_image_componentAct_preimage f hpt hZ hUo Z ⟨_, hZ, hZU hZ⟩ hZ⟩
  obtain ⟨d, hdU, hd⟩ := huniv.symm.subset (Set.mem_univ x)
  let D : irreducibleComponents X := ⟨_, irreducibleComponent_mem_irreducibleComponents
    ((snd (componentOver f Z) (Over.mk f)).left d)⟩
  have hDC : D = C := irreducibleComponent_eq_of_inter_nonempty f hpt
    ⟨x, hd ▸ image_componentAct_preimage_subset f hZ D ⟨d, mem_irreducibleComponent, rfl⟩,
      mem_irreducibleComponent⟩
  exact hUC hdU (hDC ▸ mem_irreducibleComponent)

end Jacobson

/-- **Stacks Project, Tag 0B7Q.** A connected group scheme over a field is irreducible. -/
@[stacks 0B7Q,
  sga "3 VIB 5.8.1" "X = G acting on itself",
  sga "3 VIA 2.4" "(i), special case",
  sga "3 VIA 2.6.5" "(iii)"]
theorem irreducibleSpace_of_connectedSpace
    {k : Type u} [Field k] (G : Over (Spec (.of k))) [GrpObj G]
    [ConnectedSpace G.left] : IrreducibleSpace G.left := by
  obtain ⟨K, _, _, _, _, hpt⟩ := exists_isAlgClosed_jacobsonSpace_pullback G.hom
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let : GrpObj (Over.mk G.hom) := inferInstanceAs (GrpObj G)
  let : GrpObj (Over.mk (pullback.snd G.hom g)) := Over.grpObjMkPullbackSnd
  have hG : GeometricallyConnected G.hom :=
    geometricallyConnected_of_connectedSpace_of_section G.hom (η[G]).left (Over.w η[G])
  have : ConnectedSpace ↥(pullback G.hom g) :=
    hG.geometrically_connectedSpace g _ _ (IsPullback.of_hasPullback G.hom g)
  have : IrreducibleSpace ↥(pullback G.hom g) :=
    irreducibleSpace_of_connectedSpace_of_jacobsonSpace (pullback.snd G.hom g) hpt
  have : Surjective g :=
    ⟨fun _ ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  exact (pullback.fst G.hom g).surjective.irreducibleSpace (pullback.fst G.hom g).continuous

end AlgebraicGeometry

end
