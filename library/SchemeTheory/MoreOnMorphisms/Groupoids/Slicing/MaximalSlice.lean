/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Slicing/MaximalSlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.GroupoidSchemes.GroupSchemeProperties.Dimension
public import SchemeTheory.MoreOnGroupoidSchemes.CohenMacaulayLocus
public import SchemeTheory.MoreOnGroupoidSchemes.DoubleRestrictionDescent
public import SchemeTheory.MoreOnGroupoidSchemes.MaximalLocus
public import SchemeTheory.MoreOnGroupoidSchemes.SliceDimensionDrop
public import SchemeTheory.MoreOnMorphisms.FppfLocalTarget
public import SchemeTheory.MoreOnMorphisms.LocusBaseChange
public import SchemeTheory.MoreOnMorphisms.Witnesses
public import SchemeTheory.MorphismsOfSchemes.FiniteType.SpecField

/-!
# A maximal slice of a Cohen–Macaulay groupoid scheme

## Main results

* `AlgebraicGeometry.exists_affine_slice_dim_eq_stabilizer`: a groupoid scheme with Cohen–Macaulay
  source and target maps has, through each point of finite type, an affine slice whose source fibre
  has at the identity the dimension of the stabilizer.

## References

* [Stacks Project, Tag 04MZ](https://stacks.math.columbia.edu/tag/04MZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Groupoids

universe u

namespace AlgebraicGeometry

open Set Topology

private theorem stabilizerFiber_dim_eq_localDim
    {S : Scheme.{u}} (G : GroupoidScheme S)
    [LocallyOfFinitePresentation G.source.left] (x : G.objects.left)
    (p : (stabilizer G).hom.fiber x) :
    topologicalKrullDim ((stabilizer G).hom.fiber x) =
      topologicalKrullDimAt ((stabilizer G).hom.fiber x) p := by
  let f := (stabilizer G).hom
  let Z := f.fiber x
  let k := G.objects.left.residueField x
  have : IsImmersion (stabilizerArrow G) := AlgebraicGeometry.stabilizerArrow_isImmersion G
  have : LocallyOfFiniteType (stabilizerArrow G) := inferInstance
  have hs : stabilizerArrow G ≫ G.source.left = f := by
    have h := congrArg Over.Hom.left
      (stabilizerArrowHom_source G (𝟙 (stabilizer G)))
    simpa [f, stabilizerArrowHom, stabilizerArrow] using h
  have : LocallyOfFiniteType f := by
    rw [← hs]
    infer_instance
  let : Z.Over (Spec (.of k)) := ⟨f.fiberToSpecResidueField x⟩
  let : GrpObj (Z.asOver (Spec (.of k))) := by
    change GrpObj (Over.mk (f.fiberToSpecResidueField x))
    let : GrpObj (Over.mk f) := by
      change GrpObj (stabilizer G)
      exact (AlgebraicGeometry.stabilizerGroupStructure G).1
    exact Over.grpObjMkPullbackSnd
  have : LocallyOfFiniteType (Z ↘ Spec (.of k)) := by
    change LocallyOfFiniteType (pullback.snd f (G.objects.left.fromSpecResidueField x))
    infer_instance
  exact AlgebraicGeometry.topologicalKrullDim_eq_topologicalKrullDimAt_of_groupScheme k Z p

private noncomputable def stabilizerFiberToSourceFiber
    {S : Scheme.{u}} (G : GroupoidScheme S) (x : G.objects.left) :
    ((stabilizer G).hom.fiber x) ⟶ G.source.left.fiber x := by
  let hs : stabilizerArrow G ≫ G.source.left = (stabilizer G).hom := by
    have h := congrArg Over.Hom.left
      (stabilizerArrowHom_source G (𝟙 (stabilizer G)))
    simpa [stabilizerArrowHom, stabilizerArrow] using h
  exact pullback.map (stabilizer G).hom (G.objects.left.fromSpecResidueField x)
    G.source.left (G.objects.left.fromSpecResidueField x) (stabilizerArrow G)
    (𝟙 _) (𝟙 _) hs.symm (by simp)

private theorem stabilizerFiberToSourceFiber_comp
    {S : Scheme.{u}} (G : GroupoidScheme S) (x : G.objects.left) :
    stabilizerFiberToSourceFiber G x ≫ G.source.left.fiberι x =
      (stabilizer G).hom.fiberι x ≫ stabilizerArrow G := by
  dsimp [stabilizerFiberToSourceFiber, Scheme.Hom.fiberι, Scheme.Hom.fiber,
    pullback.map]
  rw [pullback.lift_fst]

private theorem stabilizerFiberToSourceFiber_isEmbedding
    {S : Scheme.{u}} (G : GroupoidScheme S) (x : G.objects.left) :
    Topology.IsEmbedding (stabilizerFiberToSourceFiber G x) := by
  have hsource : Topology.IsEmbedding (G.source.left.fiberι x) :=
    (show IsPreimmersion (G.source.left.fiberι x) from inferInstance).isEmbedding
  have hcomp : Topology.IsEmbedding
      (stabilizerFiberToSourceFiber G x ≫ G.source.left.fiberι x) := by
    rw [stabilizerFiberToSourceFiber_comp]
    have : IsImmersion (stabilizerArrow G) := AlgebraicGeometry.stabilizerArrow_isImmersion G
    change Topology.IsEmbedding
      ((stabilizerArrow G) ∘ ((stabilizer G).hom.fiberι x))
    exact (show Topology.IsEmbedding (stabilizerArrow G) from
      (AlgebraicGeometry.stabilizerArrow_isImmersion G).isEmbedding).comp
        (show IsPreimmersion ((stabilizer G).hom.fiberι x) from inferInstance).isEmbedding
  exact hsource.of_comp_iff.mp hcomp

private theorem stabilizerFiber_dim_le_sourceFiber_localDim
    {S : Scheme.{u}} (G : GroupoidScheme S)
    [LocallyOfFinitePresentation G.source.left] (x : G.objects.left)
    (p : (stabilizer G).hom.fiber x) (q : G.source.left.fiber x)
    (hpq : stabilizerFiberToSourceFiber G x p = q) :
    topologicalKrullDim ((stabilizer G).hom.fiber x) ≤
      topologicalKrullDimAt (G.source.left.fiber x) q := by
  have hgrp := stabilizerFiber_dim_eq_localDim G x p
  have hle := topologicalKrullDimAt_le_of_isEmbedding
    (stabilizerFiberToSourceFiber_isEmbedding G x) p
  rw [hpq] at hle
  exact hgrp ▸ hle

/-- The identity section of the stabilizer maps `x` over `x`. -/
private theorem stabilizer_hom_stabilizerOne {S : Scheme.{u}} (G : GroupoidScheme S)
    (x : G.objects.left) : (stabilizer G).hom ((stabilizerOne G).left x) = x := by
  have h := (stabilizerOne G).w
  change (stabilizerOne G).left ≫ (stabilizer G).hom = 𝟙 _ at h
  exact congrArg (fun f ↦ f x) h

private noncomputable def stabilizerFiberIdentityPoint
    {S : Scheme.{u}} (G : GroupoidScheme S) (x : G.objects.left) :
    (stabilizer G).hom.fiber x :=
  stabilizer_hom_stabilizerOne G x ▸ (stabilizer G).hom.asFiber ((stabilizerOne G).left x)

private theorem stabilizerOne_arrow_eq_identity
    {S : Scheme.{u}} (G : GroupoidScheme S) :
    (stabilizerOne G).left ≫ stabilizerArrow G = G.identity.left := by
  have hh : (stabilizerOne G).left ≫ stabilizerArrow G =
      𝟙 G.objects.left ≫ G.identity.left :=
    congrArg Over.Hom.left (pullback.lift_fst _ _ _)
  simpa only [Category.id_comp] using hh

private theorem stabilizerFiberToSourceFiber_maps_identity
    {S : Scheme.{u}} (G : GroupoidScheme S) (x : G.objects.left) :
    stabilizerFiberToSourceFiber G x (stabilizerFiberIdentityPoint G x) =
      sourceFiberIdentity G x := by
  let a := (stabilizerOne G).left x
  have ha : (stabilizer G).hom a = x := stabilizer_hom_stabilizerOne G x
  let p : (stabilizer G).hom.fiber x := ha ▸ (stabilizer G).hom.asFiber a
  have hp : (stabilizer G).hom.fiberι x p = a :=
    DCAG.Flatness.fiberι_cast_asFiber _ a ha
  have hs : G.source.left (G.identity.left x) = x := by
    have he := congrArg Over.Hom.left G.source_identity
    change G.identity.left ≫ G.source.left = 𝟙 _ at he
    exact congrArg (fun f ↦ f x) he
  let q : G.source.left.fiber x := hs ▸ G.source.left.asFiber (G.identity.left x)
  have hq : G.source.left.fiberι x q = G.identity.left x :=
    DCAG.Flatness.fiberι_cast_asFiber _ (G.identity.left x) hs
  change stabilizerFiberToSourceFiber G x p = q
  apply (G.source.left.fiberι x).isEmbedding.injective
  change (stabilizerFiberToSourceFiber G x ≫ G.source.left.fiberι x) p =
    G.source.left.fiberι x q
  rw [stabilizerFiberToSourceFiber_comp]
  rw [Scheme.Hom.comp_apply, hp, hq]
  change ((stabilizerOne G).left ≫ stabilizerArrow G) x = G.identity.left x
  rw [stabilizerOne_arrow_eq_identity]

private theorem stabilizerFiber_dim_le_sourceFiberIdentity_localDim
    {S : Scheme.{u}} (G : GroupoidScheme S)
    [LocallyOfFinitePresentation G.source.left] (x : G.objects.left) :
    topologicalKrullDim ((stabilizer G).hom.fiber x) ≤
      topologicalKrullDimAt (G.source.left.fiber x) (sourceFiberIdentity G x) :=
  stabilizerFiber_dim_le_sourceFiber_localDim G x
    (stabilizerFiberIdentityPoint G x) (sourceFiberIdentity G x)
    (stabilizerFiberToSourceFiber_maps_identity G x)

private theorem stabilizerFiber_dim_lt_sourceFiberIdentity_localDim_of_ne
    {S : Scheme.{u}} (G : GroupoidScheme S)
    [LocallyOfFinitePresentation G.source.left] (x : G.objects.left)
    (hne : topologicalKrullDim ((stabilizer G).hom.fiber x) ≠
      topologicalKrullDimAt (G.source.left.fiber x) (sourceFiberIdentity G x)) :
    topologicalKrullDim ((stabilizer G).hom.fiber x) <
      topologicalKrullDimAt (G.source.left.fiber x) (sourceFiberIdentity G x) :=
  (stabilizerFiber_dim_le_sourceFiberIdentity_localDim G x).lt_of_ne hne

private theorem restrictionArrowsToArrows_isImmersion
    {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.objects) [IsImmersion g.left] :
    IsImmersion (restrictionArrowsToArrows G g).left := by
  change IsImmersion
    ((pullback.fst (pullback.snd g G.target) (pullback.fst G.source g)).left ≫
      (pullback.snd g G.target).left)
  have hg : IsImmersion ((Over.forget S).map g) := by
    change IsImmersion g.left
    infer_instance
  have htarget : IsImmersion (pullback.snd g G.target).left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      ((IsPullback.of_hasPullback g G.target).map (Over.forget S)) hg
  have hsource : IsImmersion (pullback.fst G.source g).left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      ((IsPullback.of_hasPullback G.source g).flip.map (Over.forget S)) hg
  have : IsImmersion (pullback.snd g G.target).left := htarget
  have : IsImmersion (pullback.fst G.source g).left := hsource
  have : IsImmersion
      (pullback.fst (pullback.snd g G.target) (pullback.fst G.source g)).left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      ((IsPullback.of_hasPullback (pullback.snd g G.target)
        (pullback.fst G.source g)).flip.map (Over.forget S)) hsource
  exact IsImmersion.comp _ _

private theorem restrictionMapArrows_isImmersion
    (D : SliceSituation) [IsImmersion D.g.left] :
    IsImmersion D.restriction.hom.mapArrows.left := by
  rw [D.restriction.mapArrows_eq]
  have heq : IsIso ((eqToHom D.restriction.arrows_eq).left) := by
    have h : IsIso ((Over.forget D.S).map (eqToHom D.restriction.arrows_eq)) := inferInstance
    change IsIso ((Over.forget D.S).map (eqToHom D.restriction.arrows_eq))
    exact h
  have : IsIso ((eqToHom D.restriction.arrows_eq).left) := heq
  have : IsOpenImmersion (eqToHom D.restriction.arrows_eq).left := by
    infer_instance
  have : IsImmersion (eqToHom D.restriction.arrows_eq).left := inferInstance
  have : IsImmersion
      (restrictionArrowsToArrows D.groupoid D.g).left :=
    restrictionArrowsToArrows_isImmersion D.groupoid D.g
  change IsImmersion
    ((eqToHom D.restriction.arrows_eq).left ≫
      (restrictionArrowsToArrows D.groupoid D.g).left)
  exact IsImmersion.comp _ _

private theorem exists_affine_open_nbhd_le {X : Scheme.{u}} (W : X.Opens) (x : X)
    (hx : x ∈ W) :
    ∃ V : X.Opens, IsAffine V.toScheme ∧ x ∈ V ∧ V ≤ W := by
  obtain ⟨V, hV, hxV, hVW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx W.2
  rcases hV with ⟨V, hV, rfl⟩
  exact ⟨V, hV, hxV, hVW⟩

private theorem sourceFiberIdentity_has_finite_dimension_bound
    {S : Scheme.{u}} (G : GroupoidScheme S)
    [LocallyOfFinitePresentation G.source.left] (x : G.objects.left) :
    ∃ n : ℕ, topologicalKrullDimAt (G.source.left.fiber x)
      (sourceFiberIdentity G x) ≤ (n : WithBot ℕ∞) := by
  let k := G.objects.left.residueField x
  let f := G.source.left.fiberToSpecResidueField x
  have : LocallyOfFiniteType f := by
    change LocallyOfFiniteType
      (pullback.snd G.source.left (G.objects.left.fromSpecResidueField x))
    infer_instance
  exact exists_topologicalKrullDimAt_le (G.source.left.fiber x) k f
    (sourceFiberIdentity G x)

private theorem dimension_lt_nat_of_add_one_eq {a b : WithBot ℕ∞} {n : ℕ}
    (hab : a + 1 = b) (hb : b ≤ (n : WithBot ℕ∞)) : a < n := by
  apply (ENat.WithBot.add_one_le_natCast_iff).mp
  rw [hab]
  exact hb

/-- A Cohen–Macaulay morphism is flat. -/
@[stacks 045R "flatness of a Cohen-Macaulay morphism"]
theorem flat_of_isCohenMacaulay {X Y : Scheme.{u}}
    (f : X ⟶ Y) (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y))
    (hcm : Scheme.Hom.IsCohenMacaulay f hf) : Flat f := by
  rw [Flat.iff_flat_stalkMap]
  intro x
  exact hcm x |>.1

private theorem source_flat_of_isCohenMacaulay {S : Scheme.{u}}
    (G : GroupoidScheme S)
    (hs : ∃ hf : ∀ y : G.objects.left,
      IsLocallyNoetherian (G.source.left.fiber y),
      Scheme.Hom.IsCohenMacaulay G.source.left hf) : Flat G.source.left := by
  rcases hs with ⟨hf, hcm⟩
  exact flat_of_isCohenMacaulay G.source.left hf hcm

private theorem target_flat_of_isCohenMacaulay {S : Scheme.{u}}
    (G : GroupoidScheme S)
    (ht : ∃ hf : ∀ y : G.objects.left,
      IsLocallyNoetherian (G.target.left.fiber y),
      Scheme.Hom.IsCohenMacaulay G.target.left hf) : Flat G.target.left := by
  rcases ht with ⟨hf, hcm⟩
  exact flat_of_isCohenMacaulay G.target.left hf hcm

private abbrev cohenMacaulayLocallyOfFinitePresentation : MorphismProperty Scheme.{u} :=
  (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) ⊓
    cohenMacaulayWithLocallyNoetherianFibers

private theorem cohenMacaulayLocallyOfFinitePresentation_baseChange :
    cohenMacaulayLocallyOfFinitePresentation.{u}.IsStableUnderBaseChange := by
  let : (cohenMacaulayWithLocallyNoetherianFibers :
      MorphismProperty Scheme.{u}).RespectsIso :=
    AlgebraicGeometry.cohenMacaulayWithLocallyNoetherianFibers_isLocalAtTarget_fppf.toRespects
  let : MorphismProperty.RespectsIso
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    @MorphismProperty.IsStableUnderBaseChange.respectsIso _ _ _
      locallyOfFinitePresentation_isStableUnderBaseChange
  have : cohenMacaulayLocallyOfFinitePresentation.{u}.RespectsIso :=
    MorphismProperty.RespectsIso.inf (@LocallyOfFinitePresentation)
      cohenMacaulayWithLocallyNoetherianFibers
  apply MorphismProperty.IsStableUnderBaseChange.of_forall_exists_isPullback
  intro X Y Z f g _ hg
  have : LocallyOfFinitePresentation g := hg.1
  have : Flat g := flat_of_isCohenMacaulay g hg.2.choose hg.2.choose_spec
  refine ⟨pullback g f, pullback.snd g f, pullback.fst g f,
    (IsPullback.of_hasPullback g f).flip, inferInstance, ?_⟩
  refine ⟨isLocallyNoetherian_fiber_of_locallyOfFiniteType (pullback.snd g f), ?_⟩
  intro x
  exact (Set.ext_iff.mp
    (AlgebraicGeometry.isCohenMacaulayAt_pullback_locus g f) x).mpr
      (hg.2.choose_spec ((pullback.fst g f) x))

private theorem cohenMacaulayLocallyOfFinitePresentation_comp
    {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : cohenMacaulayLocallyOfFinitePresentation f)
    (hg : cohenMacaulayLocallyOfFinitePresentation g) :
    cohenMacaulayLocallyOfFinitePresentation (f ≫ g) := by
  have : LocallyOfFinitePresentation f := hf.1
  have : LocallyOfFinitePresentation g := hg.1
  refine ⟨inferInstance, isLocallyNoetherian_fiber_of_locallyOfFiniteType (f ≫ g), ?_⟩
  exact AlgebraicGeometry.isCohenMacaulay_comp f g hf.2.choose hg.2.choose _
    hf.2.choose_spec hg.2.choose_spec

private theorem restrictedGroupoid_cohenMacaulayLocallyOfFinitePresentation
    (D : SliceSituation.{u})
    (h : cohenMacaulayLocallyOfFinitePresentation D.sourceMap.left) :
    cohenMacaulayLocallyOfFinitePresentation D.restrictedGroupoid.source.left ∧
      cohenMacaulayLocallyOfFinitePresentation D.restrictedGroupoid.target.left := by
  let := cohenMacaulayLocallyOfFinitePresentation_baseChange.{u}
  exact ⟨AlgebraicGeometry.restriction_source_mem D.groupoid D.g D.restriction _ h,
    AlgebraicGeometry.restriction_target_mem D.groupoid D.g D.restriction _ h⟩

/-- `f` is Cohen–Macaulay at a point of an open `V` if and only if its restriction to `V` is. -/
private lemma isCohenMacaulayAt_opensι_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (V : X.Opens)
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y))
    (hV : ∀ y : Y, IsLocallyNoetherian ((V.ι ≫ f).fiber y)) (x : V.toScheme) :
    Scheme.Hom.IsCohenMacaulayAt f hf (V.ι x) ↔ Scheme.Hom.IsCohenMacaulayAt (V.ι ≫ f) hV x :=
  isCohenMacaulayAt_iff_of_comp_eq f (V.ι ≫ f) V.ι (𝟙 Y) (Category.comp_id _).symm hf hV x

private lemma isOpen_cohenMacaulayLocus {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f]
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y)) :
    IsOpen {x : X | Scheme.Hom.IsCohenMacaulayAt f hf x} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  let V : X.Opens := ⟨_, isOpen_setOf_isFlatAt f⟩
  have : Flat (V.ι ≫ f) := flat_of_subset_setOf_isFlatAt f V le_rfl
  have key := isCohenMacaulayAt_opensι_iff f V hf
    (isLocallyNoetherian_fiber_of_locallyOfFiniteType (V.ι ≫ f))
  refine ⟨V.ι '' {z | _}, ?_,
    V.ι.isOpenEmbedding.isOpenMap _ (isOpen_setOf_isCohenMacaulayAt (V.ι ≫ f)),
    ⟨⟨x, hx.1⟩, (key _).mp hx, rfl⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (key z).mpr hz

private theorem exists_open_cm_near_point
    (D : FlatLocallyFinitelyPresentedGroupoidSituation)
    (x : D.fiberProduct)
    (hf : ∀ y : D.groupoid.objects.left, IsLocallyNoetherian (D.h.fiber y))
    (hcm : Scheme.Hom.IsCohenMacaulayAt D.h hf x) :
    ∃ W : D.U'.Opens,
      (pullback.fst D.g D.groupoid.target.left) x ∈ W ∧
      ∃ hfW : ∀ y : D.groupoid.objects.left,
        IsLocallyNoetherian ((((pullback.fst D.g D.groupoid.target.left) ⁻¹ᵁ W).ι ≫ D.h).fiber y),
        Scheme.Hom.IsCohenMacaulay
          (((pullback.fst D.g D.groupoid.target.left) ⁻¹ᵁ W).ι ≫ D.h) hfW := by
  have : LocallyOfFinitePresentation D.h := by
    change LocallyOfFinitePresentation
      (pullback.snd D.g D.groupoid.target.left ≫ D.groupoid.source.left)
    infer_instance
  let V : D.fiberProduct.Opens := ⟨_, isOpen_cohenMacaulayLocus D.h hf⟩
  have hV := isLocallyNoetherian_fiber_of_locallyOfFiniteType (V.ι ≫ D.h)
  obtain ⟨W, hW⟩ := exists_open_with_preimage_maximal_cohenMacaulayLocus D
  have hVW : V ≤ _ := hW.2 ⟨hV, fun z ↦ (isCohenMacaulayAt_opensι_iff D.h V hf hV z).mp z.2⟩
  exact ⟨W, hVW hcm, hW.1⟩

private theorem openImmersion_cohenMacaulayLocallyOfFinitePresentation
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    cohenMacaulayLocallyOfFinitePresentation f :=
  ⟨inferInstance, isLocallyNoetherian_fiber_of_locallyOfFiniteType f,
    Scheme.Hom.isCohenMacaulayAt_of_isOpenImmersion f _⟩

/-- Let `k : X ⟶ X'` be an open immersion into an open `V` on which `h` is Cohen–Macaulay and
locally of finite presentation.  Then so is `k ≫ h`. -/
private theorem cohenMacaulayLocallyOfFinitePresentation_of_range_subset {X X' Y : Scheme.{u}}
    (k : X ⟶ X') [IsOpenImmersion k] (V : X'.Opens) (hk : Set.range k ⊆ V) (h : X' ⟶ Y)
    (H : cohenMacaulayLocallyOfFinitePresentation (V.ι ≫ h)) :
    cohenMacaulayLocallyOfFinitePresentation (k ≫ h) := by
  let r := IsOpenImmersion.lift V.ι k (by simpa only [Scheme.Opens.range_ι] using hk)
  have hr : r ≫ V.ι = k := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (r ≫ V.ι) := by
    rw [hr]
    infer_instance
  have : IsOpenImmersion r := IsOpenImmersion.of_comp r V.ι
  have h' := cohenMacaulayLocallyOfFinitePresentation_comp
    (openImmersion_cohenMacaulayLocallyOfFinitePresentation r) H
  rwa [← Category.assoc, hr] at h'

private noncomputable abbrev cohenMacaulayFlatSituation
    {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.objects)
    [LocallyOfFinitePresentation G.source.left]
    [LocallyOfFinitePresentation G.target.left]
    [LocallyOfFinitePresentation g.left]
    (hs : ∃ hf : ∀ y : G.objects.left,
      IsLocallyNoetherian (G.source.left.fiber y),
      Scheme.Hom.IsCohenMacaulay G.source.left hf)
    (ht : ∃ hf : ∀ y : G.objects.left,
      IsLocallyNoetherian (G.target.left.fiber y),
      Scheme.Hom.IsCohenMacaulay G.target.left hf) :
    FlatLocallyFinitelyPresentedGroupoidSituation := by
  have : Flat G.source.left := source_flat_of_isCohenMacaulay G hs
  have : Flat G.target.left := target_flat_of_isCohenMacaulay G ht
  exact ⟨S, G, U'.left, g.left⟩

private theorem exists_open_cohenMacaulay_slice
    (D : SliceSituation.{u})
    [LocallyOfFinitePresentation D.g.left]
    [LocallyOfFinitePresentation D.groupoid.source.left]
    [LocallyOfFinitePresentation D.groupoid.target.left]
    (hs : ∃ hf : ∀ y : D.groupoid.objects.left,
      IsLocallyNoetherian (D.groupoid.source.left.fiber y),
      Scheme.Hom.IsCohenMacaulay D.groupoid.source.left hf)
    (ht : ∃ hf : ∀ y : D.groupoid.objects.left,
      IsLocallyNoetherian (D.groupoid.target.left.fiber y),
      Scheme.Hom.IsCohenMacaulay D.groupoid.target.left hf)
    (x : D.arrowSource.left)
    (hx : (pullback.fst D.g D.groupoid.target).left x = D.u')
    (hf : ∀ y : D.groupoid.objects.left,
      IsLocallyNoetherian (D.sourceMap.left.fiber y))
    (hcm : Scheme.Hom.IsCohenMacaulayAt D.sourceMap.left hf x) :
    ∃ W : D.U'.left.Opens, D.u' ∈ W ∧
      cohenMacaulayLocallyOfFinitePresentation
        ((((pullback.fst D.g D.groupoid.target).left) ⁻¹ᵁ W).ι ≫ D.sourceMap.left) := by
  let A := cohenMacaulayFlatSituation D.groupoid D.g hs ht
  let e : D.arrowSource.left ≅ A.fiberProduct :=
    PreservesPullback.iso (Over.forget D.S) D.g D.groupoid.target
  have : LocallyOfFinitePresentation A.h := inferInstanceAs (LocallyOfFinitePresentation
    (pullback.snd D.g.left D.groupoid.target.left ≫ D.groupoid.source.left))
  have he : e.hom ≫ A.h = D.sourceMap.left := (Category.assoc _ _ _).symm.trans <|
    congrArg (· ≫ D.groupoid.source.left)
      (PreservesPullback.iso_hom_snd (Over.forget D.S) D.g D.groupoid.target)
  have hep : e.hom ≫ pullback.fst D.g.left D.groupoid.target.left =
      (pullback.fst D.g D.groupoid.target).left :=
    PreservesPullback.iso_hom_fst (Over.forget D.S) D.g D.groupoid.target
  have hfA := isLocallyNoetherian_fiber_of_locallyOfFiniteType A.h
  obtain ⟨W, hxW, hW⟩ := exists_open_cm_near_point A (e.hom x) hfA <|
    (isCohenMacaulayAt_iff_of_comp_eq A.h D.sourceMap.left e.hom (𝟙 _)
      (he.trans (Category.comp_id _).symm) hfA hf x).mpr hcm
  have hW' (z : D.arrowSource.left) (hz : (pullback.fst D.g D.groupoid.target).left z ∈ W) :
      e.hom z ∈ (pullback.fst A.g A.groupoid.target.left) ⁻¹ᵁ W :=
    show (e.hom ≫ pullback.fst D.g.left D.groupoid.target.left) z ∈ W from hep ▸ hz
  refine ⟨W, hx ▸ (congrArg (· x ∈ W) hep).mp hxW, ?_⟩
  let V := (pullback.fst D.g D.groupoid.target).left ⁻¹ᵁ W
  have h : (V.ι ≫ e.hom) ≫ A.h = V.ι ≫ D.sourceMap.left :=
    (Category.assoc _ _ _).trans (congrArg (V.ι ≫ ·) he)
  have : IsOpenImmersion (V.ι ≫ e.hom) :=
    MorphismProperty.comp_mem _ _ _ inferInstance (IsOpenImmersion.of_isIso e.hom)
  rw [← h]
  refine cohenMacaulayLocallyOfFinitePresentation_of_range_subset (V.ι ≫ e.hom)
    ((pullback.fst A.g A.groupoid.target.left) ⁻¹ᵁ W) ?_ A.h
    ⟨locallyOfFinitePresentation_comp _ _, hW⟩
  rintro _ ⟨z, rfl⟩
  exact hW' _ z.2

private theorem pullback_comp_left_square {C : Type*} [Category C] [HasPullbacks C]
    {U V R X : C} (g : U ⟶ X) (t : R ⟶ X) (j : V ⟶ U) :
    let q := pullback.lift (pullback.fst (j ≫ g) t ≫ j)
      (pullback.snd (j ≫ g) t) (by simp [Category.assoc, pullback.condition])
    IsPullback q (pullback.fst (j ≫ g) t) (pullback.fst g t) j := by
  dsimp
  apply IsPullback.of_right (h₁₂ := pullback.snd g t) (h₂₂ := g)
    (s := by simpa only [pullback.lift_snd] using
      (IsPullback.of_hasPullback (j ≫ g) t).flip)
    (t := (IsPullback.of_hasPullback g t).flip)
  exact pullback.lift_fst _ _ _

private theorem cohenMacaulay_sourceMap_open_refinement (D : SliceSituation.{u})
    {U'' : Over D.S} (j : U'' ⟶ D.U') [IsOpenImmersion j.left]
    (W : D.U'.left.Opens) (hjW : Set.range j.left ⊆ W)
    (hW : cohenMacaulayLocallyOfFinitePresentation
      ((((pullback.fst D.g D.groupoid.target).left) ⁻¹ᵁ W).ι ≫ D.sourceMap.left)) :
    cohenMacaulayLocallyOfFinitePresentation
      ((pullback.snd (j ≫ D.g) D.groupoid.target ≫ D.groupoid.source).left) := by
  let q : pullback (j ≫ D.g) D.groupoid.target ⟶ pullback D.g D.groupoid.target :=
    pullback.lift (pullback.fst (j ≫ D.g) D.groupoid.target ≫ j)
      (pullback.snd (j ≫ D.g) D.groupoid.target)
      (by simp [Category.assoc, pullback.condition])
  have hq : IsPullback q (pullback.fst (j ≫ D.g) D.groupoid.target)
      (pullback.fst D.g D.groupoid.target) j :=
    pullback_comp_left_square D.g D.groupoid.target j
  have : IsOpenImmersion q.left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (hq.flip.map (Over.forget D.S)) (inferInstance : IsOpenImmersion j.left)
  have hqs : q ≫ D.sourceMap = pullback.snd (j ≫ D.g) D.groupoid.target ≫ D.groupoid.source :=
    pullback.lift_snd_assoc _ _ _ _
  rw [← hqs]
  refine cohenMacaulayLocallyOfFinitePresentation_of_range_subset q.left _ ?_ D.sourceMap.left hW
  rintro _ ⟨z, rfl⟩
  change (q ≫ pullback.fst D.g D.groupoid.target).left z ∈ W
  rw [hq.w]
  exact hjW ⟨_, rfl⟩

private theorem isFiniteTypePoint_of_immersion {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsImmersion f] (x : X)
    (hx : AlgebraicGeometry.IsFiniteTypePoint (f x)) :
    AlgebraicGeometry.IsFiniteTypePoint x := by
  have hres : Function.Surjective (f.residueFieldMap x) := by
    have h := (X.residue_surjective x).comp (f.stalkMap_surjective x)
    change Function.Surjective (f.stalkMap x ≫ X.residue x) at h
    rw [← Scheme.residue_residueFieldMap] at h
    intro z
    obtain ⟨b, hb⟩ := h z
    exact ⟨Y.residue (f x) b, hb⟩
  have : IsIso (f.residueFieldMap x) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨(f.residueFieldMap x).hom.injective, hres⟩
  have : LocallyOfFiniteType (Y.fromSpecResidueField (f x)) := hx.1
  have : LocallyOfFiniteType (X.fromSpecResidueField x ≫ f) := by
    rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    infer_instance
  have : LocallyOfFiniteType (X.fromSpecResidueField x) :=
    locallyOfFiniteType_of_comp (X.fromSpecResidueField x) f
  exact ((AlgebraicGeometry.finiteType_specField_tfae (X.fromSpecResidueField x)).out 2 1).mp
    (inferInstance : LocallyOfFiniteType (X.fromSpecResidueField x))

section

private lemma fiber_localDim_le {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (h : a ≫ f' = f ≫ b) (ha : Topology.IsEmbedding a)
    (y : Y) (y' : Y') (hy : b y = y')
    (p : f.fiber y) (q : f'.fiber y')
    (hp : a (f.fiberι y p) = f'.fiberι y' q) :
    topologicalKrullDimAt (f.fiber y) p ≤ topologicalKrullDimAt (f'.fiber y') q := by
  let F : f.fiber y → f' ⁻¹' {y'} := fun z ↦
    ⟨a (f.fiberι y z), by
      change (a ≫ f') (f.fiberι y z) = y'
      rw [h, Scheme.Hom.comp_apply]
      exact (congrArg b (f.fiberHomeo y z).2).trans hy⟩
  have hF : Topology.IsEmbedding F :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
      (ha.comp (f.fiberι y).isEmbedding)
  have hq : F p = f'.fiberHomeo y' q := Subtype.ext hp
  have hle := topologicalKrullDimAt_le_of_isEmbedding hF p
  rw [hq, ← topologicalKrullDimAt_eq_of_homeomorph (f'.fiberHomeo y') q] at hle
  exact hle

private lemma fiber_localDim_eq {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y')
    [IsIso a] [IsIso b] (h : a ≫ f' = f ≫ b)
    (y : Y) (y' : Y') (hy : b y = y')
    (p : f.fiber y) (q : f'.fiber y')
    (hp : a (f.fiberι y p) = f'.fiberι y' q) :
    topologicalKrullDimAt (f.fiber y) p = topologicalKrullDimAt (f'.fiber y') q := by
  apply le_antisymm (fiber_localDim_le f f' a b h a.homeomorph.isEmbedding y y' hy p q hp)
  apply fiber_localDim_le f' f (inv a) (inv b) ?_
    (inv a).homeomorph.isEmbedding y' y ?_ q p ?_
  · apply (cancel_mono b).mp
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← h, IsIso.inv_hom_id_assoc]
  · exact (congrArg (inv b) hy).symm.trans
      (congrArg (fun k : Y ⟶ Y ↦ k y) (IsIso.hom_inv_id b))
  · exact (congrArg (inv a) hp).symm.trans
      (congrArg (fun k : X ⟶ X ↦ k (f.fiberι y p)) (IsIso.hom_inv_id a))

private lemma restriction_target_arrow {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.objects) :
    restrictionTarget G g ≫ g = restrictionArrowsToArrows G g ≫ G.target :=
  (GroupoidScheme.restriction_condition' G g).symm

private noncomputable def restrictionLift {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' T : Over S} (g : U' ⟶ G.objects) (s t : T ⟶ U') (a : T ⟶ G.arrows)
    (hs : s ≫ g = a ≫ G.source) (ht : t ≫ g = a ≫ G.target) :
    T ⟶ restrictionArrows G g :=
  pullback.lift (pullback.lift t a ht) (pullback.lift a s hs.symm)
    ((pullback.lift_snd _ _ _).trans (pullback.lift_fst _ _ _).symm)

private lemma restrictionLift_source {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' T : Over S} (g : U' ⟶ G.objects) (s t : T ⟶ U') (a : T ⟶ G.arrows)
    (hs : s ≫ g = a ≫ G.source) (ht : t ≫ g = a ≫ G.target) :
    restrictionLift G g s t a hs ht ≫ restrictionSource G g = s :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.snd G.source g) (pullback.lift_snd _ _ _)).trans
      (pullback.lift_snd _ _ _))

private lemma restrictionLift_arrow {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' T : Over S} (g : U' ⟶ G.objects) (s t : T ⟶ U') (a : T ⟶ G.arrows)
    (hs : s ≫ g = a ≫ G.source) (ht : t ≫ g = a ≫ G.target) :
    restrictionLift G g s t a hs ht ≫ restrictionArrowsToArrows G g = a :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.snd g G.target) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_snd _ _ _))

private lemma restrictedObjectPoint_map (D : SliceSituation.{u}) :
    (eqToHom D.restriction.objects_eq).left D.restrictedObjectPoint = D.u' := by
  change ((eqToHom D.restriction.objects_eq.symm ≫
    eqToHom D.restriction.objects_eq).left) D.u' = D.u'
  simp

private lemma restriction_fiber_dim_eq (D : SliceSituation.{u}) [IsImmersion D.g.left] :
    topologicalKrullDimAt (D.restrictedGroupoid.source.left.fiber D.restrictedObjectPoint)
        (sourceFiberIdentity D.restrictedGroupoid D.restrictedObjectPoint) =
      topologicalKrullDimAt D.restrictedSourceFiber
        D.sliceIdentityPoints.restrictedSourceIdentity := by
  let eA : D.restrictedGroupoid.arrows.left ≅ (restrictionArrows D.groupoid D.g).left :=
    (Over.forget D.S).mapIso (eqToIso D.restriction.arrows_eq)
  let eO : D.restrictedGroupoid.objects.left ≅ D.U'.left :=
    (Over.forget D.S).mapIso (eqToIso D.restriction.objects_eq)
  have hsource : eA.hom ≫ D.restrictedSource =
      D.restrictedGroupoid.source.left ≫ eO.hom := by
    have h := congrArg (fun f ↦ (f ≫ eqToHom D.restriction.objects_eq).left)
      D.restriction.source_eq
    simpa [Category.assoc, eA, eO, SliceSituation.restrictedSource,
      SliceSituation.restrictedGroupoid] using h.symm
  apply fiber_localDim_eq _ _ eA.hom eO.hom hsource
    _ _ (restrictedObjectPoint_map D)
  apply (restrictionArrowsToArrows_isImmersion D.groupoid D.g).isEmbedding.injective
  rw [D.sliceIdentityPoints.restrictedSourceIdentity_fiberι,
    D.sliceIdentityPoints.restrictedIdentity_arrow]
  rw [show D.restrictedGroupoid.source.left.fiberι D.restrictedObjectPoint
      (sourceFiberIdentity D.restrictedGroupoid D.restrictedObjectPoint) =
      D.restrictedGroupoid.identity.left D.restrictedObjectPoint from
        DCAG.Flatness.fiberι_cast_asFiber _ _ _]
  change ((D.restriction.groupoid.identity ≫ eqToHom D.restriction.arrows_eq ≫
    restrictionArrowsToArrows D.groupoid D.g).left) D.restrictedObjectPoint = _
  rw [← D.restriction.mapArrows_eq]
  rw [← D.restriction.hom.map_identity, D.restriction.mapObjects_eq]
  change D.groupoid.identity.left
    (D.g.left ((eqToHom D.restriction.objects_eq).left D.restrictedObjectPoint)) = _
  rw [restrictedObjectPoint_map, D.mapsTo]

private lemma refinement_dim_le (D : SliceSituation.{u}) [IsImmersion D.g.left]
    {V : Over D.S} (j : V ⟶ D.U') [IsImmersion j.left] (v : V.left)
    (hv : j.left v = D.u') :
    let E : SliceSituation := ⟨D.S, D.groupoid, V, j ≫ D.g, D.u, v,
      (congrArg D.g.left hv).trans D.mapsTo⟩
    topologicalKrullDimAt E.restrictedSourceFiber
        E.sliceIdentityPoints.restrictedSourceIdentity ≤
      topologicalKrullDimAt D.restrictedSourceFiber
        D.sliceIdentityPoints.restrictedSourceIdentity := by
  intro E
  let a := restrictionArrowsToArrows D.groupoid (j ≫ D.g)
  let s := restrictionSource D.groupoid (j ≫ D.g)
  let t := restrictionTarget D.groupoid (j ≫ D.g)
  have hs : (s ≫ j) ≫ D.g = a ≫ D.groupoid.source :=
    (Category.assoc _ _ _).trans (GroupoidScheme.restriction_condition _ _)
  have ht : (t ≫ j) ≫ D.g = a ≫ D.groupoid.target :=
    (Category.assoc _ _ _).trans (restriction_target_arrow _ _)
  let l := restrictionLift D.groupoid D.g (s ≫ j) (t ≫ j) a hs ht
  have hl : l ≫ restrictionArrowsToArrows D.groupoid D.g = a :=
    restrictionLift_arrow _ _ _ _ _ _ _
  have hls : l ≫ restrictionSource D.groupoid D.g = s ≫ j :=
    restrictionLift_source _ _ _ _ _ _ _
  have : IsImmersion (j ≫ D.g).left := IsImmersion.comp j.left D.g.left
  have hem : Topology.IsEmbedding l.left := by
    apply (restrictionArrowsToArrows_isImmersion D.groupoid D.g).isEmbedding.of_comp_iff.mp
    change Topology.IsEmbedding (l ≫ restrictionArrowsToArrows D.groupoid D.g).left
    rw [hl]
    exact (restrictionArrowsToArrows_isImmersion D.groupoid (j ≫ D.g)).isEmbedding
  apply fiber_localDim_le E.restrictedSource D.restrictedSource l.left j.left
    (congrArg Over.Hom.left hls) hem v D.u' hv
  apply (restrictionArrowsToArrows_isImmersion D.groupoid D.g).isEmbedding.injective
  rw [D.sliceIdentityPoints.restrictedSourceIdentity_fiberι,
    D.sliceIdentityPoints.restrictedIdentity_arrow,
    E.sliceIdentityPoints.restrictedSourceIdentity_fiberι]
  change ((l ≫ restrictionArrowsToArrows D.groupoid D.g).left)
    E.sliceIdentityPoints.restrictedIdentity = _
  rw [hl]
  exact E.sliceIdentityPoints.restrictedIdentity_arrow

private lemma exists_restriction_lift {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' T : Over S} (g : U' ⟶ G.objects) (R : GroupoidScheme.Restriction G g)
    (s t : T ⟶ R.groupoid.objects) (a : T ⟶ G.arrows)
    (hs : a ≫ G.source = s ≫ R.hom.mapObjects)
    (ht : a ≫ G.target = t ≫ R.hom.mapObjects) :
    ∃ l : T ⟶ R.groupoid.arrows,
      l ≫ R.groupoid.source = s ∧ l ≫ R.groupoid.target = t ∧
        l ≫ R.hom.mapArrows = a := by
  let e := Classical.choice (R.evaluation_fullyFaithful T)
  let f : (R.hom.evaluation T).obj s ⟶ (R.hom.evaluation T).obj t := ⟨a, hs, ht⟩
  let l := e.preimage f
  exact ⟨l.arrow, l.source_eq, l.target_eq,
    congrArg GroupoidScheme.EvaluationHom.arrow (e.map_preimage f)⟩

private lemma restriction_mapObjects_point (D : SliceSituation.{u}) :
    D.restriction.hom.mapObjects.left D.restrictedObjectPoint = D.u := by
  rw [D.restriction.mapObjects_eq]
  change D.g.left ((eqToHom D.restriction.objects_eq).left D.restrictedObjectPoint) = D.u
  rw [restrictedObjectPoint_map, D.mapsTo]

/-- The map on objects of the restriction along an immersion is an immersion. -/
private lemma restriction_mapObjects_isImmersion (D : SliceSituation.{u}) [IsImmersion D.g.left] :
    IsImmersion D.restriction.hom.mapObjects.left := by
  let eO : D.restrictedGroupoid.objects.left ≅ D.U'.left :=
    (Over.forget D.S).mapIso (eqToIso D.restriction.objects_eq)
  rw [D.restriction.mapObjects_eq]
  exact IsImmersion.comp eO.hom D.g.left

/-- The arrows of the restriction along `j ≫ g` map to those of the restriction along `j` of the
restriction along `g`. -/
private lemma exists_restrictionArrows_lift (D : SliceSituation.{u}) {V : Over D.S}
    (j : V ⟶ D.restrictedGroupoid.objects) :
    ∃ m : restrictionArrows D.groupoid (j ≫ D.restriction.hom.mapObjects) ⟶
        restrictionArrows D.restrictedGroupoid j,
      m ≫ restrictionSource D.restrictedGroupoid j =
          restrictionSource D.groupoid (j ≫ D.restriction.hom.mapObjects) ∧
        m ≫ restrictionArrowsToArrows D.restrictedGroupoid j ≫ D.restriction.hom.mapArrows =
          restrictionArrowsToArrows D.groupoid (j ≫ D.restriction.hom.mapObjects) := by
  let g := j ≫ D.restriction.hom.mapObjects
  obtain ⟨l, hls, hlt, hla⟩ := exists_restriction_lift D.groupoid D.g D.restriction
    (restrictionSource D.groupoid g ≫ j) (restrictionTarget D.groupoid g ≫ j)
    (restrictionArrowsToArrows D.groupoid g)
    ((GroupoidScheme.restriction_condition D.groupoid g).symm.trans (Category.assoc _ _ _).symm)
    ((restriction_target_arrow D.groupoid g).symm.trans (Category.assoc _ _ _).symm)
  exact ⟨restrictionLift D.restrictedGroupoid j _ _ l hls.symm hlt.symm,
    restrictionLift_source _ _ _ _ _ _ _, (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ D.restriction.hom.mapArrows)
        (restrictionLift_arrow _ _ _ _ _ _ _)).trans hla)⟩

private lemma restriction_mapArrows_identity (D : SliceSituation.{u}) :
    D.restriction.hom.mapArrows.left
      (D.restrictedGroupoid.identity.left D.restrictedObjectPoint) =
        D.groupoid.identity.left D.u := by
  change (D.restriction.groupoid.identity ≫ D.restriction.hom.mapArrows).left
    D.restrictedObjectPoint = _
  rw [← D.restriction.hom.map_identity]
  exact congrArg D.groupoid.identity.left (restriction_mapObjects_point D)

private lemma composite_restriction_dim_le (D : SliceSituation.{u})
    [IsImmersion D.g.left] {V : Over D.S}
    (j : V ⟶ D.restrictedGroupoid.objects) [IsImmersion j.left]
    (v : V.left) (hv : j.left v = D.restrictedObjectPoint) :
    let E : SliceSituation := ⟨D.S, D.restrictedGroupoid, V, j,
      D.restrictedObjectPoint, v, hv⟩
    let K : SliceSituation := ⟨D.S, D.groupoid, V,
      j ≫ D.restriction.hom.mapObjects, D.u, v,
      (congrArg D.restriction.hom.mapObjects.left hv).trans
        (restriction_mapObjects_point D)⟩
    topologicalKrullDimAt K.restrictedSourceFiber
        K.sliceIdentityPoints.restrictedSourceIdentity ≤
      topologicalKrullDimAt E.restrictedSourceFiber
        E.sliceIdentityPoints.restrictedSourceIdentity := by
  intro E K
  obtain ⟨m, hms, hma⟩ := exists_restrictionArrows_lift D j
  have himo := restriction_mapObjects_isImmersion D
  have : IsImmersion K.g.left :=
    @IsImmersion.comp _ _ _ j.left D.restriction.hom.mapObjects.left inferInstance himo
  have ht : Topology.IsEmbedding (restrictionArrowsToArrows D.restrictedGroupoid j ≫
      D.restriction.hom.mapArrows).left :=
    (restrictionMapArrows_isImmersion D).isEmbedding.comp
      (restrictionArrowsToArrows_isImmersion D.restrictedGroupoid j).isEmbedding
  have hm : Topology.IsEmbedding m.left := by
    apply ht.of_comp_iff.mp
    change Topology.IsEmbedding (m ≫ restrictionArrowsToArrows D.restrictedGroupoid j ≫
      D.restriction.hom.mapArrows).left
    rw [hma]
    exact (restrictionArrowsToArrows_isImmersion D.groupoid K.g).isEmbedding
  apply fiber_localDim_le K.restrictedSource E.restrictedSource m.left (𝟙 V.left)
    ((congrArg Over.Hom.left hms).trans (Category.comp_id _).symm) hm v v rfl
  apply ht.injective
  rw [K.sliceIdentityPoints.restrictedSourceIdentity_fiberι,
    E.sliceIdentityPoints.restrictedSourceIdentity_fiberι]
  refine (congrArg (fun k ↦ k.left K.sliceIdentityPoints.restrictedIdentity) hma).trans
    (K.sliceIdentityPoints.restrictedIdentity_arrow.trans ?_)
  exact ((congrArg D.restriction.hom.mapArrows.left
    E.sliceIdentityPoints.restrictedIdentity_arrow).trans (restriction_mapArrows_identity D)).symm

private lemma cohenMacaulay_secondSourceMap (D : SliceSituation.{u}) {V : Over D.S}
    (j : V ⟶ D.restriction.groupoid.objects)
    (hj : cohenMacaulayLocallyOfFinitePresentation
      (pullback.snd j D.restriction.groupoid.target ≫ D.restriction.groupoid.source).left) :
    cohenMacaulayLocallyOfFinitePresentation
      (secondSourceMap D.groupoid D.g (j ≫ eqToHom D.restriction.objects_eq)).left := by
  have := cohenMacaulayLocallyOfFinitePresentation_baseChange.{u}
  let o := eqToHom D.restriction.objects_eq
  let a := eqToHom D.restriction.arrows_eq
  have hs : a ≫ restrictionSource D.groupoid D.g = D.restriction.groupoid.source ≫ o := by
    rw [D.restriction.source_eq]
    simp [a, o]
  have ht : D.restriction.groupoid.target ≫ o = a ≫ restrictionTarget D.groupoid D.g := by
    rw [D.restriction.target_eq]
    simp [a, o]
  let q : pullback j D.restriction.groupoid.target ⟶
      pullback (j ≫ o) (restrictionTarget D.groupoid D.g) :=
    pullback.map _ _ _ _ (𝟙 _) a o (Category.id_comp _).symm ht
  have : IsIso q := pullback.map_isIso _ _ _ _ _ _ _ _ _
  have : IsIso q.left := inferInstanceAs (IsIso ((Over.forget D.S).map q))
  have : IsIso o.left := inferInstanceAs (IsIso ((Over.forget D.S).map o))
  have hq : q ≫ secondSourceMap D.groupoid D.g (j ≫ o) =
      (pullback.snd j D.restriction.groupoid.target ≫ D.restriction.groupoid.source) ≫ o := by
    rw [secondSourceMap, Category.assoc, ← hs]
    exact (pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _)
  have hq' : q.left ≫ (secondSourceMap D.groupoid D.g (j ≫ o)).left = _ ≫ o.left :=
    congrArg Over.Hom.left hq
  refine (MorphismProperty.cancel_left_of_respectsIso _ q.left _).mp ?_
  rw [hq']
  exact (MorphismProperty.cancel_right_of_respectsIso _ _ o.left).mpr hj

private lemma isLocalAtTarget_cohenMacaulayLocallyOfFinitePresentation :
    cohenMacaulayLocallyOfFinitePresentation.{u}.IsLocalAtTarget Scheme.fppfPrecoverage := by
  have : MorphismProperty.IsLocalAtTarget
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) Scheme.fppfPrecoverage :=
    DCAG.Descent.locallyOfFinitePresentation_isLocalAtTarget_fpqc.of_le
      Scheme.fppfPrecoverage_le_fpqcPrecoverage
  exact MorphismProperty.IsLocalAtTarget.inf _ cohenMacaulayWithLocallyNoetherianFibers

/-- A morphism that is flat and locally of finite presentation is an fppf covering of its image. -/
private lemma exists_fppf_factorization_opens {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    [LocallyOfFinitePresentation f] :
    ∃ (W : Y.Opens) (k : X ⟶ W.toScheme), k ≫ W.ι = f ∧ Set.range f = W ∧
      Presieve.singleton k ∈ Scheme.fppfPrecoverage W.toScheme := by
  let W : Y.Opens := ⟨Set.range f, f.isOpenMap.isOpen_range⟩
  have hf : Set.range f ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    exact subset_rfl
  let k := IsOpenImmersion.lift W.ι f hf
  have hk : k ≫ W.ι = f := IsOpenImmersion.lift_fac _ _ _
  have sq := IsOpenImmersion.isPullback_lift_id f W.ι hf
  have : Flat k := MorphismProperty.of_isPullback sq.flip ‹Flat f›
  have : LocallyOfFinitePresentation k :=
    MorphismProperty.of_isPullback sq.flip ‹LocallyOfFinitePresentation f›
  have : Surjective k := ⟨fun y ↦ by
    obtain ⟨x, hx⟩ := y.2
    exact ⟨x, W.ι.isOpenEmbedding.injective
      ((congrArg (fun l : X ⟶ Y ↦ l x) hk).trans hx)⟩⟩
  exact ⟨W, k, hk, rfl, k.singleton_mem_fppfPrecoverage⟩

private lemma cohenMacaulay_sourceMap_comp (D : SliceSituation.{u})
    (hD : cohenMacaulayLocallyOfFinitePresentation D.sourceMap.left)
    {V : Over D.S} (j : V ⟶ D.restrictedGroupoid.objects)
    (hj : cohenMacaulayLocallyOfFinitePresentation
      (pullback.snd j D.restrictedGroupoid.target ≫ D.restrictedGroupoid.source).left) :
    cohenMacaulayLocallyOfFinitePresentation
      (pullback.snd (j ≫ D.restriction.hom.mapObjects) D.groupoid.target ≫
        D.groupoid.source).left := by
  have := cohenMacaulayLocallyOfFinitePresentation_baseChange.{u}
  have := isLocalAtTarget_cohenMacaulayLocallyOfFinitePresentation.{u}
  have : LocallyOfFinitePresentation D.sourceMap.left := hD.1
  have : Flat D.sourceMap.left := flat_of_isCohenMacaulay _ hD.2.choose hD.2.choose_spec
  obtain ⟨W, k, hk, hW, hk'⟩ := exists_fppf_factorization_opens D.sourceMap.left
  obtain ⟨l, hl, hPl⟩ := descent_to_open_image D.groupoid D.g
    (j ≫ eqToHom D.restriction.objects_eq) Scheme.fppfPrecoverage
    cohenMacaulayLocallyOfFinitePresentation W k hk hW hk' (cohenMacaulay_secondSourceMap D j hj)
  have hP := cohenMacaulayLocallyOfFinitePresentation_comp hPl
    (openImmersion_cohenMacaulayLocallyOfFinitePresentation W.ι)
  rw [hl] at hP
  have hg : j ≫ D.restriction.hom.mapObjects =
      (j ≫ eqToHom D.restriction.objects_eq) ≫ D.g := by
    rw [D.restriction.mapObjects_eq]
    exact (Category.assoc _ _ _).symm
  exact (congrArg (fun k : V ⟶ D.groupoid.objects ↦ cohenMacaulayLocallyOfFinitePresentation
    (pullback.snd k D.groupoid.target ≫ D.groupoid.source).left) hg).mpr hP

private lemma exists_nat_eq_of_bounds {d : WithBot ℕ∞} (h0 : 0 ≤ d)
    {n : ℕ} (hn : d ≤ n) : ∃ m : ℕ, d = m := by
  cases d with
  | bot => simp at h0
  | coe a =>
    have ha : a ≠ ⊤ := by
      intro h
      subst a
      exact (natCast_ne_top_withBot n) (top_le_iff.mp hn)
    obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    exact ⟨m, rfl⟩

private structure AffineCohenMacaulaySlice {S : Scheme.{u}} (G : GroupoidScheme S)
    (u : G.objects.left) where
  U' : Over S
  g : U' ⟶ G.objects
  point : U'.left
  mapsTo : g.left point = u
  affine : IsAffine U'.left
  immersion : IsImmersion g.left
  locallyOfFinitePresentation : LocallyOfFinitePresentation g.left
  sourceProperty : cohenMacaulayLocallyOfFinitePresentation
    (pullback.snd g G.target ≫ G.source).left

private noncomputable abbrev AffineCohenMacaulaySlice.situation {S : Scheme.{u}}
    {G : GroupoidScheme S} {u : G.objects.left} (A : AffineCohenMacaulaySlice G u) :
    SliceSituation := ⟨S, G, A.U', A.g, u, A.point, A.mapsTo⟩

private noncomputable abbrev AffineCohenMacaulaySlice.dimension {S : Scheme.{u}}
    {G : GroupoidScheme S} {u : G.objects.left} (A : AffineCohenMacaulaySlice G u) :
    WithBot ℕ∞ := topologicalKrullDimAt A.situation.restrictedSourceFiber
      A.situation.sliceIdentityPoints.restrictedSourceIdentity

private lemma affineCohenMacaulaySlice_nonempty {S : Scheme.{u}} (G : GroupoidScheme S)
    (u : G.objects.left) [LocallyOfFinitePresentation G.source.left]
    (hs : ∃ hf : ∀ y, IsLocallyNoetherian (G.source.left.fiber y),
      Scheme.Hom.IsCohenMacaulay G.source.left hf) :
    Nonempty (AffineCohenMacaulaySlice G u) := by
  obtain ⟨W, hW, huW, -⟩ := exists_affine_open_nbhd_le ⊤ u (by trivial)
  let V : Over S := Over.mk (W.ι ≫ G.objects.hom)
  let g : V ⟶ G.objects := Over.homMk W.ι
  have : IsOpenImmersion g.left := (inferInstance : IsOpenImmersion W.ι)
  have : IsOpenImmersion (pullback.snd g G.target).left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      ((IsPullback.of_hasPullback g G.target).map (Over.forget S))
      (inferInstance : IsOpenImmersion W.ι)
  exact ⟨⟨V, g, ⟨u, huW⟩, rfl, hW, inferInstance, inferInstance,
    cohenMacaulayLocallyOfFinitePresentation_comp
      (openImmersion_cohenMacaulayLocallyOfFinitePresentation (pullback.snd g G.target).left)
      ⟨inferInstance, hs⟩⟩⟩

private lemma exists_affineCohenMacaulaySlice_smaller {S : Scheme.{u}}
    (G : GroupoidScheme S) (u : G.objects.left)
    [LocallyOfFinitePresentation G.source.left] [LocallyOfFinitePresentation G.target.left]
    (hu : AlgebraicGeometry.IsFiniteTypePoint u)
    (hs : ∃ hf : ∀ y, IsLocallyNoetherian (G.source.left.fiber y),
      Scheme.Hom.IsCohenMacaulay G.source.left hf)
    (ht : ∃ hf : ∀ y, IsLocallyNoetherian (G.target.left.fiber y),
      Scheme.Hom.IsCohenMacaulay G.target.left hf)
    (hdim : topologicalKrullDim ((stabilizer G).hom.fiber u) <
      topologicalKrullDimAt (G.source.left.fiber u) (sourceFiberIdentity G u)) :
    ∃ A : AffineCohenMacaulaySlice G u, A.dimension <
      topologicalKrullDimAt (G.source.left.fiber u) (sourceFiberIdentity G u) := by
  obtain ⟨n, hn⟩ := sourceFiberIdentity_has_finite_dimension_bound G u
  obtain ⟨m, hm⟩ := exists_nat_eq_of_bounds (topologicalKrullDimAt_nonneg _) hn
  obtain ⟨U', g, u', hgu, hAffine, hImm, hLfp, hx, hdrop⟩ :=
    exists_affine_slice_dim_sub_one G u hs ht hu hdim
  let D : SliceSituation := ⟨S, G, U', g, u, u', hgu⟩
  let := hImm
  let := hLfp
  obtain ⟨x, hx₁, hx₂, hf, hcm⟩ := hx
  obtain ⟨W, huW, hW⟩ := exists_open_cohenMacaulay_slice D hs ht x hx₁ hf hcm
  obtain ⟨B, hB, huB, hBW⟩ := exists_affine_open_nbhd_le W u' huW
  let V : Over S := Over.mk (B.ι ≫ U'.hom)
  let j : V ⟶ U' := Over.homMk B.ι
  have : IsOpenImmersion j.left := (inferInstance : IsOpenImmersion B.ι)
  let v : V.left := ⟨u', huB⟩
  have hjW : Set.range j.left ⊆ W := by
    rintro _ ⟨z, rfl⟩
    exact hBW z.2
  have hp := cohenMacaulay_sourceMap_open_refinement D j W hjW hW
  let A : AffineCohenMacaulaySlice G u :=
    ⟨V, j ≫ g, v, hgu, hB, IsImmersion.comp j.left g.left,
      locallyOfFinitePresentation_comp j.left g.left, hp⟩
  refine ⟨A, (refinement_dim_le D j v rfl).trans_lt ?_⟩
  rw [hm]
  exact dimension_lt_nat_of_add_one_eq hdrop (le_of_eq hm)

end

/-- If the source fibre of the restriction along a slice has at the identity another dimension than
the stabilizer, there is a slice of smaller dimension. -/
private lemma exists_dimension_lt {S : Scheme.{u}} {G : GroupoidScheme S} {u : G.objects.left}
    (hu : IsFiniteTypePoint u) (A : AffineCohenMacaulaySlice G u)
    (hne : A.dimension ≠ topologicalKrullDim A.situation.restrictedStabilizerFiber) :
    ∃ K : AffineCohenMacaulaySlice G u, K.dimension < A.dimension := by
  let D := A.situation
  have : IsImmersion D.g.left := A.immersion
  have : LocallyOfFinitePresentation D.g.left := A.locallyOfFinitePresentation
  have hP := restrictedGroupoid_cohenMacaulayLocallyOfFinitePresentation D A.sourceProperty
  have : LocallyOfFinitePresentation D.restrictedGroupoid.source.left := hP.1.1
  have : LocallyOfFinitePresentation D.restrictedGroupoid.target.left := hP.2.1
  have himo := restriction_mapObjects_isImmersion D
  have hfpo : LocallyOfFinitePresentation D.restriction.hom.mapObjects.left := by
    rw [D.restriction.mapObjects_eq]
    exact locallyOfFinitePresentation_comp
      ((Over.forget S).mapIso (eqToIso D.restriction.objects_eq)).hom D.g.left
  have hfin : IsFiniteTypePoint D.restrictedObjectPoint :=
    isFiniteTypePoint_of_immersion D.restriction.hom.mapObjects.left _
      (by rwa [restriction_mapObjects_point])
  obtain ⟨E, hE⟩ := exists_affineCohenMacaulaySlice_smaller D.restrictedGroupoid
    D.restrictedObjectPoint hfin hP.1.2 hP.2.2 <|
      stabilizerFiber_dim_lt_sourceFiberIdentity_localDim_of_ne _ _
        fun h ↦ hne ((restriction_fiber_dim_eq D).symm.trans h.symm)
  have : IsImmersion E.g.left := E.immersion
  have : LocallyOfFinitePresentation E.g.left := E.locallyOfFinitePresentation
  refine ⟨⟨E.U', E.g ≫ D.restriction.hom.mapObjects, E.point,
    (congrArg D.restriction.hom.mapObjects.left E.mapsTo).trans (restriction_mapObjects_point D),
    E.affine, @IsImmersion.comp _ _ _ E.g.left D.restriction.hom.mapObjects.left E.immersion himo,
    @locallyOfFinitePresentation_comp _ _ _ E.g.left D.restriction.hom.mapObjects.left
      E.locallyOfFinitePresentation hfpo,
    cohenMacaulay_sourceMap_comp D A.sourceProperty E.g E.sourceProperty⟩, ?_⟩
  exact (composite_restriction_dim_le D E.g E.point E.mapsTo).trans_lt
    (hE.trans_eq (restriction_fiber_dim_eq D))

/-- Let `(U, R, s, t, c, e, i)` be a groupoid scheme with `s` and `t` Cohen–Macaulay and locally of
finite presentation, and `u` a point of finite type of `U`.  Then there is an affine `g : U' ⟶ U`,
an immersion through `u` locally of finite presentation, such that `U' ×_{g,U,t} R ⟶ U` and the
source and target maps of the restricted groupoid are Cohen–Macaulay and locally of finite
presentation, and its source fibre over `u` has at the identity the dimension of the stabilizer over
`u`. -/
@[stacks 04MZ]
public theorem exists_affine_slice_dim_eq_stabilizer {S : Scheme.{u}}
    (G : GroupoidScheme S) (u : G.objects.left)
    (hu : AlgebraicGeometry.IsFiniteTypePoint u)
    [LocallyOfFinitePresentation G.source.left]
    [LocallyOfFinitePresentation G.target.left]
    (hs : ∃ hf : ∀ y : G.objects.left,
      IsLocallyNoetherian (G.source.left.fiber y),
      Scheme.Hom.IsCohenMacaulay G.source.left hf)
    (_ht : ∃ hf : ∀ y : G.objects.left,
      IsLocallyNoetherian (G.target.left.fiber y),
      Scheme.Hom.IsCohenMacaulay G.target.left hf) :
    ∃ (U' : Over S) (g : U' ⟶ G.objects) (u' : U'.left)
      (hgu : g.left u' = u),
      let D : SliceSituation :=
        { S := S, groupoid := G, U' := U', g := g,
          u := u, u' := u', mapsTo := hgu }
      IsAffine U'.left ∧
      IsImmersion g.left ∧
      LocallyOfFinitePresentation g.left ∧
      LocallyOfFinitePresentation D.sourceMap.left ∧
      (∃ hf : ∀ y : G.objects.left,
        IsLocallyNoetherian (D.sourceMap.left.fiber y),
        Scheme.Hom.IsCohenMacaulay D.sourceMap.left hf) ∧
      LocallyOfFinitePresentation D.restrictedGroupoid.source.left ∧
      (∃ hf : ∀ y : D.restrictedGroupoid.objects.left,
        IsLocallyNoetherian (D.restrictedGroupoid.source.left.fiber y),
        Scheme.Hom.IsCohenMacaulay D.restrictedGroupoid.source.left hf) ∧
      LocallyOfFinitePresentation D.restrictedGroupoid.target.left ∧
      (∃ hf : ∀ y : D.restrictedGroupoid.objects.left,
        IsLocallyNoetherian (D.restrictedGroupoid.target.left.fiber y),
        Scheme.Hom.IsCohenMacaulay D.restrictedGroupoid.target.left hf) ∧
      topologicalKrullDimAt D.restrictedSourceFiber
          D.sliceIdentityPoints.restrictedSourceIdentity =
        topologicalKrullDim D.restrictedStabilizerFiber := by
  have := affineCohenMacaulaySlice_nonempty G u hs
  obtain ⟨_, ⟨A, rfl⟩, hmin⟩ := (wellFounded_lt (α := WithBot ℕ∞)).has_min
    (Set.range (AffineCohenMacaulaySlice.dimension (G := G) (u := u))) (Set.range_nonempty _)
  have hP := restrictedGroupoid_cohenMacaulayLocallyOfFinitePresentation A.situation
    A.sourceProperty
  refine ⟨A.U', A.g, A.point, A.mapsTo, A.affine, A.immersion,
    A.locallyOfFinitePresentation, A.sourceProperty.1, A.sourceProperty.2,
    hP.1.1, hP.1.2, hP.2.1, hP.2.2, ?_⟩
  by_contra hne
  obtain ⟨K, hK⟩ := exists_dimension_lt hu A hne
  exact hmin K.dimension ⟨K, rfl⟩ hK

end AlgebraicGeometry
