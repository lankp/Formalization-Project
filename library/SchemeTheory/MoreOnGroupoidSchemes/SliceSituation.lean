/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Slicing/SliceSituation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings,
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.Stabilizer.Basic
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionGroupoid

/-!
# Fibres in a restriction of a groupoid scheme

## Main definitions

* `AlgebraicGeometry.SliceSituation`: a groupoid scheme `(U, R, s, t, c)`, a morphism `g : U' ⟶ U`,
  and points `u` and `u'` with `g(u') = u`.
* `AlgebraicGeometry.SliceSituation.sliceFiberComparison`: the source fibre of the restriction at
  `u'` is the base change of `h⁻¹(u)` to `κ(u')`, where `h : U' ×_{g, U, t} R ⟶ U`.

## Main results

* `AlgebraicGeometry.stabilizerArrow_isImmersion`: the stabilizer is a locally closed
  subscheme of the scheme of arrows.

## References

* [Stacks Project, Tag 04MY](https://stacks.math.columbia.edu/tag/04MY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Groupoids
open CartesianMonoidalCategory MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

/-- A groupoid scheme `(U, R, s, t, c)`, a morphism `g : U' ⟶ U`, and points `u` of `U` and `u'` of
`U'` with `g(u') = u`. -/
@[stacks 04MY "the slice situation"]
structure SliceSituation where
  /-- The base scheme. -/
  S : Scheme.{u}
  /-- The groupoid scheme `(U, R, s, t, c)` over `S`. -/
  groupoid : GroupoidScheme S
  /-- The scheme `U'`, regarded over `S`. -/
  U' : Over S
  /-- The restricting morphism `g : U' ⟶ U`. -/
  g : U' ⟶ groupoid.objects
  /-- The point `u ∈ U`. -/
  u : groupoid.objects.left
  /-- The point `u' ∈ U'`. -/
  u' : U'.left
  /-- The compatibility `g(u') = u`. -/
  mapsTo : g.left u' = u

namespace SliceSituation

/-- The restriction of the groupoid scheme along `g`. -/
noncomputable def restriction (D : SliceSituation) :
    GroupoidScheme.Restriction D.groupoid D.g :=
  GroupoidScheme.restrict D.groupoid D.g

/-- The restricted groupoid scheme `(U', R', s', t', c')`. -/
noncomputable def restrictedGroupoid (D : SliceSituation) : GroupoidScheme D.S :=
  D.restriction.groupoid

/-- The point `u'` in the scheme of objects of the restriction. -/
noncomputable def restrictedObjectPoint (D : SliceSituation) :
    D.restrictedGroupoid.objects.left :=
  (eqToHom D.restriction.objects_eq.symm).left D.u'

/-- The fibre product `U' ×_{g, U, t} R`. -/
noncomputable def arrowSource (D : SliceSituation) : Over D.S :=
  pullback D.g D.groupoid.target

/-- The morphism `h = s ∘ pr₁ : U' ×_{g, U, t} R ⟶ U`. -/
noncomputable def sourceMap (D : SliceSituation) :
    D.arrowSource ⟶ D.groupoid.objects :=
  pullback.snd D.g D.groupoid.target ≫ D.groupoid.source

/-- The source map `s' : R' ⟶ U'`. -/
noncomputable def restrictedSource (D : SliceSituation) :
    (restrictionArrows D.groupoid D.g).left ⟶ D.U'.left :=
  (restrictionSource D.groupoid D.g).left

/-- The fibre `F_u = s⁻¹(u)`. -/
noncomputable def sourceFiber (D : SliceSituation) : Scheme :=
  D.groupoid.source.left.fiber D.u

/-- The fibre `G_u` of the stabilizer. -/
noncomputable def stabilizerFiber (D : SliceSituation) : Scheme :=
  (stabilizer D.groupoid).hom.fiber D.u

/-- The fibre `G'_{u'}` of the stabilizer of the restriction. -/
noncomputable def restrictedStabilizerFiber (D : SliceSituation) : Scheme :=
  (stabilizer D.restrictedGroupoid).hom.fiber D.restrictedObjectPoint

/-- The fibre `F'_{u'} = s'⁻¹(u')`. -/
noncomputable def restrictedSourceFiber (D : SliceSituation) : Scheme :=
  D.restrictedSource.fiber D.u'

/-- The morphism `Spec κ(u') ⟶ Spec κ(u)`. -/
noncomputable def residueSpectrumMap (D : SliceSituation) :
    Spec (D.U'.left.residueField D.u') ⟶
      Spec (D.groupoid.objects.left.residueField D.u) :=
  Spec.map ((D.groupoid.objects.left.residueFieldCongr D.mapsTo).inv ≫
    D.g.left.residueFieldMap D.u')

/-- The base change of `h⁻¹(u)` to `κ(u')`. -/
noncomputable def baseChangedSourceFiber (D : SliceSituation) : Scheme :=
  pullback (D.sourceMap.left.fiberToSpecResidueField D.u) D.residueSpectrumMap

/-- An isomorphism `F'_{u'} ≅ h⁻¹(u) ×_{Spec κ(u)} Spec κ(u')` that respects the projections. -/
structure SliceFiberComparison (D : SliceSituation) where
  /-- The canonical base-change isomorphism. -/
  iso : D.restrictedSourceFiber ≅ D.baseChangedSourceFiber
  /-- After projection to `R`, the comparison is the canonical map from the
  restricted arrow scheme to the original arrow scheme. -/
  iso_hom_arrow :
    iso.hom ≫
        pullback.fst (D.sourceMap.left.fiberToSpecResidueField D.u)
          D.residueSpectrumMap ≫
        D.sourceMap.left.fiberι D.u ≫
        (pullback.snd D.g D.groupoid.target).left =
      D.restrictedSource.fiberι D.u' ≫
        (restrictionArrowsToArrows D.groupoid D.g).left
  /-- The second projection is the canonical map of the restricted fibre to
  `Spec(κ(u'))`. -/
  iso_hom_residue :
    iso.hom ≫
        pullback.snd (D.sourceMap.left.fiberToSpecResidueField D.u)
          D.residueSpectrumMap =
      D.restrictedSource.fiberToSpecResidueField D.u'

/-- The morphism of fibres of a commutative square. -/
private noncomputable def mapFibers {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y)
    (f' : X' ⟶ Y') (m : X' ⟶ X) (g : Y' ⟶ Y)
    (comm : f' ≫ g = m ≫ f) (x' : Y') (y : Y) (hy : g x' = y) :
    f'.fiber x' ⟶ f.fiber y :=
  pullback.map _ _ _ _ m
    (Spec.map ((Y.residueFieldCongr hy).inv ≫ g.residueFieldMap x')) g comm (by subst hy; simp)

/-- `mapFibers` respects the inclusions of the fibres. -/
private lemma mapFibers_fiberι {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y)
    (f' : X' ⟶ Y') (m : X' ⟶ X) (g : Y' ⟶ Y)
    (comm : f' ≫ g = m ≫ f) (x' : Y') (y : Y) (hy : g x' = y) :
    mapFibers f f' m g comm x' y hy ≫ f.fiberι y = f'.fiberι x' ≫ m := by
  unfold mapFibers
  exact pullback.lift_fst _ _ _

/-- The morphism of fibres of a cartesian square is the base change of residue fields. -/
private lemma isPullback_mapFibers {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} {m : X' ⟶ X} {g : Y' ⟶ Y}
    (h : IsPullback m f' f g) (x' : Y') (y : Y) (hy : g x' = y) :
    IsPullback (mapFibers f f' m g h.w.symm x' y hy) (f'.fiberToSpecResidueField x')
      (f.fiberToSpecResidueField y)
      (Spec.map ((Y.residueFieldCongr hy).inv ≫ g.residueFieldMap x')) := by
  subst hy
  have e : (Y.residueFieldCongr rfl).inv ≫ g.residueFieldMap x' = g.residueFieldMap x' := by simp
  simp only [mapFibers, e]
  exact isPullback_fiberToSpecResidueField_of_isPullback h x'

/-- The square of `s' : R' ⟶ U'`, `g` and `h : U' ×_{g, U, t} R ⟶ U` is cartesian. -/
lemma isPullback_restrictionSource {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.objects) :
    IsPullback
      (pullback.fst (pullback.snd g G.target) (pullback.fst G.source g)).left
      (pullback.snd (pullback.snd g G.target) (pullback.fst G.source g) ≫
        pullback.snd G.source g).left
      (pullback.snd g G.target ≫ G.source).left
      g.left := by
  let P := pullback g G.target
  let Q := pullback G.source g
  have h₁ : IsPullback
      (pullback.fst (pullback.snd g G.target) (pullback.fst G.source g))
      (pullback.snd (pullback.snd g G.target) (pullback.fst G.source g))
      (pullback.snd g G.target) (pullback.fst G.source g) :=
    IsPullback.of_hasPullback _ _
  have h₂ : IsPullback (pullback.fst G.source g) (pullback.snd G.source g)
      G.source g := IsPullback.of_hasPullback _ _
  have hp := (h₁.paste_vert h₂).map (Over.forget S)
  simpa [P, Q] using hp

/-- The isomorphism `sliceFiberComparison`. -/
private noncomputable def sliceFiberComparisonData (D : SliceSituation) :
    SliceFiberComparison D :=
  have h := isPullback_mapFibers (isPullback_restrictionSource D.groupoid D.g) D.u' D.u D.mapsTo
  { iso := h.isoPullback
    iso_hom_arrow := by
      refine (h.isoPullback_hom_fst_assoc _).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (mapFibers_fiberι _ _ _ _ _ _ _ _)).trans ?_)
      exact Category.assoc _ _ _
    iso_hom_residue := h.isoPullback_hom_snd }

/-- The isomorphism `F'_{u'} ≅ h⁻¹(u) ×_{Spec κ(u)} Spec κ(u')`. -/
@[stacks 04MY "the fibre comparison"]
noncomputable def sliceFiberComparison (D : SliceSituation) :
    SliceFiberComparison D :=
  Classical.choice (by exact ⟨sliceFiberComparisonData D⟩)

/-- The identities of `u` and `u'` as points of the source fibres and of the fibres of the
stabilizers, and morphisms of these fibres that map the one to the other. -/
structure SliceIdentityPoints (D : SliceSituation) where
  /-- The identity arrow viewed as a point of the original source fibre. -/
  sourceIdentity : D.sourceFiber
  sourceIdentity_fiberι :
    D.groupoid.source.left.fiberι D.u sourceIdentity =
      D.groupoid.identity.left D.u
  /-- The identity arrow viewed as a point of the original stabilizer. -/
  stabilizerIdentity : (stabilizer D.groupoid).left
  stabilizerIdentity_arrow :
    stabilizerArrow D.groupoid stabilizerIdentity =
      D.groupoid.identity.left D.u
  stabilizerIdentity_base :
    (stabilizer D.groupoid).hom stabilizerIdentity = D.u
  /-- The same point viewed in the fibre `G_u`. -/
  stabilizerFiberIdentity : D.stabilizerFiber
  stabilizerFiberIdentity_fiberι :
    (stabilizer D.groupoid).hom.fiberι D.u stabilizerFiberIdentity =
      stabilizerIdentity
  /-- The identity arrow of the restriction, in the chosen iterated-pullback
  presentation of `R'`. -/
  restrictedIdentity : (restrictionArrows D.groupoid D.g).left
  restrictedIdentity_source :
    D.restrictedSource restrictedIdentity = D.u'
  restrictedIdentity_target :
    (restrictionTarget D.groupoid D.g).left restrictedIdentity = D.u'
  restrictedIdentity_arrow :
    (restrictionArrowsToArrows D.groupoid D.g).left restrictedIdentity =
      D.groupoid.identity.left D.u
  /-- The restricted identity viewed as a point of `F'_{u'}`. -/
  restrictedSourceIdentity : D.restrictedSourceFiber
  restrictedSourceIdentity_fiberι :
    D.restrictedSource.fiberι D.u' restrictedSourceIdentity = restrictedIdentity
  /-- The identity arrow viewed as a point of the restricted stabilizer. -/
  restrictedStabilizerIdentity : (stabilizer D.restrictedGroupoid).left
  restrictedStabilizerIdentity_arrow :
    stabilizerArrow D.restrictedGroupoid restrictedStabilizerIdentity =
      D.restrictedGroupoid.identity.left D.restrictedObjectPoint
  restrictedStabilizerIdentity_base :
    (stabilizer D.restrictedGroupoid).hom restrictedStabilizerIdentity =
      D.restrictedObjectPoint
  /-- The same point viewed in the restricted stabilizer fibre. -/
  restrictedStabilizerFiberIdentity : D.restrictedStabilizerFiber
  restrictedStabilizerFiberIdentity_fiberι :
    (stabilizer D.restrictedGroupoid).hom.fiberι D.restrictedObjectPoint
        restrictedStabilizerFiberIdentity = restrictedStabilizerIdentity
  /-- The canonical map `F'_{u'} ⟶ F_u`. -/
  sourceFiberMap : D.restrictedSourceFiber ⟶ D.sourceFiber
  sourceFiberMap_identity : sourceFiberMap restrictedSourceIdentity = sourceIdentity
  sourceFiberMap_arrow :
    sourceFiberMap ≫ D.groupoid.source.left.fiberι D.u =
      D.restrictedSource.fiberι D.u' ≫
        (restrictionArrowsToArrows D.groupoid D.g).left
  /-- The canonical map `G'_{u'} ⟶ G_u`. -/
  stabilizerFiberMap : D.restrictedStabilizerFiber ⟶ D.stabilizerFiber
  stabilizerFiberMap_identity :
    stabilizerFiberMap restrictedStabilizerFiberIdentity = stabilizerFiberIdentity
  stabilizerFiberMap_arrow :
    stabilizerFiberMap ≫ (stabilizer D.groupoid).hom.fiberι D.u ≫
        stabilizerArrow D.groupoid =
      (stabilizer D.restrictedGroupoid).hom.fiberι D.restrictedObjectPoint ≫
        stabilizerArrow D.restrictedGroupoid ≫
        D.restriction.hom.mapArrows.left

/-- The morphism `Spec κ(u) ⟶ U`, over the base. -/
private noncomputable def residueFieldPoint {S : Scheme.{u}} (G : GroupoidScheme S)
    (u : G.objects.left) :
    Over.mk (G.objects.left.fromSpecResidueField u ≫ G.objects.hom) ⟶ G.objects :=
  Over.homMk (G.objects.left.fromSpecResidueField u) rfl

/-- The morphism from `Spec κ(u)` to the stabilizer that the identity of `u` defines. -/
private noncomputable def stabilizerIdentityLift {S : Scheme.{u}} (G : GroupoidScheme S)
    (u : G.objects.left) :
    Over.mk (G.objects.left.fromSpecResidueField u ≫ G.objects.hom) ⟶ stabilizerOverBase G :=
  pullback.lift (residueFieldPoint G u ≫ G.identity) (residueFieldPoint G u) (by
    apply hom_ext
    · simp only [Category.assoc, sourceTarget, diagonal, lift_fst, G.target_identity]
    · simp only [Category.assoc, sourceTarget, diagonal, lift_snd, G.source_identity])

/-- The identity of `u` as a point of the stabilizer. -/
private noncomputable def stabilizerIdentityPoint {S : Scheme.{u}} (G : GroupoidScheme S)
    (u : G.objects.left) : (stabilizer G).left :=
  (stabilizerIdentityLift G u).left (IsLocalRing.closedPoint _)

/-- The arrow of `stabilizerIdentityLift` is the identity of `u`. -/
private lemma stabilizerIdentityLift_fst {S : Scheme.{u}} (G : GroupoidScheme S)
    (u : G.objects.left) :
    stabilizerIdentityLift G u ≫ pullback.fst (sourceTarget G) (diagonal G) =
      residueFieldPoint G u ≫ G.identity :=
  pullback.lift_fst _ _ _

/-- The object of `stabilizerIdentityLift` is `u`. -/
private lemma stabilizerIdentityLift_snd {S : Scheme.{u}} (G : GroupoidScheme S)
    (u : G.objects.left) :
    stabilizerIdentityLift G u ≫ pullback.snd (sourceTarget G) (diagonal G) =
      residueFieldPoint G u :=
  pullback.lift_snd _ _ _

/-- The arrow of `stabilizerIdentityPoint` is the identity of `u`. -/
private lemma stabilizerIdentityPoint_arrow {S : Scheme.{u}} (G : GroupoidScheme S)
    (u : G.objects.left) :
    stabilizerArrow G (stabilizerIdentityPoint G u) = G.identity.left u := by
  have h := congrArg (fun f : _ ⟶ G.arrows ↦ f.left (IsLocalRing.closedPoint _))
    (stabilizerIdentityLift_fst G u)
  exact h.trans (congrArg G.identity.left (Scheme.fromSpecResidueField_apply u _))

/-- `stabilizerIdentityPoint` lies over `u`. -/
private lemma stabilizerIdentityPoint_base {S : Scheme.{u}} (G : GroupoidScheme S)
    (u : G.objects.left) :
    (stabilizer G).hom (stabilizerIdentityPoint G u) = u := by
  have h := congrArg (fun f : _ ⟶ G.objects ↦ f.left (IsLocalRing.closedPoint _))
    (stabilizerIdentityLift_snd G u)
  exact h.trans (Scheme.fromSpecResidueField_apply u _)

/-- The identity of `u'` as a point of `R'`. -/
private noncomputable def restrictedIdentityPoint (D : SliceSituation) :
    (restrictionArrows D.groupoid D.g).left :=
  (eqToHom D.restriction.arrows_eq).left
    (D.restrictedGroupoid.identity.left D.restrictedObjectPoint)

/-- The identification of the scheme of objects of the restriction with `U'`, on points. -/
private lemma objects_eqToHom_apply_symm (D : SliceSituation) (x : D.U'.left) :
    (eqToHom D.restriction.objects_eq).left
      ((eqToHom D.restriction.objects_eq.symm).left x) = x := by
  rw [← Scheme.Hom.comp_apply]
  simp

/-- A morphism `r : R' ⟶ U'` with `r ∘ e' = id` maps the identity of `u'` to `u'`. -/
private lemma restrictedIdentityPoint_apply (D : SliceSituation)
    (r : (restrictionArrows D.groupoid D.g).left ⟶ D.U'.left)
    (a : D.restriction.groupoid.arrows.left ⟶ D.restriction.groupoid.objects.left)
    (ha : a = (eqToHom D.restriction.arrows_eq).left ≫ r ≫
      (eqToHom D.restriction.objects_eq.symm).left)
    (hid : D.restriction.groupoid.identity.left ≫ a = 𝟙 _) :
    r (restrictedIdentityPoint D) = D.u' := by
  have h : a (D.restriction.groupoid.identity.left
      ((eqToHom D.restriction.objects_eq.symm).left D.u')) =
      (eqToHom D.restriction.objects_eq.symm).left D.u' :=
    congrArg (fun k : D.restriction.groupoid.objects.left ⟶ D.restriction.groupoid.objects.left ↦
      k ((eqToHom D.restriction.objects_eq.symm).left D.u')) hid
  subst ha
  simp only [Scheme.Hom.comp_apply] at h
  have h' := congrArg (eqToHom D.restriction.objects_eq).left h
  simp only [objects_eqToHom_apply_symm] at h'
  exact h'

/-- The source of the identity of `u'` is `u'`. -/
private lemma restrictedIdentityPoint_source (D : SliceSituation) :
    D.restrictedSource (restrictedIdentityPoint D) = D.u' :=
  restrictedIdentityPoint_apply D _ _ (congrArg Over.Hom.left D.restriction.source_eq)
    (congrArg Over.Hom.left D.restriction.groupoid.source_identity)

/-- The target of the identity of `u'` is `u'`. -/
private lemma restrictedIdentityPoint_target (D : SliceSituation) :
    (restrictionTarget D.groupoid D.g).left (restrictedIdentityPoint D) = D.u' :=
  restrictedIdentityPoint_apply D _ _ (congrArg Over.Hom.left D.restriction.target_eq)
    (congrArg Over.Hom.left D.restriction.groupoid.target_identity)

/-- The morphism to the groupoid scheme maps `u'` to `u`. -/
private lemma restriction_mapObjects_apply (D : SliceSituation) :
    D.restriction.hom.mapObjects.left ((eqToHom D.restriction.objects_eq.symm).left D.u') =
      D.u := by
  rw [congrArg Over.Hom.left D.restriction.mapObjects_eq, Over.comp_left, Scheme.Hom.comp_apply,
    objects_eqToHom_apply_symm, D.mapsTo]

/-- The morphism to the groupoid scheme maps the identity of `u'` to that of `u`. -/
private lemma restriction_mapArrows_identity_apply (D : SliceSituation) :
    D.restriction.hom.mapArrows.left (D.restriction.groupoid.identity.left
      ((eqToHom D.restriction.objects_eq.symm).left D.u')) = D.groupoid.identity.left D.u := by
  have hmi : D.restriction.hom.mapObjects.left ≫ D.groupoid.identity.left =
      D.restriction.groupoid.identity.left ≫ D.restriction.hom.mapArrows.left :=
    congrArg Over.Hom.left D.restriction.hom.map_identity
  rw [← restriction_mapObjects_apply D]
  exact (congrArg (fun k : D.restriction.groupoid.objects.left ⟶ D.groupoid.arrows.left ↦
    k ((eqToHom D.restriction.objects_eq.symm).left D.u')) hmi).symm

/-- The arrow of the identity of `u'` is the identity of `u`. -/
private lemma restrictedIdentityPoint_arrow (D : SliceSituation) :
    (restrictionArrowsToArrows D.groupoid D.g).left (restrictedIdentityPoint D) =
      D.groupoid.identity.left D.u := by
  rw [← restriction_mapArrows_identity_apply D, D.restriction.mapArrows_eq]
  exact (Scheme.Hom.comp_apply _ _ _).symm

/-- The point of the fibre over `y` that a point `x` with `f(x) = y` defines. -/
private noncomputable def pointInFiber {X Y : Scheme.{u}} (f : X ⟶ Y)
    (y : Y) (x : X) (h : f x = y) : f.fiber y :=
  (f.fiberHomeo y).symm ⟨x, by simpa using h⟩

/-- `pointInFiber` lies over `x`. -/
private lemma pointInFiber_fiberι {X Y : Scheme.{u}} (f : X ⟶ Y)
    (y : Y) (x : X) (h : f x = y) : f.fiberι y (pointInFiber f y x h) = x :=
  f.fiberι_fiberHomeo_symm y ⟨x, by simpa using h⟩

/-- The value of `mapFibers` at a point. -/
private lemma mapFibers_apply {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y)
    (f' : X' ⟶ Y') (m : X' ⟶ X) (g : Y' ⟶ Y)
    (comm : f' ≫ g = m ≫ f) (x' : Y') (y : Y) (hy : g x' = y)
    (z : f'.fiber x') (w : f.fiber y) (h : m (f'.fiberι x' z) = f.fiberι y w) :
    mapFibers f f' m g comm x' y hy z = w := by
  refine (f.fiberι y).isEmbedding.injective ?_
  rw [← Scheme.Hom.comp_apply, mapFibers_fiberι, Scheme.Hom.comp_apply, h]

/-- The square of `s'`, `s`, `g` and `R' ⟶ R` commutes. -/
private lemma restrictedSource_arrow_square (D : SliceSituation) :
    D.restrictedSource ≫ D.g.left =
      (restrictionArrowsToArrows D.groupoid D.g).left ≫ D.groupoid.source.left :=
  congrArg Over.Hom.left (GroupoidScheme.restriction_condition D.groupoid D.g)

/-- The source of the identity of `u` is `u`. -/
private lemma source_identity_apply (D : SliceSituation) :
    D.groupoid.source.left (D.groupoid.identity.left D.u) = D.u :=
  congrArg (fun k ↦ k.left D.u) D.groupoid.source_identity

/-- The image in the stabilizer of the identity of `u'`. -/
private noncomputable def stabilizerIdentityImage (D : SliceSituation) :
    (stabilizer D.groupoid).left :=
  (stabilizerMap D.restriction.hom).left
    (stabilizerIdentityPoint D.restrictedGroupoid D.restrictedObjectPoint)

/-- `stabilizerIdentityImage` lies over `u`. -/
private lemma stabilizerIdentityImage_base (D : SliceSituation) :
    (stabilizer D.groupoid).hom (stabilizerIdentityImage D) = D.u := by
  have h := congrArg (fun f : (stabilizer D.restriction.groupoid).left ⟶ D.groupoid.objects.left ↦
    f (stabilizerIdentityPoint D.restrictedGroupoid D.restrictedObjectPoint))
    (stabilizerMap_left_comp_hom D.restriction.hom)
  refine h.trans ((congrArg D.restriction.hom.mapObjects.left
    (stabilizerIdentityPoint_base D.restrictedGroupoid _)).trans ?_)
  exact restriction_mapObjects_apply D

/-- The arrow of `stabilizerIdentityImage` is the identity of `u`. -/
private lemma stabilizerIdentityImage_arrow (D : SliceSituation) :
    stabilizerArrow D.groupoid (stabilizerIdentityImage D) = D.groupoid.identity.left D.u := by
  have h := congrArg (fun f : (stabilizer D.restriction.groupoid).left ⟶ D.groupoid.arrows.left ↦
    f (stabilizerIdentityPoint D.restrictedGroupoid D.restrictedObjectPoint))
    (stabilizerMap_left_comp_stabilizerArrow D.restriction.hom)
  refine h.trans ((congrArg D.restriction.hom.mapArrows.left
    (stabilizerIdentityPoint_arrow D.restrictedGroupoid _)).trans ?_)
  exact restriction_mapArrows_identity_apply D

/-- The points and morphisms of `sliceIdentityPoints`. -/
private noncomputable def sliceIdentityPointsData (D : SliceSituation) :
    SliceIdentityPoints D where
  sourceIdentity := pointInFiber _ D.u _ (source_identity_apply D)
  sourceIdentity_fiberι := pointInFiber_fiberι _ _ _ _
  stabilizerIdentity := stabilizerIdentityImage D
  stabilizerIdentity_arrow := stabilizerIdentityImage_arrow D
  stabilizerIdentity_base := stabilizerIdentityImage_base D
  stabilizerFiberIdentity := pointInFiber _ D.u _ (stabilizerIdentityImage_base D)
  stabilizerFiberIdentity_fiberι := pointInFiber_fiberι _ _ _ _
  restrictedIdentity := restrictedIdentityPoint D
  restrictedIdentity_source := restrictedIdentityPoint_source D
  restrictedIdentity_target := restrictedIdentityPoint_target D
  restrictedIdentity_arrow := restrictedIdentityPoint_arrow D
  restrictedSourceIdentity := pointInFiber _ D.u' _ (restrictedIdentityPoint_source D)
  restrictedSourceIdentity_fiberι := pointInFiber_fiberι _ _ _ _
  restrictedStabilizerIdentity := stabilizerIdentityPoint _ _
  restrictedStabilizerIdentity_arrow := stabilizerIdentityPoint_arrow _ _
  restrictedStabilizerIdentity_base := stabilizerIdentityPoint_base _ _
  restrictedStabilizerFiberIdentity := pointInFiber _ _ _ (stabilizerIdentityPoint_base _ _)
  restrictedStabilizerFiberIdentity_fiberι := pointInFiber_fiberι _ _ _ _
  sourceFiberMap := mapFibers _ _ _ _ (restrictedSource_arrow_square D) D.u' D.u D.mapsTo
  sourceFiberMap_identity := mapFibers_apply _ _ _ _ _ _ _ _ _ _ <| by
    rw [pointInFiber_fiberι, pointInFiber_fiberι, restrictedIdentityPoint_arrow]
  sourceFiberMap_arrow := mapFibers_fiberι _ _ _ _ _ _ _ _
  stabilizerFiberMap := mapFibers _ _ _ _ (stabilizerMap_left_comp_hom D.restriction.hom).symm
    D.restrictedObjectPoint D.u (restriction_mapObjects_apply D)
  stabilizerFiberMap_identity := mapFibers_apply _ _ _ _ _ _ _ _ _ _ <|
    (congrArg _ (pointInFiber_fiberι _ _ _ _)).trans (pointInFiber_fiberι _ _ _ _).symm
  stabilizerFiberMap_arrow := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (mapFibers_fiberι _ _ _ _ _ _ _ _)).trans ((Category.assoc _ _ _).trans ?_))
    exact congrArg _ (stabilizerMap_left_comp_stabilizerArrow D.restriction.hom)

/-- The identities of `u` and `u'` in the source fibres and the fibres of the stabilizers. -/
@[stacks 04MY "the compatible identity points"]
noncomputable def sliceIdentityPoints (D : SliceSituation) :
    SliceIdentityPoints D :=
  Classical.choice (by exact ⟨sliceIdentityPointsData D⟩)

end SliceSituation

/-- The stabilizer of a groupoid scheme is a locally closed subscheme of the scheme of arrows. -/
@[stacks 04MY "the stabilizer is locally closed"]
theorem stabilizerArrow_isImmersion {S : Scheme.{u}} (G : GroupoidScheme S) :
    IsImmersion (stabilizerArrow G) := by
  change IsImmersion ((pullback.fst (sourceTarget G) (diagonal G)).left)
  have hd : IsImmersion (diagonal G).left := by
    change IsImmersion (pullback.diagonal G.objects.hom)
    infer_instance
  have hp : IsPullback (pullback.fst (sourceTarget G) (diagonal G))
      (pullback.snd (sourceTarget G) (diagonal G)) (sourceTarget G) (diagonal G) :=
    IsPullback.of_hasPullback _ _
  have hp' : IsPullback ((pullback.fst (sourceTarget G) (diagonal G)).left)
      ((pullback.snd (sourceTarget G) (diagonal G)).left)
      (sourceTarget G).left (diagonal G).left :=
    (hp.preservesLimit_cospan_iff (F := Over.forget S)).mp inferInstance
  exact IsImmersion.isStableUnderBaseChange.of_isPullback hp'.flip hd

end AlgebraicGeometry
