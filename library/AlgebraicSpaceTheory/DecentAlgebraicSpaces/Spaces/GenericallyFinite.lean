/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GenericallyFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FiniteFlatChartRepresentable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiniteSchemeFiltration.FiberPower
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeConditionComparisons
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeDecency
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreFiniteDecent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.SchemeCoverings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.FiniteFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteMorphismSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteEtaleLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationCancellation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CodimensionZeroPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseAffineOpen
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.AffineEtaleEnlargementOfOpen.Enlargement
public import SchemeTheory.LimitsOfSchemes.AffineFromFiniteSurjective
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.FinitePresentationOpenImmersion
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.GenericallyFinite

/-!
# Finiteness over a neighborhood of a point of codimension zero

Let `f : X ⟶ Y` be a morphism of algebraic spaces, locally of finite type, and let `y` be a point
of `Y` whose local ring has dimension zero.  The points of `X` over `y` have codimension zero if
and only if `f` is quasi-finite at them.  If `f` is quasi-separated and of finite type and has
finitely many points over `y`, then `f` is finite over an open neighborhood of `y`.

## Main results

* `AlgebraicGeometry.Space.isQuasiFiniteAt_pointsMap_iff_pointsToScheme`: quasi-finiteness at a
  point is seen on
  étale charts.
* `AlgebraicGeometry.Space.quasiFiniteAt_over_codimensionZeroPoint_tfae`: quasi-finiteness and
  codimension zero over `y` (Stacks 0BBB).
* `AlgebraicGeometry.Space.finite_fieldFiber_iff_quasiFiniteAt_fiber`,
  `AlgebraicGeometry.Space.finite_fieldFiber_iff_finite_setFiber_of_decent`,
  `AlgebraicGeometry.Space.exists_isOpenSubspace_isFinite_pullback_snd_of_finite_fieldFiber`: the
  conditions (1) to (4) of Stacks 0ACZ.
* `AlgebraicGeometry.Space.isFinite_pullback_snd_of_atlas`: finiteness is seen on an atlas and its
  relation.
* `AlgebraicGeometry.Space.exists_isOpenSubspace_isFinite_of_etale_chart`: finiteness over an
  étale chart gives finiteness over an open subspace.

## Implementation notes

Finiteness over a neighborhood of `y` is proved on an affine étale chart `V` of `Y`.  Let `U` be an
affine atlas of `X ×_Y V` and `R = U ×_{X ×_Y V} U`.  Then `U ⟶ V` and `R ⟶ V` are finite over an
affine open `W ⊆ V` (Stacks 02NW).  So the restriction of `U` to `W` is finite over that of `X ×_Y
V`, which is then an affine scheme, finite over `W`.

## References

* [Stacks Project, Tag 0BBB](https://stacks.math.columbia.edu/tag/0BBB)
* [Stacks Project, Tag 0ACZ](https://stacks.math.columbia.edu/tag/0ACZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Points of étale charts -/

section Charts

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y} {U V : BigFppfOver B S hS}
  {a : yoneda.obj U ⟶ X} {b : yoneda.obj V ⟶ Y} {k : U ⟶ V}

/-- Let `U ⟶ X` and `V ⟶ Y` be étale morphisms from schemes and `k : U ⟶ V` a morphism over `f : X
⟶ Y`, where `f` is locally of finite type.  Then `f` is quasi-finite at the image of a point `q` of
`U` if and only if `k` is quasi-finite at `q`. -/
theorem isQuasiFiniteAt_pointsMap_iff_pointsToScheme (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hf : IsLocallyOfFiniteType B S hS f)
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (hk : yoneda.map k ≫ b = a ≫ f) (q : points B S hS (yoneda.obj U)) :
    IsQuasiFiniteAt B S hS f (pointsMap B S hS _ a q) ↔
      quasiFiniteAt ((BigFppfOver.toScheme B S hS).map k) (pointsToScheme B S hS U q) := by
  have h := isQuasiFiniteAt_pointsMap_iff B S hS hX hY hf ha hb hk (pointsToScheme B S hS U q)
  rwa [show (pointsEquivScheme B S hS U).symm (pointsToScheme B S hS U q) = q from
    Equiv.symm_apply_apply _ q] at h

/-- Let `U ⟶ X` be an étale morphism from a scheme.  The image of a point `q` of `U` has
codimension zero in `X` if and only if `q` is a generic point of a component of `U`. -/
theorem localRingDimension_pointsMap_eq_zero_iff (hX : IsAlgebraicSpace B S hS X)
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a) (q : points B S hS (yoneda.obj U)) :
    localRingDimension B S hS (pointsMap B S hS _ a q) = 0 ↔
      pointsToScheme B S hS U q ∈ genericPoints ((BigFppfOver.toScheme B S hS).obj U) := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep q
  have ha' := (isEtale_iff_presheaf_of_yoneda B S hS a).2 ha
  exact ⟨fun h ↦ (localRingDimension_eq_zero_iff_all_etale_genericPoints B S hS hX _).1 h
      U a _ ha' ⟨p, rfl, rfl⟩,
    fun h ↦ (localRingDimension_eq_zero_iff_exists_etale_genericPoint B S hS hX _).2
      ⟨U, a, _, ha', ⟨p, rfl, rfl⟩, h⟩⟩

/-- Let `k : U ⟶ V` be a morphism over `f : X ⟶ Y`.  If `k` maps the point `p` of `U` to the point
`q` of `V`, then `f` maps the image of `p` to that of `q`. -/
theorem pointsMap_pointsMap_eq_of_chart (hk : yoneda.map k ≫ b = a ≫ f)
    {p : points B S hS (yoneda.obj U)} {q : points B S hS (yoneda.obj V)}
    (h : (BigFppfOver.toScheme B S hS).map k (pointsToScheme B S hS U p) =
      pointsToScheme B S hS V q) :
    pointsMap B S hS X f (pointsMap B S hS _ a p) = pointsMap B S hS _ b q := by
  rw [← pointsMap_comp_apply, ← hk, pointsMap_comp_apply]
  exact congrArg _ (injective_pointsToScheme B S hS V
    ((pointsToScheme_pointsMap_yoneda B S hS k p).trans h))

end Charts

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `f` be locally of finite type and `x` a point over a point `y` of codimension zero.  If all
points over `y` have codimension zero, then `f` is quasi-finite at `x`.  If `f` is quasi-finite at
the points of codimension zero over `y`, then `x` has codimension zero. -/
private theorem localRingDimension_and_isQuasiFiniteAt_of_fiber (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y} (hf : IsLocallyOfFiniteType B S hS f)
    {y : points B S hS Y} (hy : localRingDimension B S hS y = 0) {x : points B S hS X}
    (hx : pointsMap B S hS X f x = y) :
    ((∀ x, pointsMap B S hS X f x = y → localRingDimension B S hS x = 0) →
      IsQuasiFiniteAt B S hS f x) ∧
    ((∀ x, localRingDimension B S hS x = 0 → pointsMap B S hS X f x = y →
      IsQuasiFiniteAt B S hS f x) → localRingDimension B S hS x = 0) := by
  obtain ⟨⟨U, V, a, b, k, ha, hb, hk, p, _, rfl⟩⟩ := exists_etaleChartAtPoint B S hS hX hY f x
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map k) := hf U V a b k ha hb hk
  have hfib (q) (hq : (BigFppfOver.toScheme B S hS).map k (pointsToScheme B S hS U q) =
      (BigFppfOver.toScheme B S hS).map k (pointsToScheme B S hS U p.class)) :
      pointsMap B S hS X f (pointsMap B S hS _ a q) = y :=
    (pointsMap_pointsMap_eq_of_chart B S hS hk
      (hq.trans (pointsToScheme_pointsMap_yoneda B S hS k _).symm)).trans
        ((pointsMap_pointsMap_eq_of_chart B S hS hk
          (pointsToScheme_pointsMap_yoneda B S hS k _).symm).symm.trans hx)
  have hη := (localRingDimension_pointsMap_eq_zero_iff B S hS hY hb _).1
    ((pointsMap_pointsMap_eq_of_chart B S hS hk
      (pointsToScheme_pointsMap_yoneda B S hS k p.class).symm).symm.trans hx ▸ hy)
  rw [pointsToScheme_pointsMap_yoneda] at hη
  have h := AlgebraicGeometry.quasiFiniteAt_over_genericPoint_tfae
    ((BigFppfOver.toScheme B S hS).map k) _ hη
  have h₁₂ := (h.out 1 2).1
  have h₃₁ := (h.out 3 1).1
  refine ⟨fun h1 ↦ (isQuasiFiniteAt_pointsMap_iff_pointsToScheme B S hS hX hY hf ha hb hk _).2
    (h₁₂ (fun z hz ↦ ?_) _ rfl), fun h3 ↦
      (localRingDimension_pointsMap_eq_zero_iff B S hS hX ha _).2 (h₃₁ (fun z hzη hz ↦ ?_) rfl)⟩
  all_goals obtain ⟨q, rfl⟩ := surjective_pointsToScheme B S hS U z
  · exact (localRingDimension_pointsMap_eq_zero_iff B S hS hX ha q).1 (h1 _ (hfib q hz))
  · exact (isQuasiFiniteAt_pointsMap_iff_pointsToScheme B S hS hX hY hf ha hb hk q).1
      (h3 _ ((localRingDimension_pointsMap_eq_zero_iff B S hS hX ha q).2 hzη) (hfib q hz))

/-- **Stacks 0BBB**.  Let `f : X ⟶ Y` be a morphism of algebraic spaces locally of finite type and
`y` a point of `Y` whose local ring has dimension zero.  The following are equivalent: the local
ring of every point of `X` over `y` has dimension zero; `f` is quasi-finite at every point over
`y`; `f` is quasi-finite at every point over `y` whose local ring has dimension zero. -/
@[stacks 0BBB]
theorem quasiFiniteAt_over_codimensionZeroPoint_tfae
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    (y : points B S hS Y) (hy : localRingDimension B S hS y = 0) :
    List.TFAE [
      ∀ x : points B S hS X, pointsMap B S hS X f x = y →
        localRingDimension B S hS x = 0,
      ∀ x : points B S hS X, pointsMap B S hS X f x = y → IsQuasiFiniteAt B S hS f x,
      ∀ x : points B S hS X, localRingDimension B S hS x = 0 →
        pointsMap B S hS X f x = y → IsQuasiFiniteAt B S hS f x] := by
  have key {x} (hx : pointsMap B S hS X f x = y) :=
    localRingDimension_and_isQuasiFiniteAt_of_fiber B S hS hX hY hf hy hx
  tfae_have 1 → 2 := fun h x hx ↦ (key hx).1 h
  tfae_have 2 → 3 := fun h x _ hx ↦ h x hx
  tfae_have 3 → 1 := fun h x hx ↦ (key hx).2 h
  tfae_finish

/-! ### Finite fibers -/

section GenericFiniteness

attribute [local instance] pointTopology

/-- A quasi-separated morphism of algebraic spaces is decent. -/
private theorem isDecent_of_isQuasiSeparated (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hqs : IsQuasiSeparated B S hS f) :
    IsDecent B S hS f :=
  isDecent_of_isReasonable B S hS hX hY f
    (isReasonable_of_isVeryReasonable B S hS hX hY
      (isVeryReasonable_of_isQuasiSeparated B S hS hX hY hqs))

/-- Let `f` be a morphism of finite type that is quasi-finite at each point over the point of a
field-valued point `Spec k ⟶ Y`.  Then `X ×_Y Spec k` has finitely many points. -/
private theorem finite_fieldFiber_of_quasiFiniteAt (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (p : FieldValuedPoint B S hS Y)
    (hft : IsFiniteType B S hS f)
    (hqf : ∀ x : points B S hS X, pointsMap B S hS X f x = p.class B S hS Y →
      IsQuasiFiniteAt B S hS f x) :
    (Set.univ : Set (points B S hS (pullback f (yonedaEquiv.symm p.value)))).Finite := by
  have hK := isAlgebraicSpace_yoneda B S hS (p.siteObject B S hS Y)
  have : DiscreteTopology (points B S hS (fieldFibre B S hS f p)) :=
    (isDiscreteFieldFibrePoints_iff_isQuasiFiniteAboveFieldValuedPoint B S hS hX hY hft.1 p).2
      fun x hx ↦ hqf x hx
  have : CompactSpace (points B S hS (fieldFibre B S hS f p)) :=
    (isQuasiCompactSpace_iff_compactSpace_points B S hS (fieldFibre B S hS f p)
      (isAlgebraicSpace_pullback B S hS f (yonedaEquiv.symm p.value) hX hK hY)).1
      (IsQuasiCompactSpace.of_iso B S hS
        (hft.2 _ hK (isQuasiCompact_yoneda_of_compact B S hS _
          (inferInstanceAs (CompactSpace (Spec (.of p.carrier))))) (yonedaEquiv.symm p.value))
        (pullbackSymmetry (yonedaEquiv.symm p.value) f))
  have : Finite (points B S hS (fieldFibre B S hS f p)) := finite_of_compact_of_discrete
  exact Set.toFinite Set.univ

/-- **Stacks 0ACZ, conditions (1) and (2)**.  Let `f : X ⟶ Y` be a quasi-separated morphism of
finite type and `Spec k ⟶ Y` a field-valued point that represents `y`.  Then `X ×_Y Spec k` has
finitely many points if and only if `f` is quasi-finite at every point over `y`. -/
@[stacks 0ACZ "conditions (1) and (2)"]
theorem finite_fieldFiber_iff_quasiFiniteAt_fiber (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hqs : IsQuasiSeparated B S hS f)
    (hft : IsFiniteType B S hS f) (y : points B S hS Y)
    (p : FieldValuedPoint B S hS Y) (hp : p.class B S hS Y = y) :
    Set.Finite (Set.univ : Set (points B S hS
        (pullback f (yonedaEquiv.symm p.value)))) ↔
      ∀ x : points B S hS X, pointsMap B S hS X f x = y →
        IsQuasiFiniteAt B S hS f x := by
  subst hp
  exact ⟨fun h x hx ↦ (isDiscreteFieldFibrePoints_iff_isQuasiFiniteAboveFieldValuedPoint
    B S hS hX hY hft.1 p).1 (discreteTopology_points_fieldFibre_of_finite_of_isDecent
      B S hS hX hY f p hft.1 (isDecent_of_isQuasiSeparated B S hS hX hY f hqs) h) x hx,
    finite_fieldFiber_of_quasiFiniteAt B S hS hX hY f p hft⟩

/-- **Stacks 0ACZ, condition (4) for a decent target**.  Let `f : X ⟶ Y` be a quasi-separated
morphism of finite type with `Y` decent and `Spec k ⟶ Y` a field-valued point that represents
`y`.  Then `X ×_Y Spec k` has finitely many points if and only if `f⁻¹(y)` is finite. -/
@[stacks 0ACZ "condition (4) for a decent target"]
theorem finite_fieldFiber_iff_finite_setFiber_of_decent (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hqs : IsQuasiSeparated B S hS f)
    (hft : IsFiniteType B S hS f) (hdecent : IsDecentSpace B S hS Y)
    (y : points B S hS Y) (p : FieldValuedPoint B S hS Y)
    (hp : p.class B S hS Y = y) :
    Set.Finite (Set.univ : Set (points B S hS
        (pullback f (yonedaEquiv.symm p.value)))) ↔
      Set.Finite {x : points B S hS X | pointsMap B S hS X f x = y} := by
  subst hp
  exact ⟨finite_setFibre_of_finite_fieldFibre B S hS hX hY f p,
    finite_univ_points_fieldFibre_of_finite_setFibre_of_isDecent B S hS hX hY f p hft.1
      (isDecentSpace_of_isDecent B S hS hX hY f hdecent
        (isDecent_of_isQuasiSeparated B S hS hX hY f hqs)) hdecent⟩

end GenericFiniteness

/-! ### Finiteness on an atlas -/

/-- Two base changes of a morphism along the same morphism are isomorphic. -/
private theorem isPullback_isoIsPullback {C : Type*} [Category C] {P P' X Y Z : C} {p : P ⟶ X}
    {q : P ⟶ Y} {p' : P' ⟶ X} {q' : P' ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback p q f g)
    (h' : IsPullback p' q' f g) : IsPullback (h.isoIsPullback X Y h').hom q q' (𝟙 Y) :=
  .of_horiz_isIso ⟨by simp⟩

/-- If one base change of a morphism along `g` is finite, then so is every other base change along
`g`. -/
theorem isFinite_of_isPullback_of_isPullback {P P' X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p : P ⟶ X} {q : P ⟶ Y} {p' : P' ⟶ X} {q' : P' ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback p q f g) (h' : IsPullback p' q' f g) (hq : IsFinite B S hS q') :
    IsFinite B S hS q :=
  isFinite_of_isPullback B S hS (isPullback_isoIsPullback h h') hq

/-- A morphism of the site is finite if and only if it is finite as a morphism of algebraic
spaces. -/
private theorem isFinite_yoneda_map_iff {U V : BigFppfOver B S hS} (k : U ⟶ V) :
    IsFinite B S hS (yoneda.map k) ↔
      _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map k) := by
  rw [isFinite_iff_representable B S hS _ (isAlgebraicSpace_yoneda B S hS U)
    (isAlgebraicSpace_yoneda B S hS V), ← BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
      (P := @_root_.AlgebraicGeometry.IsFinite.{u}) k]
  exact and_iff_right_of_imp (·.rep)

/-- Let `k : U ⟶ W` be finite and surjective, `l : W ⟶ V` locally of finite type, and `U` and `V`
affine.  If `k ≫ l` is finite, then `l` is finite. -/
private theorem isFinite_of_surjective_of_isFinite_comp {U W V : Scheme.{u}} (k : U ⟶ W) (l : W ⟶ V)
    [IsAffine U] [IsAffine V] [Surjective k] [_root_.AlgebraicGeometry.IsFinite k]
    [LocallyOfFiniteType l] [_root_.AlgebraicGeometry.IsFinite (k ≫ l)] :
    _root_.AlgebraicGeometry.IsFinite l := by
  have : IsAffine W := DCAG.AffineFromFiniteSurjective.isAffine_of_finite_surjective k
  have : _root_.AlgebraicGeometry.UniversallyClosed l := .of_comp_surjective k l
  have : _root_.AlgebraicGeometry.IsProper l := ⟨⟩
  exact _root_.AlgebraicGeometry.IsFinite.iff_isProper_and_isAffineHom.2
    ⟨inferInstance, inferInstance⟩

section Atlas

variable {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hZ : IsAlgebraicSpace B S hS Z)
  {U : BigFppfOver B S hS} {g : yoneda.obj U ⟶ Z}
  (hs : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf g)
  (he : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf g)

include hZ hs he

/-- An algebraic space with a finite étale surjective morphism from an affine scheme is a scheme. -/
private theorem exists_iso_yoneda_of_isFinite [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    (hg : IsFinite B S hS g) : ∃ W : BigFppfOver B S hS, Nonempty (Z ≅ yoneda.obj W) := by
  have hrel := ((isFinite_iff_representable B S hS g (isAlgebraicSpace_yoneda B S hS U) hZ).1 hg).2
  have hflf : (MorphismProperty.inverseImage
      (@DCAG.Morphisms.IsFiniteLocallyFree.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g := by
    refine ⟨he.1, fun a b ξ fst snd hpb ↦ ?_⟩
    have h : Etale ((BigFppfOver.toScheme B S hS).map snd) := he.2 ξ fst snd hpb
    exact (DCAG.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).2
      ⟨hrel.2 ξ fst snd hpb, inferInstance, inferInstance⟩
  have : Z.IsRepresentable := isRepresentable_of_surjectiveEtale_finiteLocallyFree_of_isImmersion
    B S hS (𝟙 ((BigFppfOver.toScheme B S hS).obj U)) hZ g hflf hs he
  exact ⟨Z.reprX, ⟨Z.reprW.symm⟩⟩

/-- Let `g : U ⟶ Z` be finite, étale and surjective and `f : Z ⟶ V` locally of finite type, where
`U` and `V` are affine schemes.  If `g ≫ f` is finite, then `f` is finite. -/
private theorem isFinite_of_isFinite_atlas {V : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
    (hg : IsFinite B S hS g) {f : Z ⟶ yoneda.obj V} (hf : IsLocallyOfFiniteType B S hS f)
    (hgf : IsFinite B S hS (g ≫ f)) : IsFinite B S hS f := by
  let T := BigFppfOver.toScheme B S hS
  obtain ⟨W, ⟨e⟩⟩ := exists_iso_yoneda_of_isFinite B S hS hZ hs he hg
  obtain ⟨k, hk⟩ := yoneda.map_surjective (g ≫ e.hom)
  obtain ⟨l, hl⟩ := yoneda.map_surjective (e.inv ≫ f)
  have hkl : yoneda.map (k ≫ l) = g ≫ f := by
    rw [Functor.map_comp, hk, hl, Category.assoc, e.hom_inv_id_assoc]
  have : Surjective (T.map k) :=
    (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS (P := @Surjective.{u}) k).1
      (hk ▸ MorphismProperty.RespectsIso.postcomp _ e.hom g hs)
  have : _root_.AlgebraicGeometry.IsFinite (T.map k) := (isFinite_yoneda_map_iff B S hS k).1
    (isFinite_of_isPullback B S hS (.of_horiz_isIso ⟨by
      rw [Category.id_comp, hk, Category.assoc, e.hom_inv_id, Category.comp_id]⟩ :
      IsPullback (𝟙 _) (yoneda.map k) g e.inv) hg)
  have : LocallyOfFiniteType (T.map l) := hf W V e.inv (𝟙 _) l
    (by simpa using
      MorphismProperty.RespectsIso.postcomp _ e.inv (𝟙 _) (presheaf_etale_id B S hS W))
    (presheaf_etale_id B S hS V) (by rw [Category.comp_id, hl])
  have : _root_.AlgebraicGeometry.IsFinite (T.map k ≫ T.map l) :=
    T.map_comp k l ▸ (isFinite_yoneda_map_iff B S hS (k ≫ l)).1 (hkl ▸ hgf)
  have sq : IsPullback e.hom f (yoneda.map l) (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [Category.comp_id, hl, e.hom_inv_id_assoc]⟩
  exact isFinite_of_isPullback B S hS sq ((isFinite_yoneda_map_iff B S hS l).2
    (isFinite_of_surjective_of_isFinite_comp (T.map k) (T.map l)))

omit hZ hs he in
/-- Let `R = U ×_Z U` and let `g' : U' ⟶ Z'` be the base change of `U ⟶ Z` along `Z' ⟶ Z`.  Then
`U' ×_{Z'} U'` is the base change of `R ⟶ U` along `U' ⟶ U`. -/
private theorem exists_isPullback_kernelPair {R U' : BigFppfOver B S hS}
    {Z' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {s t : R ⟶ U}
    (hR : IsPullback (yoneda.map s) (yoneda.map t) g g) {u : yoneda.obj U' ⟶ yoneda.obj U}
    {g' : yoneda.obj U' ⟶ Z'} {z : Z' ⟶ Z} (sq : IsPullback u g' g z) :
    ∃ r : pullback g' g' ⟶ yoneda.obj R, IsPullback r (pullback.snd g' g') (yoneda.map t) u := by
  refine ⟨hR.lift (pullback.fst g' g' ≫ u) (pullback.snd g' g' ≫ u) ?_,
    .of_right ?_ (hR.lift_snd _ _ _) hR⟩
  · rw [Category.assoc, Category.assoc, sq.w, pullback.condition_assoc]
  · rw [hR.lift_fst, sq.w]
    exact (IsPullback.of_hasPullback g' g').paste_horiz sq

/-- Let `U ⟶ Z` be étale and surjective, `R = U ×_Z U`, `f : Z ⟶ V` locally of finite type and `W
⟶ V` a morphism from an affine scheme, where `U` and `V` are schemes.  If the base changes of `U ⟶
V` and of `R ⟶ V` to `W` are finite, then so is that of `f`. -/
theorem isFinite_pullback_snd_of_atlas {R V W : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj W)] {f : Z ⟶ yoneda.obj V}
    (hf : IsLocallyOfFiniteType B S hS f) {s t : R ⟶ U}
    (hR : IsPullback (yoneda.map s) (yoneda.map t) g g) {k : U ⟶ V} (hk : yoneda.map k = g ≫ f)
    {i : W ⟶ V}
    (hki : _root_.AlgebraicGeometry.IsFinite
      ((BigFppfOver.toScheme B S hS).map (pullback.snd k i)))
    (hti : _root_.AlgebraicGeometry.IsFinite
      ((BigFppfOver.toScheme B S hS).map (pullback.snd (t ≫ k) i))) :
    IsFinite B S hS (pullback.snd f (yoneda.map i)) := by
  have hV := isAlgebraicSpace_yoneda B S hS V
  have hW := isAlgebraicSpace_yoneda B S hS W
  have hU' := isAlgebraicSpace_yoneda B S hS (pullback k i)
  have hZ' := isAlgebraicSpace_pullback B S hS f (yoneda.map i) hZ hW hV
  have hU := (IsPullback.of_hasPullback k i).map yoneda
  have hk' := (isFinite_yoneda_map_iff B S hS _).2 hki
  let g' : yoneda.obj (pullback k i) ⟶ pullback f (yoneda.map i) :=
    pullback.lift (yoneda.map (pullback.fst k i) ≫ g) (yoneda.map (pullback.snd k i))
      (by rw [Category.assoc, ← hk, hU.w])
  have hgf : g' ≫ pullback.snd _ _ = yoneda.map (pullback.snd k i) := pullback.lift_snd _ _ _
  have sq : IsPullback (yoneda.map (pullback.fst k i)) g' g (pullback.fst f (yoneda.map i)) :=
    .of_bot (by rwa [hgf, ← hk]) (pullback.lift_fst _ _ _).symm (.of_hasPullback f _)
  obtain ⟨r, hr⟩ := exists_isPullback_kernelPair B S hS hR sq
  have hsnd : IsFinite B S hS (pullback.snd g' g') :=
    isFinite_of_comp_of_isSeparated B S hS _ (yoneda.map (pullback.snd k i))
      (isFinite_of_isPullback_of_isPullback B S hS (hr.paste_vert hU)
        (by simpa only [Functor.map_comp] using (IsPullback.of_hasPullback (t ≫ k) i).map yoneda)
        ((isFinite_yoneda_map_iff B S hS _).2 hti))
      (isSeparated_of_isFinite B S hS _ hU' hW hk')
  have := inverseImage_isStableUnderBaseChange B S hS (P := @Surjective.{u}) inferInstance
  have := inverseImage_isStableUnderBaseChange B S hS (P := @Etale.{u}) inferInstance
  have hs' := (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback sq hs
  have he' := (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback sq he
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (pullback k i)) :=
    isAffine_of_isAffineHom ((BigFppfOver.toScheme B S hS).map (pullback.snd k i))
  exact isFinite_of_isFinite_atlas B S hS hZ' hs' he'
    (isFinite_of_surjectiveEtaleChart B S hS hU' hZ' g'
      ((presheafSurjective_iff_isSurjective_yoneda B S hS _ hZ' _ g').1 hs')
      ((isEtale_iff_presheaf_of_yoneda B S hS g').2 he') hsnd)
    (.of_isPullback B S hS (IsPullback.of_hasPullback f (yoneda.map i)).flip hZ hV hf) (hgf ▸ hk')

end Atlas

/-! ### From étale charts to open subspaces -/

/-- If the base change of `f : X ⟶ Y` along an étale morphism `U ⟶ Y` from a scheme is finite,
then `f` is finite over the image of `U`. -/
private theorem exists_isOpenSubspace_isFinite_of_etale (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) {U : BigFppfOver B S hS} {g : yoneda.obj U ⟶ Y}
    (hg : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g)
    (hfin : IsFinite B S hS (pullback.snd f g)) (q : points B S hS (yoneda.obj U)) :
    ∃ V : Subfunctor Y, IsOpenSubspace B S hS V ∧
      pointsMap B S hS _ g q ∈ Set.range (pointsMap B S hS V.toFunctor V.ι) ∧
      IsFinite B S hS (pullback.snd f V.ι) := by
  obtain ⟨V, hV, hr⟩ := exists_isOpenSubspace_range_pointsMap_eq B S hS hY _
    (isOpen_range_pointsMap_of_isEtale B S hS g (isAlgebraicSpace_yoneda B S hS U) hY
      ((isEtale_iff_presheaf_of_yoneda B S hS g).2 hg))
  let j := factorThroughEtaleImage B S hS hY U g V hV hr
  have hj : j ≫ V.ι = g := factorThroughEtaleImage_comp B S hS hY U g V hV hr
  refine ⟨V, hV, hr.symm ▸ ⟨q, rfl⟩, isFinite_of_surjectiveEtaleChart B S hS
    (isAlgebraicSpace_pullback B S hS f V.ι hX hV.1 hY) hV.1 _ (q := j)
    ((presheafSurjective_iff_isSurjective_yoneda B S hS _ hV.1 U j).1
      (surjective_factor_through_etaleImage B S hS U g V hV hr j hj))
    ((isEtale_iff_presheaf_of_yoneda B S hS j).2
      (etale_factor_through_etaleImage B S hS U g hg V hV j hj)) ?_⟩
  exact isFinite_of_isPullback_of_isPullback B S hS
    ((IsPullback.of_hasPullback (pullback.snd f V.ι) j).paste_horiz (.of_hasPullback f V.ι))
    (by rw [hj]; exact .of_hasPullback f g) hfin

/-- The inclusion of an open subscheme is étale, as a morphism of the site. -/
theorem etale_map_opensSiteObjectInclusion {V : BigFppfOver B S hS}
    (O : ((BigFppfOver.toScheme B S hS).obj V).Opens) :
    Etale ((BigFppfOver.toScheme B S hS).map (openSiteObjectHom B S hS V O)) :=
  map_openSiteObjectHom B S hS V O ▸ (inferInstance : Etale (X := O.toScheme) O.ι)

/-- Let `V ⟶ Y` be étale and `O ⊆ V` open, where `V` is a scheme.  If the base change of `f : X ⟶
Y` to `O` is finite, then `f` is finite over an open neighborhood of the image of each point of
`O`. -/
theorem exists_isOpenSubspace_isFinite_of_etale_chart (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) {V : BigFppfOver B S hS} {a : yoneda.obj V ⟶ Y}
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    {O : ((BigFppfOver.toScheme B S hS).obj V).Opens} {q : points B S hS (yoneda.obj V)}
    (hq : pointsToScheme B S hS V q ∈ O)
    (hfin : IsFinite B S hS
      (pullback.snd (pullback.snd f a) (yoneda.map (openSiteObjectHom B S hS V O)))) :
    ∃ W : Subfunctor Y, IsOpenSubspace B S hS W ∧
      pointsMap B S hS _ a q ∈ Set.range (pointsMap B S hS W.toFunctor W.ι) ∧
      IsFinite B S hS (pullback.snd f W.ι) := by
  let i := openSiteObjectHom B S hS V O
  have hi : (BigFppfOver.toScheme B S hS).map i = O.ι := map_openSiteObjectHom B S hS V O
  obtain ⟨w, rfl⟩ := exists_pointsMap_yonedaMap_eq_of_mem_range B S hS i q
    (by rw [hi]; exact ⟨⟨_, hq⟩, rfl⟩)
  rw [← pointsMap_comp_apply]
  have sq := (IsPullback.of_hasPullback (pullback.snd f a) (yoneda.map i)).paste_horiz
    (.of_hasPullback f a)
  exact exists_isOpenSubspace_isFinite_of_etale B S hS hX hY f
    (etale_comp_of_scheme B S hS i a (etale_map_opensSiteObjectInclusion B S hS O) ha)
    (isFinite_of_isPullback_of_isPullback B S hS (.of_hasPullback f _) sq hfin) w

/-- If a morphism of schemes is finite over an open `O`, then so is its base change to `O` in the
site. -/
theorem isFinite_map_pullback_snd_opensSiteObjectInclusion {U V : BigFppfOver B S hS} (k : U ⟶ V)
    (O : ((BigFppfOver.toScheme B S hS).obj V).Opens)
    (h : _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map k ∣_ O)) :
    _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map
      (pullback.snd k (openSiteObjectHom B S hS V O))) := by
  have sq := (IsPullback.of_hasPullback k (openSiteObjectHom B S hS V O)).map
    (BigFppfOver.toScheme B S hS)
  rw [map_openSiteObjectHom] at sq
  exact MorphismProperty.of_isPullback (P := @_root_.AlgebraicGeometry.IsFinite.{u})
    (isPullback_isoIsPullback sq (isPullback_morphismRestrict _ O).flip) h

/-! ### Finiteness over a neighborhood of a point of codimension zero -/

/-- Let `V ⟶ Y` be étale and `f : X ⟶ Y` quasi-finite at the points over the image of a point `q`
of `V`.  Let `U ⟶ X` be étale and `k : U ⟶ V` a morphism over `f`.  Then `k` is quasi-finite at the
points over `q`. -/
theorem quasiFiniteAt_of_etale_chart (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y} (hf : IsLocallyOfFiniteType B S hS f)
    {U V : BigFppfOver B S hS} {a : yoneda.obj U ⟶ X} {b : yoneda.obj V ⟶ Y} {k : U ⟶ V}
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (hk : yoneda.map k ≫ b = a ≫ f) {q : points B S hS (yoneda.obj V)}
    (hqf : ∀ x, pointsMap B S hS X f x = pointsMap B S hS _ b q → IsQuasiFiniteAt B S hS f x)
    (z : (BigFppfOver.toScheme B S hS).obj U)
    (hz : (BigFppfOver.toScheme B S hS).map k z = pointsToScheme B S hS V q) :
    quasiFiniteAt ((BigFppfOver.toScheme B S hS).map k) z := by
  obtain ⟨p, rfl⟩ := surjective_pointsToScheme B S hS U z
  exact (isQuasiFiniteAt_pointsMap_iff_pointsToScheme B S hS hX hY hf ha hb hk p).1
    (hqf _ (pointsMap_pointsMap_eq_of_chart B S hS hk hz))

/-- A morphism that is finite over an open `V` is finite over every open subset of `V`. -/
theorem _root_.AlgebraicGeometry.isFinite_morphismRestrict_of_le {X Y : Scheme.{u}} (f : X ⟶ Y)
    {W V : Y.Opens} (hWV : W ≤ V)
    (h : _root_.AlgebraicGeometry.IsFinite (f ∣_ V)) :
    _root_.AlgebraicGeometry.IsFinite (f ∣_ W) := by
  have sq : IsPullback (X.homOfLE (f.preimage_mono hWV)) (f ∣_ W) (f ∣_ V) (Y.homOfLE hWV) :=
    .of_right (by simpa using (isPullback_morphismRestrict f W).flip)
      (by simp [← cancel_mono V.ι]) (isPullback_morphismRestrict f V).flip
  exact MorphismProperty.of_isPullback (P := @_root_.AlgebraicGeometry.IsFinite.{u}) sq h

/-- A quasi-compact and quasi-separated morphism of finite type that is quasi-finite at the points
over a generic point `v` is finite over an affine open neighborhood of `v`. -/
private theorem exists_affineOpens_isFinite_restrict {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] [QuasiSeparated f] {v : Y} (hv : v ∈ genericPoints Y)
    (hqf : ∀ x, f x = v → quasiFiniteAt f x) :
    ∃ V : Y.affineOpens, v ∈ V.1 ∧ _root_.AlgebraicGeometry.IsFinite (f ∣_ V.1) :=
  (AlgebraicGeometry.finite_preimage_singleton_iff_exists_affine_open_isFinite_restrict f v hv).1
    ((AlgebraicGeometry.finite_setOf_mapsTo_and_quasiFiniteAt f v).subset fun x hx ↦ ⟨hx, hqf x hx⟩)

/-- Let `g : U ⟶ Z` be étale and `f : Z ⟶ V` quasi-separated, where `U` and `V` are affine
schemes.  Then `U ×_Z U ⟶ U` is quasi-compact and quasi-separated. -/
private theorem quasiCompact_and_quasiSeparated_kernelPair {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U V R : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] {g : yoneda.obj U ⟶ Z} {f : Z ⟶ yoneda.obj V}
    (hf : IsQuasiSeparated B S hS f) {k : U ⟶ V} (hk : yoneda.map k = g ≫ f) {s t : R ⟶ U}
    (hR : IsPullback (yoneda.map s) (yoneda.map t) g g) :
    QuasiCompact ((BigFppfOver.toScheme B S hS).map t) ∧
      QuasiSeparated ((BigFppfOver.toScheme B S hS).map t) := by
  have hU := isAlgebraicSpace_yoneda B S hS U
  have hqc : IsQuasiCompact B S hS g := isQuasiCompact_of_comp_of_isQuasiSeparated B S hS g f hU
    (isAlgebraicSpace_yoneda B S hS V)
    (hk ▸ quasiCompact_schemeMap_isQuasiCompact B S hS k inferInstance) hf
  have hqs : IsQuasiSeparated B S hS g := isQuasiSeparated_of_comp B S hS g f
    (hk ▸ (isQuasiSeparated_yoneda_map_iff B S hS k).2 inferInstance)
  have : CompactSpace ((BigFppfOver.toScheme B S hS).obj R) :=
    compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS (isQuasiCompactSpace_of_iso B S hS
      (hR.isoIsPullback _ _ (.of_hasPullback g g)).symm
      (hqc _ hU (isQuasiCompact_yoneda_of_compact B S hS U inferInstance) g))
  exact ⟨(quasiCompact_iff_compactSpace _).2 inferInstance,
    (isQuasiSeparated_yoneda_map_iff B S hS t).1 (isQuasiSeparated_of_isPullback B S hS hR hqs)⟩

/-- Let `f : X ⟶ Y` be quasi-compact and `V ⟶ Y` étale, where `V` is an affine scheme.  Then `X ×_Y
V` has an affine atlas `U`, and `U ⟶ X` is étale. -/
private theorem exists_affine_atlas_pullback (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hqc : IsQuasiCompact B S hS f)
    {V : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] {b : yoneda.obj V ⟶ Y}
    (hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b) :
    ∃ (U : BigFppfOver B S hS) (g : yoneda.obj U ⟶ pullback f b) (k : U ⟶ V),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U) ∧
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf g ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf g ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf (g ≫ pullback.fst f b) ∧
      yoneda.map k = g ≫ pullback.snd f b := by
  have hV := isAlgebraicSpace_yoneda B S hS V
  obtain ⟨U, g, hU, hs, he⟩ := (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS
    _ (isAlgebraicSpace_pullback B S hS f b hX hV hY)).1 (isQuasiCompactSpace_of_iso B S hS
      (pullbackSymmetry b f) (hqc _ hV (isQuasiCompact_yoneda_of_compact B S hS V inferInstance) b))
  have := inverseImage_isStableUnderBaseChange B S hS (P := @Etale.{u}) inferInstance
  have hgX := isEtale_comp B S hS he (isEtale_of_presheaf_etale B S hS
    ((MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback f b).flip hb))
  rw [isEtale_iff_presheaf_of_yoneda] at he hgX
  obtain ⟨k, hk⟩ := yoneda.map_surjective (g ≫ pullback.snd f b)
  exact ⟨U, g, k, hU, hs, he, hgX, hk⟩

/-- Let `V` be an affine scheme, `V ⟶ Y` étale and `q` a generic point of `V`.  If `f : X ⟶ Y` is
quasi-separated, of finite type and quasi-finite at the points over the image of `q`, then the
base change of `f` to an affine open neighborhood of `q` is finite. -/
private theorem exists_affineOpens_isFinite_pullback_snd (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hqs : IsQuasiSeparated B S hS f)
    (hft : IsFiniteType B S hS f) {V : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] {b : yoneda.obj V ⟶ Y}
    (hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b) {q : points B S hS (yoneda.obj V)}
    (hq : pointsToScheme B S hS V q ∈ genericPoints ((BigFppfOver.toScheme B S hS).obj V))
    (hqf : ∀ x, pointsMap B S hS X f x = pointsMap B S hS _ b q → IsQuasiFiniteAt B S hS f x) :
    ∃ O : ((BigFppfOver.toScheme B S hS).obj V).affineOpens, pointsToScheme B S hS V q ∈ O.1 ∧
      IsFinite B S hS (pullback.snd (pullback.snd f b)
        (yoneda.map (openSiteObjectHom B S hS V O.1))) := by
  let T := BigFppfOver.toScheme B S hS
  have hZ := isAlgebraicSpace_pullback B S hS f b hX (isAlgebraicSpace_yoneda B S hS V) hY
  obtain ⟨U, g, k, hU, hs, he, hgX, hk⟩ := exists_affine_atlas_pullback B S hS hX hY f hft.2 hb
  have hf := IsLocallyOfFiniteType.of_isPullback B S hS
    (IsPullback.of_hasPullback f b).flip hX hY hft.1
  have hkf : yoneda.map k ≫ b = (g ≫ pullback.fst f b) ≫ f := by
    rw [hk, Category.assoc, Category.assoc, pullback.condition]
  have : LocallyOfFiniteType (T.map k) := hft.1 U V _ b k hgX hb hkf
  let t := he.1.snd g
  have hR : IsPullback (yoneda.map (he.1.fst' g)) (yoneda.map t) g g := he.1.isPullback' g
  have : Etale (T.map t) := he.2 g _ t hR
  obtain ⟨_, _⟩ := quasiCompact_and_quasiSeparated_kernelPair B S hS
    (isQuasiSeparated_pullback B S hS f b hqs) hk hR
  have : LocallyOfFiniteType (T.map (t ≫ k)) := T.map_comp t k ▸ inferInstance
  have : QuasiCompact (T.map (t ≫ k)) := T.map_comp t k ▸ inferInstance
  have : QuasiSeparated (T.map (t ≫ k)) := T.map_comp t k ▸ inferInstance
  obtain ⟨O₁, hq₁, h₁⟩ := exists_affineOpens_isFinite_restrict (T.map k) hq
    (quasiFiniteAt_of_etale_chart B S hS hX hY hft.1 hgX hb hkf hqf)
  obtain ⟨O₂, hq₂, h₂⟩ := exists_affineOpens_isFinite_restrict (T.map (t ≫ k)) hq
    (quasiFiniteAt_of_etale_chart B S hS hX hY hft.1 (etale_comp_of_scheme B S hS t _ ‹_› hgX) hb
      (by simp only [Functor.map_comp, Category.assoc, hkf]) hqf)
  let O : (T.obj V).affineOpens := ⟨O₁.1 ⊓ O₂.1, O₁.2.inf O₂.2⟩
  have : IsAffine (T.obj (openSiteObject B S hS V O.1)) := O.2
  exact ⟨O, ⟨hq₁, hq₂⟩, isFinite_pullback_snd_of_atlas B S hS hZ hs he hf hR hk
    (isFinite_map_pullback_snd_opensSiteObjectInclusion B S hS k O.1
      (AlgebraicGeometry.isFinite_morphismRestrict_of_le _ inf_le_left h₁))
    (isFinite_map_pullback_snd_opensSiteObjectInclusion B S hS (t ≫ k) O.1
      (AlgebraicGeometry.isFinite_morphismRestrict_of_le _ inf_le_right h₂))⟩

/-- **Stacks 0ACZ, conditions (1) and (2) imply condition (3)**.  Let `f : X ⟶ Y` be a
quasi-separated morphism of finite type, `y` a point of `Y` whose local ring has dimension zero
and `Spec k ⟶ Y` a field-valued point that represents `y`.  If `X ×_Y Spec k` has finitely many
points, then there is an open subspace `V ⊆ Y` with `y ∈ V` such that `V ×_Y X ⟶ V` is finite. -/
@[stacks 0ACZ "conditions (1) and (2) imply condition (3)"]
theorem exists_isOpenSubspace_isFinite_pullback_snd_of_finite_fieldFiber
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y)
    (hqs : IsQuasiSeparated B S hS f)
    (hft : IsFiniteType B S hS f)
    (y : points B S hS Y)
    (p : FieldValuedPoint B S hS Y)
    (hp : p.class B S hS Y = y)
    (hy : localRingDimension B S hS y = 0) :
    Set.Finite (Set.univ : Set (points B S hS
      (pullback f (yonedaEquiv.symm p.value)))) →
    ∃ V : Subfunctor Y,
        IsOpenSubspace B S hS V ∧
        y ∈ Set.range (pointsMap B S hS V.toFunctor V.ι) ∧
        IsFinite B S hS (pullback.snd f V.ι) := by
  intro hfin
  have hqf := (finite_fieldFiber_iff_quasiFiniteAt_fiber B S hS hX hY f hqs hft y p hp).1 hfin
  obtain ⟨V, b, _, hb, q, rfl⟩ := exists_affine_etale_chart_at_point B S hS Y hY y
  obtain ⟨O, hq, hO⟩ := exists_affineOpens_isFinite_pullback_snd B S hS hX hY f hqs hft hb
    ((localRingDimension_pointsMap_eq_zero_iff B S hS hY hb q).1 hy) hqf
  exact exists_isOpenSubspace_isFinite_of_etale_chart B S hS hX hY f hb hq hO

end AlgebraicGeometry.Space

end
