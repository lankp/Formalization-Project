/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Slicing/QuasiFiniteSlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings,
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.MoreOnGroupoidSchemes.SliceSituation
public import SchemeTheory.MoreOnMorphisms.Defs
public import SchemeTheory.MorphismsOfSchemes.FiniteTypePoint
import SchemeTheory.Descent.EtaleLocal.Fiber
import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionStabilizer
import SchemeTheory.MoreOnGroupoidSchemes.RelativeDimensionLocus
import SchemeTheory.MoreOnMorphisms.Groupoids.Slicing.MaximalSlice
import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
import SchemeTheory.MorphismsOfSchemes.Unramified.Properties

/-!
# Quasi-finite slices of Cohen–Macaulay groupoid schemes

## Main results

* `AlgebraicGeometry.exists_affine_slice_locallyQuasiFinite_of_isFiniteTypePoint`: a groupoid scheme
  with Cohen–Macaulay source and target maps and locally quasi-finite stabilizer has quasi-finite
  slices through its finite type points.

## References

* [Stacks Project, Tag 04N0](https://stacks.math.columbia.edu/tag/04N0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Groupoids

universe u

namespace AlgebraicGeometry

/-- A property that respects isomorphisms is invariant under isomorphisms of the source. -/
private lemma morphismProperty_isoDomain {P : MorphismProperty Scheme}
    [MorphismProperty.RespectsIso P] {X X' Y : Scheme.{u}} (e : X ≅ X')
    (f : X' ⟶ Y) (g : X ⟶ Y) (hfg : e.hom ≫ f = g) : P f ↔ P g :=
  MorphismProperty.arrow_mk_iso_iff P
    (Arrow.isoMk e.symm (Iso.refl _) (by rw [← hfg]; simp))

/-- Locally quasi-finite is invariant under isomorphisms of the target. -/
private lemma locallyQuasiFinite_postcomp_iso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (e : Y ≅ Z) :
    LocallyQuasiFinite f ↔ LocallyQuasiFinite (f ≫ e.hom) := by
  have : MorphismProperty.RespectsIso (@LocallyQuasiFinite) :=
    AlgebraicGeometry.instIsStableUnderBaseChangeSchemeLocallyQuasiFinite.respectsIso
  exact MorphismProperty.arrow_mk_iso_iff (@LocallyQuasiFinite)
    (Arrow.isoMk (Iso.refl X) e)

/-- A morphism locally of finite type is locally quasi-finite if and only if it has relative
dimension at most `0`. -/
private theorem locallyQuasiFinite_iff_relativeDimensionLE_zero {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] : LocallyQuasiFinite f ↔ RelativeDimensionLE f 0 := by
  refine ⟨fun hf x ↦ ?_, fun h ↦ ?_⟩
  · rw [relativeDimensionLEAt_iff]
    exact le_of_eq ((quasiFiniteAt_iff_fiberDimensionAt_eq_zero f x).mp
      (((forall_quasiFiniteAt_iff f).mpr ⟨inferInstance, hf⟩) x))
  · exact ((forall_quasiFiniteAt_iff f).mp (fun x ↦
      (quasiFiniteAt_iff_fiberDimensionAt_eq_zero f x).mpr
        (le_antisymm ((relativeDimensionLEAt_iff f 0 x).mp (h x))
          (topologicalKrullDimAt_nonneg (f.asFiber x))))).2

/-- If `f` is locally quasi-finite on `W`, then also on `V ⊆ W`. -/
private lemma locallyQuasiFinite_restrictOpen {X Y : Scheme.{u}} (f : X ⟶ Y)
    {V W : X.Opens} (hVW : V ≤ W) (hW : LocallyQuasiFinite (W.ι ≫ f)) :
    LocallyQuasiFinite (V.ι ≫ f) := by
  rw [← X.homOfLE_ι hVW]
  exact MorphismProperty.comp_mem (@LocallyQuasiFinite) (X.homOfLE hVW) (W.ι ≫ f)
    inferInstance hW

/-- `restrictedStabilizerOverIso` lies over `U'`. -/
private lemma restrictedStabilizerOverIso_left_fst {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.objects) :
    ((restrictedStabilizerOverIso G g).hom.left ≫
        (overPullbackLeftIso g (pullback.snd (sourceTarget G) (diagonal G))).hom) ≫
      pullback.fst g.left (pullback.snd (sourceTarget G) (diagonal G)).left =
    (pullback.snd (CartesianMonoidalCategory.lift (restrictionTarget G g) (restrictionSource G g))
      (CartesianMonoidalCategory.lift (𝟙 U') (𝟙 U'))).left := by
  rw [Category.assoc, overPullbackLeftIso_hom_fst]
  exact congrArg Over.Hom.left (restrictedStabilizerOverIso_hom_fst G g)

/-- The stabilizer of the restriction along `g : U' ⟶ U` is the base change of the stabilizer. -/
private noncomputable def restrictStabilizerIsoOver {S : Scheme.{u}}
    (G : GroupoidScheme S) {U' : Over S} (g : U' ⟶ G.objects) :
    Over.mk ((stabilizer (GroupoidScheme.restrict G g).groupoid).hom ≫
      eqToHom (congrArg Over.left (GroupoidScheme.restrict G g).objects_eq)) ≅
      Over.mk (pullback.fst g.left (stabilizer G).hom) := by
  let R := GroupoidScheme.restrict G g
  change Over.mk ((stabilizer R.groupoid).hom ≫
      eqToHom (congrArg Over.left R.objects_eq)) ≅ _
  cases R with
  | mk H oe ae se te hom moe mae ev =>
    cases H with
    | mk objects arrows source target comp identity inverse source_identity target_identity
        source_inverse target_inverse left_identity right_identity left_inverse right_inverse
        assoc =>
      have hObj : objects = U' := oe
      cases hObj
      have hArr : arrows = restrictionArrows G g := ae
      cases hArr
      have hSrc : source = restrictionSource G g := by simpa using se
      cases hSrc
      have hTgt : target = restrictionTarget G g := by simpa using te
      cases hTgt
      exact Over.isoMk (((Over.forget S).mapIso (restrictedStabilizerOverIso G g)).trans
        (overPullbackLeftIso g (pullback.snd (sourceTarget G) (diagonal G))))
        (restrictedStabilizerOverIso_left_fst G g)

/-- If the stabilizer is locally quasi-finite, then so is that of a restriction. -/
private theorem locallyQuasiFinite_restrict_stabilizer {S : Scheme.{u}}
    (G : GroupoidScheme S) {U' : Over S} (g : U' ⟶ G.objects)
    [LocallyQuasiFinite (stabilizer G).hom] :
    LocallyQuasiFinite (stabilizer (GroupoidScheme.restrict G g).groupoid).hom := by
  have : MorphismProperty.IsStableUnderBaseChange (@LocallyQuasiFinite) :=
    AlgebraicGeometry.instIsStableUnderBaseChangeSchemeLocallyQuasiFinite
  have : MorphismProperty.RespectsIso (@LocallyQuasiFinite) := this.respectsIso
  have hbase : LocallyQuasiFinite (pullback.fst g.left (stabilizer G).hom) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback g.left (stabilizer G).hom).flip inferInstance
  have hcomp : LocallyQuasiFinite (Over.mk
      ((stabilizer (GroupoidScheme.restrict G g).groupoid).hom ≫
        eqToHom (congrArg Over.left (GroupoidScheme.restrict G g).objects_eq))).hom :=
    (morphismProperty_isoDomain (P := @LocallyQuasiFinite)
      ((Over.forget _).mapIso (restrictStabilizerIsoOver G g))
      (pullback.fst g.left (stabilizer G).hom) _
      (Over.w (restrictStabilizerIsoOver G g).hom)).mp hbase
  exact (locallyQuasiFinite_postcomp_iso
    (stabilizer (GroupoidScheme.restrict G g).groupoid).hom
    (eqToIso (congrArg Over.left (GroupoidScheme.restrict G g).objects_eq))).mpr hcomp

/-- If the stabilizer is locally quasi-finite, then its nonempty fibres have dimension `0`. -/
private lemma stabilizerFiber_topologicalKrullDim_eq_zero {S : Scheme.{u}}
    (G : GroupoidScheme S) [LocallyOfFiniteType G.source.left]
    [LocallyQuasiFinite (stabilizer G).hom] (u : G.objects.left)
    (hne : Nonempty ((stabilizer G).hom.fiber u)) :
    topologicalKrullDim ((stabilizer G).hom.fiber u) = 0 := by
  have : IsImmersion (stabilizerArrow G) := AlgebraicGeometry.stabilizerArrow_isImmersion G
  have heq : stabilizerArrow G ≫ G.source.left = (stabilizer G).hom := by
    simpa [stabilizerArrowHom, Over.comp_left] using
      congrArg Over.Hom.left (stabilizerArrowHom_source G (𝟙 (stabilizer G)))
  have : LocallyOfFiniteType (stabilizer G).hom := by
    rw [← heq]
    infer_instance
  exact ((locallyQuasiFinite_iff_relativeDimension_zero (stabilizer G).hom).mp
    inferInstance u hne).2

/-- The local dimension of the fibre at `x`, for a point of the fibre over `y = f(x)` that lies over
`x`. -/
private lemma fiberDimensionAt_of_fiberι_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : X) (y : Y) (z : f.fiber y) (hxy : f x = y) (hz : f.fiberι y z = x) :
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) =
      topologicalKrullDimAt (f.fiber y) z := by
  subst hxy
  obtain rfl : z = f.asFiber x :=
    (f.fiberι _).isEmbedding.injective (hz.trans (f.fiberι_asFiber x).symm)
  rfl

/-- The local dimension of the fibre at a point is invariant under isomorphisms of the source. -/
private lemma fiberDimensionAt_isoDomain {X X' Y : Scheme.{u}} (e : X ≅ X')
    (f : X' ⟶ Y) (g : X ⟶ Y) (hfg : e.hom ≫ f = g) (x : X) :
    topologicalKrullDimAt (f.fiber (f (e.hom x))) (f.asFiber (e.hom x)) =
      topologicalKrullDimAt (g.fiber (g x)) (g.asFiber x) := by
  subst hfg
  exact (fiberDimensionAt_comp_openImmersion e.hom f x).symm

/-- Let `X = U' ×_{g, U, t} R`. If the fibre of `h : X ⟶ U` at `x` has local dimension `0`, then
there is an open `W ⊆ U'` that contains the image of `x` such that `h` is locally quasi-finite over
`W`. -/
private lemma exists_open_with_locallyQuasiFinite {S : Scheme.{u}} (G : GroupoidScheme S)
    [LocallyOfFiniteType G.source.left] [LocallyOfFiniteType G.target.left] {U' X : Scheme.{u}}
    {g : U' ⟶ G.objects.left} [LocallyOfFiniteType g] {p : X ⟶ U'} {r : X ⟶ G.arrows.left}
    (H : IsPullback p r g G.target.left) (x : X)
    (hx : topologicalKrullDimAt ((r ≫ G.source.left).fiber ((r ≫ G.source.left) x))
      ((r ≫ G.source.left).asFiber x) = 0) :
    ∃ W : U'.Opens, p x ∈ W ∧ LocallyQuasiFinite ((p ⁻¹ᵁ W).ι ≫ r ≫ G.source.left) := by
  let h := pullback.snd g G.target.left ≫ G.source.left
  let e := H.isoPullback
  have he : e.hom ≫ h = r ≫ G.source.left := H.isoPullback_hom_snd_assoc _
  let V : (pullback g G.target.left).Opens :=
    ⟨{z | topologicalKrullDimAt (h.fiber (h z)) (h.asFiber z) ≤ 0},
      isOpen_setOf_fiberDimensionAt_le h 0⟩
  have hV : RelativeDimensionLE (V.ι ≫ h) 0 := fun z ↦ by
    rw [relativeDimensionLEAt_iff, fiberDimensionAt_comp_openImmersion V.ι h z]
    exact z.2
  obtain ⟨W, hW⟩ := exists_open_with_preimage_maximal_relativeDimensionLE
    { S := S, groupoid := G, U' := U', g := g } 0
  have hxW : pullback.fst g G.target.left (e.hom x) ∈ W :=
    hW.2 hV ((fiberDimensionAt_isoDomain e h _ he x).trans hx).le
  have hp : e.hom ⁻¹ᵁ (pullback.fst g G.target.left ⁻¹ᵁ W) = p ⁻¹ᵁ W := by
    rw [← Scheme.Hom.comp_preimage, H.isoPullback_hom_fst]
  refine ⟨W, by rwa [← Scheme.Hom.comp_apply, H.isoPullback_hom_fst] at hxW, ?_⟩
  have := (locallyQuasiFinite_iff_relativeDimensionLE_zero _).mpr hW.1
  rw [← hp, ← he, ← morphismRestrict_ι_assoc]
  exact MorphismProperty.comp_mem _ _ _ inferInstance this

/-- Let the stabilizer be locally quasi-finite, and let the source fibre of the restriction have the
dimension of the stabilizer at the identity of `u'`. Then the fibre of `h : U' ×_{g, U, t} R ⟶ U`
has local dimension `0` there. -/
private lemma sourceMap_fiberDimensionAt_restrictedIdentity_eq_zero (D : SliceSituation.{u})
    [LocallyQuasiFinite (stabilizer D.groupoid).hom]
    (hsm : LocallyOfFiniteType D.sourceMap.left)
    (hdim : topologicalKrullDimAt D.restrictedSourceFiber
        D.sliceIdentityPoints.restrictedSourceIdentity =
      topologicalKrullDim D.restrictedStabilizerFiber) :
    topologicalKrullDimAt (D.sourceMap.left.fiber (D.sourceMap.left
        ((pullback.fst (pullback.snd D.g D.groupoid.target)
          (pullback.fst D.groupoid.source D.g)).left
            D.sliceIdentityPoints.restrictedIdentity)))
      (D.sourceMap.left.asFiber
        ((pullback.fst (pullback.snd D.g D.groupoid.target)
          (pullback.fst D.groupoid.source D.g)).left
            D.sliceIdentityPoints.restrictedIdentity)) = 0 := by
  let x := D.sliceIdentityPoints.restrictedIdentity
  have hpb : IsPullback
      (pullback.fst (pullback.snd D.g D.groupoid.target)
        (pullback.fst D.groupoid.source D.g)).left
      D.restrictedSource D.sourceMap.left D.g.left :=
    ((IsPullback.of_hasPullback
      (pullback.snd D.g D.groupoid.target) (pullback.fst D.groupoid.source D.g)).paste_vert
      (IsPullback.of_hasPullback D.groupoid.source D.g)).map (Over.forget D.S)
  have hdimPB := @topologicalKrullDimAt_fiber_eq_of_isPullback _ _ _ _ _ _ _ _ hpb hsm x
  have hdimRest := fiberDimensionAt_of_fiberι_eq D.restrictedSource x D.u'
    D.sliceIdentityPoints.restrictedSourceIdentity
    D.sliceIdentityPoints.restrictedIdentity_source
    D.sliceIdentityPoints.restrictedSourceIdentity_fiberι
  have : LocallyQuasiFinite (stabilizer D.restrictedGroupoid).hom :=
    locallyQuasiFinite_restrict_stabilizer D.groupoid D.g
  have : LocallyOfFiniteType D.restrictedGroupoid.source.left :=
    restriction_source_mem D.groupoid D.g D.restriction (@LocallyOfFiniteType) hsm
  exact hdimPB.symm.trans <| hdimRest.trans <| hdim.trans <|
    stabilizerFiber_topologicalKrullDim_eq_zero D.restrictedGroupoid
      D.restrictedObjectPoint ⟨D.sliceIdentityPoints.restrictedStabilizerFiberIdentity⟩

/-- For an open `V ⊆ U'`, the fibre product `V ×_{U, t} R` is the inverse image of `V` in `U' ×_{g,
U, t} R`. -/
private lemma exists_iso_preimage_opens {U' U R X Y : Scheme.{u}} {g : U' ⟶ U} {t : R ⟶ U}
    {p : X ⟶ U'} {r : X ⟶ R} (H : IsPullback p r g t) (V : U'.Opens) {q : Y ⟶ V} {r' : Y ⟶ R}
    (H' : IsPullback q r' (V.ι ≫ g) t) :
    ∃ e : Y ≅ (p ⁻¹ᵁ V : X.Opens), e.hom ≫ (p ⁻¹ᵁ V).ι ≫ r = r' :=
  have h := (isPullback_morphismRestrict p V).paste_vert H
  ⟨H'.isoIsPullback _ _ h, H'.isoIsPullback_hom_snd _ _ h⟩

/-- Let `h : U' ×_{g, U, t} R ⟶ U` be flat and locally of finite presentation, and locally
quasi-finite over an open `V ⊆ U'`. Then `V ×_{U, t} R ⟶ U` is flat, locally of finite presentation
and locally quasi-finite. -/
private lemma sourceMap_restrict_opens {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.objects) (V : U'.left.Opens) [Flat (pullback.snd g G.target ≫ G.source).left]
    [LocallyOfFinitePresentation (pullback.snd g G.target ≫ G.source).left]
    (hV : LocallyQuasiFinite (((pullback.fst g G.target).left ⁻¹ᵁ V).ι ≫
      (pullback.snd g G.target ≫ G.source).left)) :
    let g' := (Over.homMk V.ι : Over.mk (V.ι ≫ U'.hom) ⟶ U') ≫ g
    Flat (pullback.snd g' G.target ≫ G.source).left ∧
      LocallyOfFinitePresentation (pullback.snd g' G.target ≫ G.source).left ∧
      LocallyQuasiFinite (pullback.snd g' G.target ≫ G.source).left := by
  intro g'
  obtain ⟨e, he⟩ := exists_iso_preimage_opens
    ((IsPullback.of_hasPullback g G.target).map (Over.forget S)) V
    ((IsPullback.of_hasPullback g' G.target).map (Over.forget S))
  have h : (pullback.snd g' G.target ≫ G.source).left =
      e.hom ≫ ((pullback.fst g G.target).left ⁻¹ᵁ V).ι ≫
        (pullback.snd g G.target ≫ G.source).left := by
    rw [Over.comp_left, Over.comp_left]
    exact (congrArg (· ≫ G.source.left) he).symm.trans
      ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _)))
  rw [h]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Let `(U, R, s, t, c)` be a groupoid scheme with `s` and `t` Cohen–Macaulay and locally of finite
presentation and locally quasi-finite stabilizer, and `u` a finite type point of `U`. Then there is
an immersion `g : U' ⟶ U` locally of finite presentation with `U'` affine and `u` in its image, such
that `h : U' ×_{g, U, t} R ⟶ U` and the source and target maps of the restriction along `g` are
flat, locally of finite presentation and locally quasi-finite. The fibre product is that of schemes
over `S`. -/
@[stacks 04N0 "with the fibre product over the base"]
theorem exists_affine_slice_locallyQuasiFinite_of_isFiniteTypePoint {S : Scheme.{u}}
    (G : GroupoidScheme S) (u : G.objects.left)
    (hu : AlgebraicGeometry.IsFiniteTypePoint u)
    [LocallyOfFinitePresentation G.source.left]
    [LocallyOfFinitePresentation G.target.left]
    (hs : ∃ hf : ∀ y : G.objects.left, IsLocallyNoetherian (G.source.left.fiber y),
      Scheme.Hom.IsCohenMacaulay G.source.left hf)
    (ht : ∃ hf : ∀ y : G.objects.left, IsLocallyNoetherian (G.target.left.fiber y),
      Scheme.Hom.IsCohenMacaulay G.target.left hf)
    [LocallyQuasiFinite (stabilizer G).hom] :
    ∃ (U' : Over S) (g : U' ⟶ G.objects) (u' : U'.left) (hgu : g.left u' = u),
      let D : SliceSituation :=
        { S := S, groupoid := G, U' := U', g := g, u := u, u' := u', mapsTo := hgu }
      IsAffine U'.left ∧ IsImmersion g.left ∧ LocallyOfFinitePresentation g.left ∧
        (Flat D.sourceMap.left ∧ LocallyOfFinitePresentation D.sourceMap.left ∧
          LocallyQuasiFinite D.sourceMap.left) ∧
        (Flat D.restrictedGroupoid.source.left ∧
          LocallyOfFinitePresentation D.restrictedGroupoid.source.left ∧
          LocallyQuasiFinite D.restrictedGroupoid.source.left) ∧
        (Flat D.restrictedGroupoid.target.left ∧
          LocallyOfFinitePresentation D.restrictedGroupoid.target.left ∧
          LocallyQuasiFinite D.restrictedGroupoid.target.left) := by
  obtain ⟨U', g, u', hgu, -, hImm, hgLFP, hhLFP, ⟨hf, hcm⟩, -, -, -, -, hdim⟩ :=
    exists_affine_slice_dim_eq_stabilizer G u hu hs ht
  let D : SliceSituation :=
    { S := S, groupoid := G, U' := U', g := g, u := u, u' := u', mapsTo := hgu }
  let x := (pullback.fst (pullback.snd g G.target) (pullback.fst G.source g)).left
    D.sliceIdentityPoints.restrictedIdentity
  have hx : (pullback.fst g G.target).left x = u' := D.sliceIdentityPoints.restrictedIdentity_target
  obtain ⟨W, hxW, hW⟩ := exists_open_with_locallyQuasiFinite G (g := g.left)
    ((IsPullback.of_hasPullback g G.target).map (Over.forget S)) x
    (sourceMap_fiberDimensionAt_restrictedIdentity_eq_zero D inferInstance hdim)
  replace hxW : u' ∈ W := (congrArg (· ∈ W) hx).mp hxW
  obtain ⟨_, ⟨V₀, hV, rfl⟩, hxV, hVW⟩ :=
    U'.left.isBasis_affineOpens.exists_subset_of_mem_open hxW W.isOpen
  let V : U'.left.Opens := V₀
  have : Flat (pullback.snd g G.target ≫ G.source).left := flat_of_isCohenMacaulay _ hf hcm
  have : LocallyOfFinitePresentation (pullback.snd g G.target ≫ G.source).left := hhLFP
  let g' := (Over.homMk V.ι : Over.mk (V.ι ≫ U'.hom) ⟶ U') ≫ g
  let R := GroupoidScheme.restrict G g'
  obtain ⟨h₁, h₂, h₃⟩ := sourceMap_restrict_opens G g V (locallyQuasiFinite_restrictOpen
    D.sourceMap.left (V := (pullback.fst g G.target).left ⁻¹ᵁ V) (fun _ hz ↦ hVW hz) hW)
  exact ⟨_, g', ⟨u', hxV⟩, hgu, hV, inferInstanceAs (IsImmersion (V.ι ≫ g.left)),
    inferInstanceAs (LocallyOfFinitePresentation (V.ι ≫ g.left)), ⟨h₁, h₂, h₃⟩,
    ⟨restriction_source_mem G g' R _ h₁, restriction_source_mem G g' R _ h₂,
      restriction_source_mem G g' R _ h₃⟩,
    ⟨restriction_target_mem G g' R _ h₁, restriction_target_mem G g' R _ h₂,
      restriction_target_mem G g' R _ h₃⟩⟩

end AlgebraicGeometry
