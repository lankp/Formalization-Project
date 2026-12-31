/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/QuotientSheaf/Representability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Preliminaries.Categories.FibredOneMorphism
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Stackification.UniversalProperty
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf

/-!
# A criterion for a quotient sheaf to be represented

Let `j : R ⟶ U ×_S U` be a pre-relation over `S` and let `f : U ⟶ M` be a morphism of
`S`-schemes equalizing the source and the target of `j`. Then `f` descends to a canonical map
`U/R ⟶ h_M` of sheaves, and that map is an isomorphism — so `M` represents the quotient sheaf
— as soon as `f` induces a surjection of sheaves and `(t, s) : R ⟶ U ×_M U` induces a
surjection of sheaves.

## Main definitions

* `DCAG.Groupoids.quotientPresheafToPoints` is the descent of `h_f` to the quotient
  presheaf, and `DCAG.Groupoids.quotientSheafToPoints` is its descent to the quotient sheaf.

## Main results

* `DCAG.Groupoids.isIso_quotientSheafToPoints` says that `M` represents `U/R` under the two
  surjectivity hypotheses.
* `DCAG.Groupoids.quotientPresheafToPoints_isLocallyInjective`: the descent to the quotient
  presheaf is locally injective when `(t, s) : R ⟶ U ×_M U` induces a surjection of sheaves.
* `DCAG.Groupoids.toQuotientSheaf_comp_quotientSheafToPoints` and
  `DCAG.Groupoids.toQuotientPresheaf_comp_quotientPresheafToPoints` identify the composites
  of the canonical projections with these maps as `h_f`.

## References

* [Stacks Project, Tag 03C5](https://stacks.math.columbia.edu/tag/03C5)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace DCAG.Groupoids

variable {S : Scheme.{u}} {C : Type v} [Category.{w} C]

/-- A morphism `f : U ⟶ M` equalizing the source and the target of a pre-relation induces a
map of functors of points which coequalizes the two maps of that pre-relation. -/
theorem sourceMap_comp_yonedaMap (F : C ⥤ Over S) {R U M : Over S} (j : PreRelation R U)
    (f : U ⟶ M) (hf : j.target ≫ f = j.source ≫ f) :
    sourceMap F j ≫ F.op.whiskerLeft (yoneda.map f) =
      targetMap F j ≫ F.op.whiskerLeft (yoneda.map f) := by
  ext X r
  change r ≫ j.source ≫ f = r ≫ j.target ≫ f
  exact congrArg (fun k ↦ r ≫ k) hf.symm

/-- The descent to the quotient presheaf of the map of functors of points of a morphism
`f : U ⟶ M` equalizing the source and the target of a pre-relation. -/
noncomputable def quotientPresheafToPoints (F : C ⥤ Over S) {R U M : Over S}
    (j : PreRelation R U) (f : U ⟶ M) (hf : j.target ≫ f = j.source ≫ f) :
    quotientPresheaf F j ⟶ points F M :=
  coequalizer.desc (F.op.whiskerLeft (yoneda.map f)) (sourceMap_comp_yonedaMap F j f hf)

/-- The descent to the quotient presheaf agrees with the map of functors of points of `f`. -/
theorem toQuotientPresheaf_comp_quotientPresheafToPoints (F : C ⥤ Over S) {R U M : Over S}
    (j : PreRelation R U) (f : U ⟶ M) (hf : j.target ≫ f = j.source ≫ f) :
    toQuotientPresheaf F j ≫ quotientPresheafToPoints F j f hf =
      F.op.whiskerLeft (yoneda.map f) := by
  simp [quotientPresheafToPoints]

/-- If `R` covers `U ×_M U` locally, then the descent of `h_f` to the quotient presheaf is
locally injective. -/
theorem quotientPresheafToPoints_isLocallyInjective (J : GrothendieckTopology C)
    (F : C ⥤ Over S) {R U M : Over S} (j : PreRelation R U) (f : U ⟶ M)
    (hf : j.target ≫ f = j.source ≫ f)
    (hR : Presheaf.IsLocallySurjective J
      (F.op.whiskerLeft (yoneda.map (pullback.lift j.target j.source hf)))) :
    Presheaf.IsLocallyInjective J (quotientPresheafToPoints F j f hf) := by
  refine ⟨fun {X} a b hab ↦ ?_⟩
  obtain ⟨x, rfl⟩ := quotientProjection_surjective F j X a
  obtain ⟨y, rfl⟩ := quotientProjection_surjective F j X b
  have hθ (z : F.obj X.unop ⟶ U) :
      (quotientPresheafToPoints F j f hf).app X ((toQuotientPresheaf F j).app X z) = z ≫ f :=
    congrArg (fun η ↦ η.app X z) (toQuotientPresheaf_comp_quotientPresheafToPoints F j f hf)
  have hxy : x ≫ f = y ≫ f := (hθ x).symm.trans (hab.trans (hθ y))
  refine J.superset_covering ?_ (Presheaf.imageSieve_mem J
    (F.op.whiskerLeft (yoneda.map (pullback.lift j.target j.source hf)))
    (pullback.lift x y hxy : F.obj X.unop ⟶ _))
  rintro Y g ⟨r, hr⟩
  have hr' : r ≫ pullback.lift j.target j.source hf = F.map g ≫ pullback.lift x y hxy := hr
  have htarget : r ≫ j.target = F.map g ≫ x := by
    simpa only [Category.assoc, pullback.lift_fst] using congrArg (· ≫ pullback.fst f f) hr'
  have hsource : r ≫ j.source = F.map g ≫ y := by
    simpa only [Category.assoc, pullback.lift_snd] using congrArg (· ≫ pullback.snd f f) hr'
  have hrel : (toQuotientPresheaf F j).app (op Y) (r ≫ j.source) =
      (toQuotientPresheaf F j).app (op Y) (r ≫ j.target) :=
    congrArg (fun η ↦ η.app (op Y) r) (coequalizer.condition (sourceMap F j) (targetMap F j))
  rw [htarget, hsource] at hrel
  change (quotientPresheaf F j).map g.op _ = (quotientPresheaf F j).map g.op _
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  exact hrel.symm

variable (J : GrothendieckTopology C) [HasSheafify J (Type u)]

/-- The descent to the quotient sheaf of the map of functors of points of a morphism
`f : U ⟶ M` equalizing the source and the target of a pre-relation, as a map into the sheaf of
points of `M`. -/
noncomputable def quotientSheafToPoints (F : C ⥤ Over S) {R U M : Over S}
    (j : PreRelation R U) (f : U ⟶ M) (hf : j.target ≫ f = j.source ≫ f)
    (hM : Presheaf.IsSheaf J (points F M)) :
    quotientSheaf J F j ⟶ (⟨points F M, hM⟩ : Sheaf J (Type u)) :=
  quotientSheafDesc J F j ⟨points F M, hM⟩ (F.op.whiskerLeft (yoneda.map f))
    (sourceMap_comp_yonedaMap F j f hf)

/-- The descent to the quotient sheaf agrees with the map of functors of points of `f`. -/
theorem toQuotientSheaf_comp_quotientSheafToPoints (F : C ⥤ Over S) {R U M : Over S}
    (j : PreRelation R U) (f : U ⟶ M) (hf : j.target ≫ f = j.source ≫ f)
    (hM : Presheaf.IsSheaf J (points F M)) :
    toQuotientSheaf J F j ≫ (quotientSheafToPoints J F j f hf hM).hom =
      F.op.whiskerLeft (yoneda.map f) :=
  toQuotientSheaf_quotientSheafDesc J F j ⟨points F M, hM⟩ (F.op.whiskerLeft (yoneda.map f))
    (sourceMap_comp_yonedaMap F j f hf)

/-- Let `f : U ⟶ M` equalize the source and the target of a pre-relation
`j : R ⟶ U ×_S U`, let the functor of points of `M` be a sheaf, let `f` induce a locally
surjective map of functors of points, and let `(t, s) : R ⟶ U ×_M U` induce a locally
surjective map of functors of points. Then `M` represents the quotient sheaf `U/R`: the
canonical map `U/R ⟶ h_M` is an isomorphism. -/
theorem isIso_quotientSheafToPoints (F : C ⥤ Over S) {R U M : Over S} (j : PreRelation R U)
    (f : U ⟶ M) (hf : j.target ≫ f = j.source ≫ f)
    (hM : Presheaf.IsSheaf J (points F M))
    (hU : Presheaf.IsLocallySurjective J (F.op.whiskerLeft (yoneda.map f)))
    (hR : Presheaf.IsLocallySurjective J
      (F.op.whiskerLeft (yoneda.map (pullback.lift j.target j.source hf)))) :
    IsIso (quotientSheafToPoints J F j f hf hM) := by
  let θ := quotientPresheafToPoints F j f hf
  let q := quotientSheafToPoints J F j f hf hM
  have hπθ := toQuotientPresheaf_comp_quotientPresheafToPoints F j f hf
  have hηq : toSheafify J (quotientPresheaf F j) ≫ q.hom = θ := toSheafify_sheafifyLift ..
  have : Presheaf.IsLocallySurjective J θ :=
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac J hπθ
  have := quotientPresheafToPoints_isLocallyInjective J F j f hf hR
  obtain ⟨g, hg, -⟩ := Presheaf.existsUnique_hom_of_isLocallyBijective J θ
    (toSheafify J (quotientPresheaf F j)) (quotientSheaf J F j).property
  obtain ⟨k, -, hk⟩ := Presheaf.existsUnique_hom_of_isLocallyBijective J θ θ hM
  refine ⟨⟨g⟩, Sheaf.hom_ext (sheafify_hom_ext J _ _ (quotientSheaf J F j).property ?_),
    Sheaf.hom_ext ((hk _ ?_).trans (hk (𝟙 _) (Category.comp_id θ)).symm)⟩
  · change toSheafify J _ ≫ q.hom ≫ g = toSheafify J _ ≫ 𝟙 _
    rw [reassoc_of% hηq, hg, Category.comp_id]
  · change θ ≫ g ≫ q.hom = θ
    rw [reassoc_of% hg, hηq]

/-- Under the hypotheses of `isIso_quotientSheafToPoints`, the quotient sheaf `U/R` is isomorphic to
the functor of points of `M`, compatibly with the maps from `U`. -/
theorem quotientSheaf_isRepresentedBy_of_locallySurjective (F : C ⥤ Over S) {R U M : Over S}
    (j : PreRelation R U) (f : U ⟶ M) (hf : j.target ≫ f = j.source ≫ f)
    (hM : Presheaf.IsSheaf J (points F M))
    (hU : Presheaf.IsLocallySurjective J (F.op.whiskerLeft (yoneda.map f)))
    (hR : Presheaf.IsLocallySurjective J
      (F.op.whiskerLeft (yoneda.map (pullback.lift j.target j.source hf)))) :
    ∃ q : quotientSheaf J F j ⟶ (⟨points F M, hM⟩ : Sheaf J (Type u)),
      IsIso q ∧ toQuotientSheaf J F j ≫ q.hom = F.op.whiskerLeft (yoneda.map f) :=
  ⟨quotientSheafToPoints J F j f hf hM, isIso_quotientSheafToPoints J F j f hf hM hU hR,
    toQuotientSheaf_comp_quotientSheafToPoints J F j f hf hM⟩

end DCAG.Groupoids

end
