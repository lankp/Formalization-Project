/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiFiniteLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Schemes.BaseChange.Points
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiFinite
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import SchemeTheory.Descent.Germ.InducedProperty
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.Flat
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Fibre
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Locus

/-!
# The quasi-finite locus of a morphism of algebraic spaces

## Main results

* `AlgebraicGeometry.quasiFiniteAt_iff_hasRepresentativeWithProperty`: quasi-finiteness of a
  morphism of schemes at a point is a property of its germ.
* `AlgebraicGeometry.Space.isOpen_setOf_isQuasiFiniteAt`,
  `AlgebraicGeometry.Space.setOf_isQuasiFiniteAt_eq_preimage_of_isPullback`: **Stacks 0ABM**, the
  quasi-finite locus is open and commutes with base change.
* `AlgebraicGeometry.Space.finite_setOf_mapsTo_and_isQuasiFiniteAt`: a morphism of finite type is
  quasi-finite at only finitely many points over a given point ([Stacks, Tag 0ABN]).

## References

* [Stacks Project, Tag 0ABM](https://stacks.math.columbia.edu/tag/0ABM)
* [Stacks Project, Tag 0ABN](https://stacks.math.columbia.edu/tag/0ABN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A morphism of schemes locally of finite type is quasi-finite at a point exactly when its germ
there is represented by a morphism which is locally of finite type and locally quasi-finite. -/
theorem quasiFiniteAt_iff_hasRepresentativeWithProperty {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (x : X) :
    quasiFiniteAt f x ↔
      MorphismOfGerms.HasRepresentativeWithProperty
        ((@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
          (@LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u}))
        (MorphismOfGerms.ofSchemeHom f x) := by
  constructor
  · intro hq
    have hxW : x ∈ quasiFiniteLocus f := (mem_quasiFiniteLocus_iff f x).2 hq
    refine ⟨{ source := quasiFiniteLocus f
              mem_source := hxW
              hom := (quasiFiniteLocus f).ι ≫ f
              map_point := rfl }, ?_, ⟨inferInstance, inferInstance⟩⟩
    exact MorphismOfGerms.mk_eq_mk_iff.mpr ⟨quasiFiniteLocus f, hxW, le_rfl, le_top, by simp⟩
  · rintro ⟨r, hr, hP⟩
    have hagree : r.AgreeNear
        ({ source := ⊤, mem_source := by simp, hom := X.topIso.hom ≫ f,
            map_point := rfl } : MorphismOfGerms.Representative ⟨X, x⟩ ⟨Y, f x⟩) :=
      MorphismOfGerms.mk_eq_mk_iff.mp hr
    obtain ⟨W, hxW, hWr, hWtop, heq⟩ := hagree
    have _ : LocallyOfFiniteType r.hom := hP.1
    have _ : LocallyQuasiFinite r.hom := hP.2
    have hrestrict : W.ι ≫ f = X.homOfLE hWr ≫ r.hom := by
      rw [heq, ← Category.assoc]
      exact (congrArg (fun k ↦ k ≫ f) (by simp : X.homOfLE hWtop ≫ X.topIso.hom = W.ι)).symm
    have hW : LocallyOfFiniteType (W.ι ≫ f) ∧ LocallyQuasiFinite (W.ι ≫ f) := by
      rw [hrestrict]; exact ⟨inferInstance, inferInstance⟩
    refine ⟨finiteTypeAt_of_locallyOfFiniteType f x, ?_⟩
    have hqW := (forall_quasiFiniteAt_iff (W.ι ≫ f)).mpr hW ⟨x, hxW⟩
    exact (Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion
      (f := W.ι) (g := f) (x := ⟨x, hxW⟩)).mp hqW.2

namespace Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 0ABM, (1).** The set of points at which a morphism is quasi-finite is open. -/
@[stacks 0ABM "part (1): the quasi-finite locus is open"]
theorem isOpen_setOf_isQuasiFiniteAt (f : X ⟶ Y) :
    IsOpen {x | IsQuasiFiniteAt B S hS f x} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨U, hU, x', rfl, hqf⟩
  exact ⟨Set.range (pointsMap B S hS U.toFunctor U.ι),
    by rintro _ ⟨y, rfl⟩; exact ⟨U, hU, y, rfl, hqf⟩,
    isOpen_range_pointsMap_of_isOpenImmersion B S hS U.ι hU.2, x', rfl⟩

/-- **Stacks 0ABM, (2).** Let `f` be locally of finite type. The quasi-finite locus of a base change
of `f` is the preimage of the quasi-finite locus of `f`. -/
@[stacks 0ABM "part (2): the locus commutes with base change"]
theorem setOf_isQuasiFiniteAt_eq_preimage_of_isPullback
    {X₁ X₀ Y₁ Y₀ : AlgebraicSpaces B S hS} {g' : X₁ ⟶ X₀} {f' : X₁ ⟶ Y₁} {f : X₀ ⟶ Y₀}
    {g : Y₁ ⟶ Y₀} (sq : IsPullback g' f' f g)
    (hf : IsLocallyOfFiniteType B S hS f.hom) :
    {x' | IsQuasiFiniteAt B S hS f'.hom x'} =
      pointsMap B S hS X₁.1 g'.hom ⁻¹' {x | IsQuasiFiniteAt B S hS f.hom x} :=
  Set.ext fun x' ↦ isQuasiFiniteAt_iff_of_isPullback B S hS
    (AlgebraicSpaces.isPullback_hom B S hS sq).flip X₀.property Y₀.property Y₁.property hf x'

/-- **Stacks 0ABN.** A morphism of finite type is quasi-finite at finitely many points over a given
point of the target. -/
@[stacks 0ABN]
theorem finite_setOf_mapsTo_and_isQuasiFiniteAt
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y) (hf : IsFiniteType B S hS f) (y : points B S hS Y) :
    {x : points B S hS X |
      pointsMap B S hS X f x = y ∧ IsQuasiFiniteAt B S hS f x}.Finite := by
  obtain ⟨q, rfl⟩ := Quot.exists_rep y
  let K := q.siteObject B S hS Y
  let α : yoneda.obj K ⟶ Y := fieldMorphism B S hS Y q
  have hK := isAlgebraicSpace_yoneda B S hS K
  have : HasPullback α f := HasLimitsOfShape.has_limit _
  have sq := IsPullback.of_hasPullback α f
  have hW := isAlgebraicSpace_pullback B S hS α f hK hX hY
  have hp := IsFiniteType.of_isPullback B S hS sq hX hY hf
  have hsub : Subsingleton ((BigFppfOver.toScheme B S hS).obj K) :=
    inferInstanceAs (Subsingleton (Spec (.of q.carrier)))
  obtain ⟨U, a, hU, hs, ha⟩ := (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS
    _ hW).1 (hf.2 _ hK (isQuasiCompactSpace_yoneda_obj B S hS inferInstance) α)
  obtain ⟨m, hm⟩ := yoneda.map_surjective (a ≫ pullback.fst α f)
  have ha' := (isEtale_iff_presheaf_of_yoneda B S hS a).1 ha
  have h1 := presheaf_etale_of_iso B S hS (Iso.refl (yoneda.obj K))
  have hcomm : yoneda.map m ≫ 𝟙 _ = a ≫ pullback.fst α f := by rw [Category.comp_id, hm]
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map m) := hp.1 U K a _ m ha' h1 hcomm
  have : QuasiCompact ((BigFppfOver.toScheme B S hS).map m) := quasiCompact_of_compactSpace _
  refine ((finite_setOf_mapsTo_and_quasiFiniteAt ((BigFppfOver.toScheme B S hS).map m)
    (IsLocalRing.closedPoint q.carrier)).image fun u ↦ pointsMap B S hS _ (a ≫ pullback.snd α f)
      ((pointsEquivScheme B S hS U).symm u)).subset ?_
  rintro x ⟨hxy, hxf⟩
  obtain ⟨w, -, rfl⟩ := exists_points_of_isPullback B S hS sq _ x
    ((AlgebraicGeometry.Space.FieldValuedPoint.pointsMap_class_tautological B S hS q).trans
      hxy.symm)
  obtain ⟨w', rfl⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS _ hW U a).1 hs w
  obtain ⟨u, rfl⟩ := (pointsEquivScheme B S hS U).symm.surjective w'
  exact ⟨u, ⟨Subsingleton.elim _ _, (isQuasiFiniteAt_pointsMap_iff B S hS hW hK hp.1 ha' h1 hcomm
    u).1 ((isQuasiFiniteAt_iff_of_isPullback B S hS sq hX hY hK hf.1 _).2 hxf)⟩,
    pointsMap_comp_apply B S hS _ _ _⟩

end Space

end AlgebraicGeometry

end
