/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteFlatQuotientKernelPair.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
public import SchemeTheory.GroupoidSchemes.Basic
public import SchemeTheory.TopologiesOnSchemes.Fppf.Continuous

/-!
# A morphism representing a quotient sheaf has the relation for its kernel pair

Let `R ⟶ U ⨯ U` be an equivalence relation on a scheme `U` over `S`, and let `f : U ⟶ M` be a
morphism of `S`-schemes through which the projection onto the fppf quotient sheaf `U/R` factors by
an injective map of presheaves.  Then `R = U ×_M U`.  This is the converse of
`AlgebraicGeometry.quotientSheaf_isRepresented_of_isPullback`.

## Main results

* `DCAG.Groupoids.isPullback_of_quotientSheafFactor`: the statement for a relation on a site.
* `AlgebraicGeometry.isPullback_of_quotientSheaf_isRepresented`: the statement for a groupoid scheme
  whose quotient sheaf is represented by `M` on one big fppf site.

## References

* [Stacks Project, Tag 022P](https://stacks.math.columbia.edu/tag/022P)
* [Stacks Project, Tag 0265](https://stacks.math.columbia.edu/tag/0265)
* [Stacks Project, Tag 02VG](https://stacks.math.columbia.edu/tag/02VG)
* [Stacks Project, Tag 000R](https://stacks.math.columbia.edu/tag/000R)
* [Stacks Project, Tag 07S6](https://stacks.math.columbia.edu/tag/07S6)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v

namespace DCAG.Groupoids

variable {S : Scheme.{u}}

/-- The value on a point `z` of a factorization of `f` through the quotient sheaf is `z ≫ f`. -/
private theorem app_toQuotientSheaf_apply {C : Type v} [Category.{u} C]
    (J : GrothendieckTopology C) [HasSheafify J (Type u)]
    (F : C ⥤ Over S) {U R M : Over S} (j : PreRelation R U)
    (f : U ⟶ M) (q : (quotientSheaf J F j).obj ⟶ points F M)
    (hfac : toQuotientSheaf J F j ≫ q = F.op.whiskerLeft (yoneda.map f))
    {T : C} (z : ToType ((points F U).obj (op T))) :
    q.app (op T) ((toQuotientSheaf J F j).app (op T) z) = z ≫ f :=
  ConcreteCategory.congr_hom (NatTrans.congr_app hfac (op T)) z

/-- Let `f : U ⟶ M` be the composite of the projection onto the quotient sheaf and an injective map
of presheaves. Two points of `U` with the same composite with `f` are related. -/
theorem rel_of_comp_eq_comp {C : Type v} [Category.{u} C] (J : GrothendieckTopology C)
    [HasSheafify J (Type u)] [J.WEqualsLocallyBijective (Type u)]
    (F : C ⥤ Over S) [F.Full] {U R M : Over S} (X : C) (hXU : F.obj X = U)
    (j : PreRelation R U) [hmonoj : Mono j] (hj : IsPreEquivalenceRelation j)
    (hRsh : Presheaf.IsSheaf J (points F R))
    (hUsh : Presheaf.IsSheaf J (points F U))
    (f : U ⟶ M) (q : (quotientSheaf J F j).obj ⟶ points F M)
    (hinj : ∀ (T : Cᵒᵖ) (x y : ToType ((quotientSheaf J F j).obj.obj T)),
      q.app T x = q.app T y → x = y)
    (hfac : toQuotientSheaf J F j ≫ q = F.op.whiskerLeft (yoneda.map f))
    {T : C} {a b : F.obj T ⟶ U} (hab : a ≫ f = b ≫ f) : j.Rel a b := by
  subst hXU
  have h1 : (toQuotientSheaf J F j).app (op T) a = (toQuotientSheaf J F j).app (op T) b :=
    hinj (op T) _ _ (by rw [app_toQuotientSheaf_apply J F j f q hfac,
      app_toQuotientSheaf_apply J F j f q hfac, hab])
  obtain ⟨x, hx⟩ := F.map_surjective (X := T) (Y := X) a
  obtain ⟨y, hy⟩ := F.map_surjective (X := T) (Y := X) b
  subst hx hy
  refine (quotientChart_app_eq_iff_rel J F X j hj hRsh hUsh x y).mp ?_
  rw [quotientChart_app, quotientChart_app]
  exact h1

/-- A morphism `f` that factors through the quotient sheaf identifies the target and the source of
the pre-relation `R`, if `R` comes from an object of the site. -/
theorem target_comp_eq_source_comp_of_quotientSheafFactor {C : Type v} [Category.{u} C]
    (J : GrothendieckTopology C) [HasSheafify J (Type u)]
    (F : C ⥤ Over S) {U R M : Over S} (X : C) (hXU : F.obj X = U)
    (j : PreRelation R U)
    (f : U ⟶ M) (q : (quotientSheaf J F j).obj ⟶ points F M)
    (hfac : toQuotientSheaf J F j ≫ q = F.op.whiskerLeft (yoneda.map f))
    {Z : C} (e : F.obj Z ≅ R) : j.target ≫ f = j.source ≫ f := by
  subst hXU
  have hsq : (toQuotientSheaf J F j).app (op Z) (e.hom ≫ j.source) =
      (toQuotientSheaf J F j).app (op Z) (e.hom ≫ j.target) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (sourceMap_toQuotientSheaf J F j) (op Z))
      e.hom
  have h2 : (e.hom ≫ j.source) ≫ f = (e.hom ≫ j.target) ≫ f := by
    rw [← app_toQuotientSheaf_apply J F j f q hfac, ← app_toQuotientSheaf_apply J F j f q hfac,
      hsq]
  rw [Category.assoc, Category.assoc] at h2
  exact ((cancel_epi e.hom).mp h2).symm

/-- Let `j` be a relation on `U`, an equivalence relation on points, and let `f : U ⟶ M` be the
composite of the projection onto the quotient sheaf and an injective map of presheaves. If `U ×_M U`
comes from an object of the site, then the target and source maps of `j` are the kernel pair of
`f`. -/
theorem isPullback_of_quotientSheafFactor {C : Type v} [Category.{u} C]
    (J : GrothendieckTopology C) [HasSheafify J (Type u)] [J.WEqualsLocallyBijective (Type u)]
    (F : C ⥤ Over S) [F.Full] {U R M : Over S} (X : C) (hXU : F.obj X = U)
    (j : PreRelation R U) [hmonoj : Mono j] (hj : IsPreEquivalenceRelation j)
    (hRsh : Presheaf.IsSheaf J (points F R))
    (hUsh : Presheaf.IsSheaf J (points F U))
    (f : U ⟶ M) (hw : j.target ≫ f = j.source ≫ f)
    (q : (quotientSheaf J F j).obj ⟶ points F M)
    (hinj : ∀ (T : Cᵒᵖ) (x y : ToType ((quotientSheaf J F j).obj.obj T)),
      q.app T x = q.app T y → x = y)
    (hfac : toQuotientSheaf J F j ≫ q = F.op.whiskerLeft (yoneda.map f))
    {Y : C} (e : F.obj Y ≅ pullback f f) :
    IsPullback j.target j.source f f := by
  obtain ⟨r, hr1, hr2⟩ := rel_of_comp_eq_comp J F X hXU j hj hRsh hUsh f q hinj hfac
    (T := Y) (a := e.hom ≫ pullback.fst f f) (b := e.hom ≫ pullback.snd f f)
    (by rw [Category.assoc, Category.assoc, pullback.condition])
  have hg1 : (e.inv ≫ r) ≫ j.target = pullback.fst f f := by
    rw [Category.assoc, hr1, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hg2 : (e.inv ≫ r) ≫ j.source = pullback.snd f f := by
    rw [Category.assoc, hr2, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hk : IsIso (pullback.lift j.target j.source hw) := by
    refine ⟨e.inv ≫ r, ?_, ?_⟩
    · refine PreRelation.ext_of_target_of_source j ?_ ?_
      · rw [Category.assoc, hg1, pullback.lift_fst, Category.id_comp]
      · rw [Category.assoc, hg2, pullback.lift_snd, Category.id_comp]
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, hg1, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, hg2, Category.id_comp]
  exact IsPullback.of_iso_pullback ⟨hw⟩ (asIso (pullback.lift j.target j.source hw))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end DCAG.Groupoids

namespace AlgebraicGeometry

open DCAG.Groupoids

/-- Let `(U, R, s, t, c)` be a groupoid scheme over `S` whose pre-relation `(t, s)` is an
equivalence relation, and let `f : U ⟶ M` represent the fppf quotient sheaf `U/R` on one big fppf
site of `S` that contains `U` and `R`. Then `(t, s)` is the kernel pair of `f`, that is, `R = U ×_M
U`. -/
@[sga "3 IV 4.6.5" "Converse direction"]
theorem isPullback_of_quotientSheaf_isRepresented {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsEquivalenceRelation G.target G.source] {M : Over S} (f : G.objects ⟶ M)
    (B : BigFppfSite.{u}) (hS : B.Contains S)
    (hU : B.Contains G.objects.left) (hR : B.Contains G.arrows.left)
    (hrep :
      let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
      let J := BigFppfOver.topology B S hS
      let j : PreRelation G.arrows G.objects := prod.lift G.target G.source
      ∃ hM : Presheaf.IsSheaf J (points F M),
        ∃ q : quotientSheaf J F j ⟶ (⟨points F M, hM⟩ : Sheaf J (Type u)),
          IsIso q ∧ toQuotientSheaf J F j ≫ q.hom = F.op.whiskerLeft (yoneda.map f)) :
    IsPullback G.target G.source f f := by
  obtain ⟨hM, q, hq, hfac⟩ := hrep
  let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
  have : F.Full := inferInstanceAs (Over.post (X := B.obj hS) B.inclusion).Full
  let J := BigFppfOver.topology B S hS
  let j : PreRelation G.arrows G.objects := prod.lift G.target G.source
  have htgt : PreRelation.target j = G.target := prod.lift_fst G.target G.source
  have hsrc : PreRelation.source j = G.source := prod.lift_snd G.target G.source
  obtain ⟨hmono, hequiv⟩ := (isEquivalenceRelation_iff_mono_and_isPreEquivalenceRelation j).mp
    (by rw [htgt, hsrc]; infer_instance)
  have hinj (T : (BigFppfOver B S hS)ᵒᵖ) (x y : ToType ((quotientSheaf J F j).obj.obj T))
      (h : q.hom.app T x = q.hom.app T y) : x = y :=
    have : IsIso q.hom := (sheafToPresheaf _ _).map_isIso q
    ((isIso_iff_bijective (q.hom.app T)).mp inferInstance).1 h
  have hP : B.Contains (pullback f f).left :=
    (Scheme.size_congr (PreservesPullback.iso (Over.forget S) f f)).trans_lt
      (Scheme.size_pullback_lt f.left f.left hU hU)
  let siteObj (Z : Over S) (hZ : B.Contains Z.left) : BigFppfOver B S hS :=
    Over.mk (X := B.obj hS) (Y := B.obj hZ) (ObjectProperty.homMk Z.hom)
  have hw := target_comp_eq_source_comp_of_quotientSheafFactor J F (siteObj G.objects hU) rfl
    j f q.hom hfac (Z := siteObj G.arrows hR) (Iso.refl _)
  have hpb := isPullback_of_quotientSheafFactor J F (siteObj G.objects hU) rfl j hequiv
    (BigFppfOver.isSheaf_post_inclusion_op_comp_yoneda_obj B S hS G.arrows)
    (BigFppfOver.isSheaf_post_inclusion_op_comp_yoneda_obj B S hS G.objects)
    f hw q.hom hinj hfac (Y := siteObj (pullback f f) hP) (Iso.refl _)
  exact htgt ▸ hsrc ▸ hpb

end AlgebraicGeometry

end
