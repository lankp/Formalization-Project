/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuotientAlgebraic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Schemes.Points.FieldValued
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Preliminaries.SitesAndSheaves.FiniteLimits
public import SchemeTheory.GroupoidSchemes.Relations.PreRelations
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification

/-!
# The quotient sheaf of an equivalence relation

Let `j : R ⟶ U ⨯ U` be an equivalence relation on an `S`-scheme `U` that belongs to a site of
`S`-schemes. The quotient map `h_U ⟶ U/R` to the quotient sheaf is locally surjective, and
`h_U ×_{U/R} h_U` is `R`.

## Main definitions

* `DCAG.Groupoids.relQuotPresheaf`: the presheaf of equivalence classes of points of `U`.
* `DCAG.Groupoids.yonedaToPoints`: the comparison of the presheaf represented by an object of the
  site with the functor of points of its `S`-scheme.
* `DCAG.Groupoids.pointsYonedaIso`: its inverse for a fully faithful functor to `S`-schemes, as an
  isomorphism.
* `DCAG.Groupoids.quotientChart`: the quotient map `h_U ⟶ U/R`.
* `DCAG.Groupoids.relSieve`: the sieve of arrows along which two points of `U` become related.

## Main results

* `DCAG.Groupoids.toQuotientPresheaf_app_eq_iff_rel`: two points of `U` have the same image in the
  quotient presheaf if and only if they are related.
* `DCAG.Groupoids.isLocallySurjective_quotientChart`: the quotient map is locally surjective.
* `DCAG.Groupoids.quotientChart_app_eq_iff_rel`, `DCAG.Groupoids.isPullback_quotientChart`: two
  points of `U` have the same image in the quotient sheaf if and only if they are related; `R` is
  the fibre product of the quotient map with itself.
* `AlgebraicGeometry.isAlgebraicSpace_quotientSheaf_of_chart`: the quotient sheaf is an algebraic
  space if its diagonal is representable and the quotient map is surjective and étale.

## References

* [Stacks Project, Tag 0265](https://stacks.math.columbia.edu/tag/0265)
* [Stacks Project, Tag 02VG](https://stacks.math.columbia.edu/tag/02VG)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace DCAG.Groupoids

/-! ### Pointwise equivalence relations -/

variable {S : Scheme.{u}}

/-- An étale equivalence relation is a monomorphism. -/
theorem mono_of_isEtaleEquivalenceRelation {R U : Over S} (j : PreRelation R U)
    [IsEtaleEquivalenceRelation j] : Mono j :=
  ((isEquivalenceRelation_iff_mono_and_isPreEquivalenceRelation j).mp inferInstance).1

/-- An étale equivalence relation on `U` induces an equivalence relation on the `T`-valued points
of `U` for every `S`-scheme `T`. -/
theorem isPreEquivalenceRelation_of_isEtaleEquivalenceRelation {R U : Over S}
    (j : PreRelation R U) [IsEtaleEquivalenceRelation j] : IsPreEquivalenceRelation j :=
  ((isEquivalenceRelation_iff_mono_and_isPreEquivalenceRelation j).mp inferInstance).2

/-- Let `j : R ⟶ U ⨯ U` be a monomorphism.  Two points of `R` with the same target and the same
source are equal. -/
theorem PreRelation.ext_of_target_of_source {R U : Over S} (j : PreRelation R U) [Mono j]
    {T : Over S} {a b : T ⟶ R} (ht : a ≫ j.target = b ≫ j.target)
    (hs : a ≫ j.source = b ≫ j.source) : a = b := by
  refine (cancel_mono j).mp (prod.hom_ext ?_ ?_)
  · simpa only [Category.assoc] using ht
  · simpa only [Category.assoc] using hs

/-- An étale equivalence relation is locally of finite type. -/
theorem locallyOfFiniteType_isEtaleEquivalenceRelation {R U : Over S} (j : PreRelation R U)
    [IsEtaleEquivalenceRelation j] : LocallyOfFiniteType j.left := by
  have : LocallyOfFiniteType (j.left ≫ (prod.fst (X := U) (Y := U)).left) := by
    change LocallyOfFiniteType (PreRelation.target j).left
    infer_instance
  exact locallyOfFiniteType_of_comp j.left (prod.fst (X := U) (Y := U)).left

variable {C : Type v} [Category.{u} C]

/-- The restriction of a point of an `S`-scheme along an arrow of the site is its composite with
that arrow. -/
theorem points_map_op (F : C ⥤ Over S) (Z : Over S) {V W : C} (k : V ⟶ W)
    (r : ToType ((points F Z).obj (op W))) :
    (points F Z).map k.op r = F.map k ≫ r :=
  rfl

/-- The presheaf whose sections over `T` are the `T`-valued points of `U` modulo a pre-relation. -/
def relQuotPresheaf (F : C ⥤ Over S) {R U : Over S} (j : PreRelation R U) : Cᵒᵖ ⥤ Type u where
  obj T := Quot (j.Rel (T := F.obj T.unop))
  map {_ _} g := ↾Quot.map (fun x ↦ F.map g.unop ≫ x) (fun _ _ ⟨r, hx, hy⟩ ↦
    ⟨F.map g.unop ≫ r, by rw [Category.assoc, hx], by rw [Category.assoc, hy]⟩)
  map_id _ := by
    ext x
    induction x using Quot.ind with | _ a => ?_
    simp [Quot.map]
  map_comp _ _ := by
    ext x
    induction x using Quot.ind with | _ a => ?_
    simp [Quot.map]

/-- The projection from the points of `U` to their classes modulo a pre-relation. -/
def toRelQuotPresheaf (F : C ⥤ Over S) {R U : Over S} (j : PreRelation R U) :
    points F U ⟶ relQuotPresheaf F j where
  app _ := ↾Quot.mk _
  naturality _ _ _ := rfl

/-- The two maps `R ⟶ U` of a pre-relation agree after projection to the classes of points. -/
theorem sourceMap_toRelQuotPresheaf (F : C ⥤ Over S) {R U : Over S} (j : PreRelation R U) :
    sourceMap F j ≫ toRelQuotPresheaf F j = targetMap F j ≫ toRelQuotPresheaf F j := by
  ext T r
  exact (Quot.sound ⟨r, rfl, rfl⟩).symm

/-- The comparison of the quotient presheaf of a pre-relation with the presheaf of classes of
points. -/
noncomputable def quotientPresheafToRelQuot (F : C ⥤ Over S) {R U : Over S}
    (j : PreRelation R U) : quotientPresheaf F j ⟶ relQuotPresheaf F j :=
  coequalizer.desc (toRelQuotPresheaf F j) (sourceMap_toRelQuotPresheaf F j)

/-- The comparison of the quotient presheaf with the presheaf of classes of points commutes with the
projections from `U`. -/
theorem toQuotientPresheaf_quotientPresheafToRelQuot (F : C ⥤ Over S) {R U : Over S}
    (j : PreRelation R U) :
    toQuotientPresheaf F j ≫ quotientPresheafToRelQuot F j = toRelQuotPresheaf F j :=
  coequalizer.π_desc _ _

/-- Two points of `U` have the same image in the quotient presheaf of a pre-equivalence relation if
and only if they are related ([Stacks, Tag 02VG], [SGA, 3 IV 3.1.2]). -/
theorem toQuotientPresheaf_app_eq_iff_rel (F : C ⥤ Over S) {R U : Over S}
    (j : PreRelation R U) (hj : IsPreEquivalenceRelation j) {T : Cᵒᵖ}
    (x y : (points F U).obj T) :
    (toQuotientPresheaf F j).app T x = (toQuotientPresheaf F j).app T y ↔
      j.Rel (T := F.obj T.unop) x y := by
  constructor
  · intro h
    have e : ∀ z : ToType ((points F U).obj T),
        (quotientPresheafToRelQuot F j).app T ((toQuotientPresheaf F j).app T z) =
          Quot.mk (j.Rel (T := F.obj T.unop)) z := fun z ↦
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (toQuotientPresheaf_quotientPresheafToRelQuot F j) T) z
    have key : Quot.mk (j.Rel (T := F.obj T.unop)) x = Quot.mk _ y := by
      rw [← e x, ← e y, h]
    exact ((hj (F.obj T.unop)).eqvGen_iff).mp (Quot.eq.mp key)
  · rintro ⟨r, hx, hy⟩
    rw [← hx, ← hy]
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (coequalizer.condition (sourceMap F j) (targetMap F j)) T) r).symm

/-! ### The chart of a quotient sheaf -/

/-- The comparison of the presheaf represented by an object `X` of a site of `S`-schemes with the
functor of points of the `S`-scheme of `X`. -/
def yonedaToPoints (F : C ⥤ Over S) (X : C) : yoneda.obj X ⟶ points F (F.obj X) where
  app T := ↾fun (h : T.unop ⟶ X) ↦ F.map h
  naturality _ _ _ := by
    ext h
    exact F.map_comp _ h

/-- The comparison `DCAG.Groupoids.yonedaToPoints` sends an arrow of the site to its morphism of
schemes. -/
theorem yonedaToPoints_app (F : C ⥤ Over S) (X : C) (T : Cᵒᵖ) (h : T.unop ⟶ X) :
    (yonedaToPoints F X).app T h = F.map h :=
  rfl

/-- If the functor `F` from the site to `S`-schemes is fully faithful, then the points of the
`S`-scheme of `X` are the presheaf represented by `X`; the inverse is
`DCAG.Groupoids.yonedaToPoints`. -/
noncomputable def pointsYonedaIso (F : C ⥤ Over S) [F.Full] [F.Faithful] (X : C) :
    points F (F.obj X) ≅ yoneda.obj X :=
  NatIso.ofComponents (fun _ ↦ (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.symm.toIso)
    fun f ↦ by
      ext g
      simp [points, Functor.FullyFaithful.homEquiv, Functor.FullyFaithful.ofFullyFaithful]

/-- The inverse of `DCAG.Groupoids.pointsYonedaIso` is `DCAG.Groupoids.yonedaToPoints`. -/
theorem pointsYonedaIso_inv (F : C ⥤ Over S) [F.Full] [F.Faithful] (X : C) :
    (pointsYonedaIso F X).inv = yonedaToPoints F X :=
  rfl

/-- If the functor from the site to `S`-schemes is fully faithful, then
`DCAG.Groupoids.yonedaToPoints` is an isomorphism. -/
instance isIso_yonedaToPoints (F : C ⥤ Over S) [F.Full] [F.Faithful] (X : C) :
    IsIso (yonedaToPoints F X) :=
  pointsYonedaIso_inv F X ▸ inferInstance

/-- The functor of points of the `S`-scheme of an object of a subcanonical site is a sheaf. -/
theorem isSheaf_points_obj (J : GrothendieckTopology C) [J.Subcanonical]
    (F : C ⥤ Over S) [F.Full] [F.Faithful] (X : C) :
    Presheaf.IsSheaf J (points F (F.obj X)) :=
  (Presheaf.isSheaf_of_iso_iff (pointsYonedaIso F X)).mpr
    ((isSheaf_iff_isSheaf_of_type J _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _))

/-- The quotient map `h_X ⟶ X/R` to the quotient sheaf of a pre-relation on the `S`-scheme of an
object `X` of the site. -/
noncomputable def quotientChart (J : GrothendieckTopology C) [HasSheafify J (Type u)]
    (F : C ⥤ Over S) (X : C) {R : Over S} (j : PreRelation R (F.obj X)) :
    yoneda.obj X ⟶ (quotientSheaf J F j).obj :=
  yonedaToPoints F X ≫ toQuotientSheaf J F j

/-- The value of the quotient map at an arrow `h : T ⟶ X` of the site. -/
@[simp]
theorem quotientChart_app (J : GrothendieckTopology C) [HasSheafify J (Type u)]
    (F : C ⥤ Over S) (X : C) {R : Over S} (j : PreRelation R (F.obj X)) (T : Cᵒᵖ)
    (h : T.unop ⟶ X) :
    (quotientChart J F X j).app T h = (toQuotientSheaf J F j).app T (F.map h) :=
  rfl

/-- The quotient map corresponds to the class of the identity of `X`. -/
theorem yonedaEquiv_symm_app_toQuotientSheaf (J : GrothendieckTopology C)
    [HasSheafify J (Type u)] (F : C ⥤ Over S) (X : C) {R : Over S}
    (j : PreRelation R (F.obj X)) :
    yonedaEquiv.symm ((toQuotientSheaf J F j).app (op X) (𝟙 (F.obj X))) =
      quotientChart J F X j := by
  rw [Equiv.symm_apply_eq, quotientChart, yonedaEquiv_comp, yonedaEquiv_apply,
    yonedaToPoints_app, F.map_id]

/-- The quotient map `h_X ⟶ X/R` is locally surjective. -/
theorem isLocallySurjective_quotientChart (J : GrothendieckTopology C)
    [HasSheafify J (Type u)] (F : C ⥤ Over S) [F.Full] [F.Faithful] (X : C) {R : Over S}
    (j : PreRelation R (F.obj X)) :
    Presheaf.IsLocallySurjective J (quotientChart J F X j) := by
  have := isLocallySurjective_toQuotientSheaf J F j
  exact Presheaf.isLocallySurjective_comp J _ _

/-- Related points of `X` have the same image in the quotient sheaf. -/
theorem quotientChart_app_eq_of_rel (J : GrothendieckTopology C) [HasSheafify J (Type u)]
    (F : C ⥤ Over S) (X : C) {R : Over S} (j : PreRelation R (F.obj X)) {T : C}
    {x y : T ⟶ X} (h : j.Rel (T := F.obj T) (F.map x) (F.map y)) :
    (quotientChart J F X j).app (op T) x = (quotientChart J F X j).app (op T) y := by
  obtain ⟨r, hx, hy⟩ := h
  have ht : (targetMap F j).app (op T) r = F.map x := hx
  have hs : (sourceMap F j).app (op T) r = F.map y := hy
  rw [quotientChart_app, quotientChart_app, ← ht, ← hs]
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (sourceMap_toQuotientSheaf J F j) (op T)) r).symm

/-- The sieve on `T` of the arrows along which two `T`-valued points of `X` become related. -/
def relSieve (F : C ⥤ Over S) {R : Over S} {X : C} (j : PreRelation R (F.obj X)) {T : C}
    (x y : T ⟶ X) : Sieve T where
  arrows T' g := j.Rel (T := F.obj T') (F.map (g ≫ x)) (F.map (g ≫ y))
  downward_closed := by
    rintro T' T'' g ⟨r, hx, hy⟩ h
    refine ⟨F.map h ≫ r, ?_, ?_⟩
    · rw [Category.assoc, hx, ← F.map_comp, Category.assoc]
    · rw [Category.assoc, hy, ← F.map_comp, Category.assoc]

/-- Two points of `X` with the same image in the quotient sheaf of a pre-equivalence relation are
locally related. -/
theorem relSieve_mem_of_quotientChart_app_eq (J : GrothendieckTopology C)
    [HasSheafify J (Type u)] [J.WEqualsLocallyBijective (Type u)]
    (F : C ⥤ Over S) (X : C) {R : Over S} (j : PreRelation R (F.obj X))
    (hj : IsPreEquivalenceRelation j) {T : C} {x y : T ⟶ X}
    (h : (quotientChart J F X j).app (op T) x = (quotientChart J F X j).app (op T) y) :
    relSieve F j x y ∈ J T := by
  refine J.superset_covering (fun W g hg ↦ ?_)
    (Presheaf.equalizerSieve_mem J (toSheafify J (quotientPresheaf F j))
      ((toQuotientPresheaf F j).app (op T) (F.map x))
      ((toQuotientPresheaf F j).app (op T) (F.map y)) h)
  change j.Rel (F.map (g ≫ x)) (F.map (g ≫ y))
  rw [Presheaf.equalizerSieve_apply] at hg
  rw [F.map_comp, F.map_comp]
  exact (toQuotientPresheaf_app_eq_iff_rel F j hj _ _).1
    (((NatTrans.naturality_apply (toQuotientPresheaf F j) g.op (F.map x)).trans hg).trans
      (NatTrans.naturality_apply (toQuotientPresheaf F j) g.op (F.map y)).symm)

/-- Let `j : R ⟶ X ⨯ X` be a monomorphism, and let the functors of points of `R` and `X` be
sheaves.  Two points of `X` that are locally related are related. -/
theorem rel_of_relSieve_mem (J : GrothendieckTopology C) (F : C ⥤ Over S)
    {R : Over S} {X : C} (j : PreRelation R (F.obj X)) [Mono j]
    (hR : Presheaf.IsSheaf J (points F R))
    (hX : Presheaf.IsSheaf J (points F (F.obj X)))
    {T : C} {x y : T ⟶ X} (h : relSieve F j x y ∈ J T) :
    j.Rel (F.map x) (F.map y) := by
  classical
  let fam : Presieve.FamilyOfElements (points F R) (relSieve F j x y).arrows :=
    fun _ _ hg ↦ hg.choose
  have hfam₁ : ∀ ⦃W : C⦄ (g : W ⟶ T) (hg : relSieve F j x y g),
      fam g hg ≫ j.target = F.map (g ≫ x) := fun _ _ hg ↦ hg.choose_spec.1
  have hfam₂ : ∀ ⦃W : C⦄ (g : W ⟶ T) (hg : relSieve F j x y g),
      fam g hg ≫ j.source = F.map (g ≫ y) := fun _ _ hg ↦ hg.choose_spec.2
  have hcompat : fam.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro W V g k hg
    refine PreRelation.ext_of_target_of_source j ?_ ?_ <;>
      simp [hfam₁, hfam₂]
  obtain ⟨r, hr, -⟩ := hR.isSheafFor _ h fam hcompat
  have hext : ∀ (a : T ⟶ X) (p : R ⟶ F.obj X),
      (∀ ⦃W : C⦄ (g : W ⟶ T) (hg : relSieve F j x y g), fam g hg ≫ p = F.map (g ≫ a)) →
        r ≫ p = F.map a := fun a p hfa ↦
    ((hX.isSheafFor _ h).isSeparatedFor).ext fun {W} g hg ↦ by
      rw [points_map_op, points_map_op, ← F.map_comp, ← hfa g hg, ← hr g hg, points_map_op,
        Category.assoc]
  exact ⟨r, hext x _ hfam₁, hext y _ hfam₂⟩

/-- Let `j : R ⟶ X ⨯ X` be an equivalence relation, and let the functors of points of `R` and `X`
be sheaves. Two points of `X` have the same image in the quotient sheaf if and only if they are
related ([Stacks, Tag 0265]). -/
theorem quotientChart_app_eq_iff_rel (J : GrothendieckTopology C)
    [HasSheafify J (Type u)] [J.WEqualsLocallyBijective (Type u)]
    (F : C ⥤ Over S) (X : C) {R : Over S} (j : PreRelation R (F.obj X)) [Mono j]
    (hj : IsPreEquivalenceRelation j)
    (hR : Presheaf.IsSheaf J (points F R))
    (hX : Presheaf.IsSheaf J (points F (F.obj X)))
    {T : C} (x y : T ⟶ X) :
    (quotientChart J F X j).app (op T) x = (quotientChart J F X j).app (op T) y ↔
      j.Rel (F.map x) (F.map y) :=
  ⟨fun h ↦ rel_of_relSieve_mem J F j hR hX
      (relSieve_mem_of_quotientChart_app_eq J F X j hj h),
    quotientChart_app_eq_of_rel J F X j⟩

/-- Let `j : R ⟶ X ⨯ X` be an equivalence relation between objects of a subcanonical site of
`S`-schemes, with maps `t` and `s` to `X`.  Then `h_R` is the fibre product of the quotient map
`h_X ⟶ X/R` with itself. -/
theorem isPullback_quotientChart (J : GrothendieckTopology C) [J.Subcanonical]
    [HasSheafify J (Type u)] [J.WEqualsLocallyBijective (Type u)] (F : C ⥤ Over S) [F.Full]
    [F.Faithful] {R X : C} (j : PreRelation (F.obj R) (F.obj X)) [Mono j]
    (hj : IsPreEquivalenceRelation j) {t s : R ⟶ X} (ht : F.map t = j.target)
    (hs : F.map s = j.source) :
    IsPullback (yoneda.map t) (yoneda.map s) (quotientChart J F X j) (quotientChart J F X j) := by
  refine .of_forall_yoneda (yonedaEquiv.injective ?_) fun T a b hab ↦ ?_
  · rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
    exact quotientChart_app_eq_of_rel J F X j
      ⟨𝟙 _, (Category.id_comp _).trans ht.symm, (Category.id_comp _).trans hs.symm⟩
  · obtain ⟨a, rfl⟩ := yoneda.map_surjective a
    obtain ⟨b, rfl⟩ := yoneda.map_surjective b
    obtain ⟨r, hr, hr'⟩ := (quotientChart_app_eq_iff_rel J F X j hj (isSheaf_points_obj J F R)
      (isSheaf_points_obj J F X) a b).1 (by
        simpa only [yonedaEquiv_comp, yonedaEquiv_yoneda_map] using congrArg yonedaEquiv hab)
    obtain ⟨r, rfl⟩ := F.map_surjective r
    rw [← ht, ← F.map_comp] at hr
    rw [← hs, ← F.map_comp] at hr'
    refine ⟨yoneda.map r, ⟨?_, ?_⟩, fun m ⟨hm, hm'⟩ ↦ ?_⟩
    · rw [← yoneda.map_comp, F.map_injective hr]
    · rw [← yoneda.map_comp, F.map_injective hr']
    · obtain ⟨m, rfl⟩ := yoneda.map_surjective m
      rw [← yoneda.map_comp] at hm hm'
      refine congrArg yoneda.map (F.map_injective (PreRelation.ext_of_target_of_source j ?_ ?_))
      · rw [← ht, ← F.map_comp, ← F.map_comp, yoneda.map_injective hm, F.map_injective hr]
      · rw [← hs, ← F.map_comp, ← F.map_comp, yoneda.map_injective hm', F.map_injective hr']

end DCAG.Groupoids

namespace AlgebraicGeometry

/-- The quotient sheaf of a pre-relation on `U` over `S` is an algebraic space over `S` if its
diagonal is representable and the quotient map `h_U ⟶ U/R` is surjective and étale ([Stacks, Tag
0265]). -/
theorem isAlgebraicSpace_quotientSheaf_of_chart (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (U : BigFppfOver B S hS)
    {R : Over S}
    (j : DCAG.Groupoids.PreRelation R ((Over.post B.inclusion).obj U))
    (hdiag : yoneda.relativelyRepresentable
      (diag (DCAG.Groupoids.quotientSheaf (BigFppfOver.topology B S hS)
        (Over.post B.inclusion) j).obj))
    (hsurj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)))
      (DCAG.Groupoids.quotientChart (BigFppfOver.topology B S hS)
        (Over.post B.inclusion) U j))
    (hetale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)))
      (DCAG.Groupoids.quotientChart (BigFppfOver.topology B S hS)
        (Over.post B.inclusion) U j)) :
    IsAlgebraicSpace B S hS (DCAG.Groupoids.quotientSheaf
      (BigFppfOver.topology B S hS) (Over.post B.inclusion) j).obj where
  isSheaf := (DCAG.Groupoids.quotientSheaf (BigFppfOver.topology B S hS)
    (Over.post B.inclusion) j).property
  diagonal_representable := hdiag
  exists_atlas := ⟨U, _, hsurj, hetale⟩

end AlgebraicGeometry
