/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/ValuativeCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImageValuativePoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactAffineMorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentablePresheafFieldPoints
public import Preliminaries.MoreOnAlgebra.Valuation.Extension.Defs
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnMorphisms.Henselization

/-!
# Valuative criteria

The existence part of the valuative criterion is stable under base change. A separated morphism of
algebraic spaces satisfies the uniqueness part. A quasi-compact morphism with the existence part is
universally closed, and a quasi-separated universally closed morphism satisfies the existence part.
Let `X ⟶ Y` be flat and let `Spec A ⟶ Y` be a morphism from the spectrum of a valuation ring whose
closed point maps into the image of `X`. After an extension of valuation rings it lifts to `X`.

## References

* [Stacks Project, Tag 03IY](https://stacks.math.columbia.edu/tag/03IY)
* [Stacks Project, Tag 03KA](https://stacks.math.columbia.edu/tag/03KA)
* [Stacks Project, Tag 03KU](https://stacks.math.columbia.edu/tag/03KU)
* [Stacks Project, Tag 03KV](https://stacks.math.columbia.edu/tag/03KV)
* [Stacks Project, Tag 089F](https://stacks.math.columbia.edu/tag/089F)
* [Stacks Project, Tag 0A3X](https://stacks.math.columbia.edu/tag/0A3X)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Valuative squares -/

/-- The morphism `Spec K ⟶ Spec R` of a valuative square. -/
noncomputable abbrev ValuativeSquare.fracHom {f : X ⟶ Y} (q : ValuativeSquare f) :
    siteObject B S hS q.field_mem
        (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base) ⟶
      siteObject B S hS q.ring_mem q.base :=
  Over.homMk (ObjectProperty.homMk (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K))) :
    B.obj q.field_mem ⟶ B.obj q.ring_mem)

/-- A valuative square commutes. -/
theorem ValuativeSquare.comm' {f : X ⟶ Y} (q : ValuativeSquare f) :
    q.generic ≫ f = yoneda.map q.fracHom ≫ q.special := q.comm

/-- A lift `Spec R ⟶ X` of a valuative square extends the given morphism `Spec K ⟶ X`. -/
theorem ValuativeSquare.Lift.generic_comm' {f : X ⟶ Y} {q : ValuativeSquare f}
    (l : q.Lift) : yoneda.map q.fracHom ≫ l.map = q.generic := l.generic_comm

/-- Let `R'` be a dominating extension of `R` with fraction field `K'`. The morphisms from `Spec K'`
to `Spec R` through `Spec K` and through `Spec R'` agree. -/
theorem ValuativeSquare.DominatingExtension.genericOver_comp_fracHom
    {f : X ⟶ Y} {q : ValuativeSquare f} (e : q.DominatingExtension) :
    e.genericOver ≫ q.fracHom = e.square.fracHom ≫ e.specialOver := by
  apply Over.OverMorphism.ext
  apply B.inclusion.map_injective
  change B.inclusion.map e.genericOver.left ≫ B.inclusion.map q.fracHom.left =
    B.inclusion.map e.square.fracHom.left ≫ B.inclusion.map e.specialOver.left
  rw [e.genericOver_left, e.specialOver_left]
  simp only [ValuativeSquare.fracHom, Over.homMk_left, ObjectProperty.ι_map,
    ObjectProperty.homMk_hom]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext e.fraction_comm.symm

/-- The morphisms of algebraic spaces from `Spec K'` to `Spec R` through `Spec K` and through `Spec
R'` agree. -/
theorem ValuativeSquare.DominatingExtension.yonedaMap_genericOver_comp_fracHom
    {f : X ⟶ Y} {q : ValuativeSquare f} (e : q.DominatingExtension) :
    yoneda.map e.genericOver ≫ yoneda.map q.fracHom =
      yoneda.map e.square.fracHom ≫ yoneda.map e.specialOver := by
  rw [← yoneda.map_comp, ← yoneda.map_comp, e.genericOver_comp_fracHom]

/-- The morphisms from `Spec K'` through `Spec R'` and through `Spec K` agree after composition with
a morphism from `Spec R`. -/
theorem ValuativeSquare.DominatingExtension.generic_comp
    {f : X ⟶ Y} {q : ValuativeSquare f} (e : q.DominatingExtension)
    {W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (t : yoneda.obj (siteObject B S hS q.ring_mem q.base) ⟶ W) :
    yoneda.map e.square.fracHom ≫ yoneda.map e.specialOver ≫ t =
      yoneda.map e.genericOver ≫ yoneda.map q.fracHom ≫ t := by
  rw [← Category.assoc, ← Category.assoc, e.yonedaMap_genericOver_comp_fracHom]

/-- The valuative square for `p` obtained from one for `b` by composition with a commutative square.
-/
private noncomputable abbrev ValuativeSquare.pushforward
    {F G F' G' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {a : F ⟶ F'} {b : F ⟶ G} {p : F' ⟶ G'}
    {q : G ⟶ G'} (w : a ≫ p = b ≫ q) (v : ValuativeSquare b) : ValuativeSquare p :=
  { R := v.R, K := v.K, ring_mem := v.ring_mem, field_mem := v.field_mem, base := v.base
    generic := v.generic ≫ a, special := v.special ≫ q
    comm := by rw [Category.assoc, w, ← Category.assoc, v.comm', Category.assoc] }

/-- A dominating extension of the valuative square for `p` obtained from one for `b` comes from a
dominating extension of the latter. -/
private noncomputable def ValuativeSquare.DominatingExtension.ofPushforward
    {F G F' G' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {a : F ⟶ F'} {b : F ⟶ G} {p : F' ⟶ G'}
    {q : G ⟶ G'} {w : a ≫ p = b ≫ q} {v : ValuativeSquare b}
    (e : (v.pushforward w).DominatingExtension) : v.DominatingExtension where
  square :=
    { R := e.square.R, K := e.square.K
      ring_mem := e.square.ring_mem, field_mem := e.square.field_mem, base := e.square.base
      generic := yoneda.map e.genericOver ≫ v.generic
      special := yoneda.map e.specialOver ≫ v.special
      comm := by
        rw [Category.assoc, v.comm']
        exact (e.generic_comp v.special).symm }
  ringMap := e.ringMap
  fieldMap := e.fieldMap
  isLocalHom := e.isLocalHom
  fraction_comm := e.fraction_comm
  base_comm := e.base_comm
  genericOver := e.genericOver
  genericOver_left := e.genericOver_left
  specialOver := e.specialOver
  specialOver_left := e.specialOver_left
  generic_comm := rfl
  special_comm := rfl

/-! ### Base change -/

/-- A base change of a morphism that satisfies the existence part of the valuative criterion
satisfies it. -/
@[stacks 03IY "existence part"]
theorem valuativeCriterion_existence_of_isPullback
    {F G F' G' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {a : F ⟶ F'} {b : F ⟶ G} {p : F' ⟶ G'} {q : G ⟶ G'} (sq : IsPullback a b p q)
    (hp : ValuativeCriterion.Existence p) : ValuativeCriterion.Existence b := by
  intro v
  obtain ⟨e, ⟨l⟩⟩ := hp (v.pushforward sq.w)
  have hl : l.map ≫ p = (yoneda.map e.specialOver ≫ v.special) ≫ q := by
    rw [l.special_comm, e.special_comm, Category.assoc]
  refine ⟨.ofPushforward e, ⟨{
    map := sq.lift l.map (yoneda.map e.specialOver ≫ v.special) hl
    generic_comm := sq.hom_ext ?_ ?_
    special_comm := sq.lift_snd _ _ _ }⟩⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sq.lift_fst _ _ hl)).trans
      (l.generic_comm'.trans e.generic_comm))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sq.lift_snd _ _ hl)).trans
      ((e.generic_comp v.special).trans ((congrArg (_ ≫ ·) v.comm'.symm).trans
        (Category.assoc _ _ _).symm)))

/-! ### Separated morphisms satisfy the uniqueness part -/

/-- Let `R ⟶ K` be injective. A closed subscheme of `Spec R` through which `Spec K ⟶ Spec R` factors
is `Spec R`. -/
private theorem isIso_of_isClosedImmersion_of_comp_eq {R K : Type u} [CommRing R] [CommRing K]
    [Algebra R K] [FaithfulSMul R K] {Z : Scheme.{u}} (s : Z ⟶ Spec (.of R))
    [_root_.AlgebraicGeometry.IsClosedImmersion s] (k : Spec (.of K) ⟶ Z)
    (h : k ≫ s = Spec.map (CommRingCat.ofHom (algebraMap R K))) : IsIso s := by
  refine IsClosedImmersion.isIso_of_injective_of_isAffine ?_
  have hinj : Function.Injective (k ≫ s).appTop := by
    have : (RingHom.toMorphismProperty fun φ ↦ Function.Injective φ).RespectsIso :=
      RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.injective_respectsIso
    rw [h]
    exact (MorphismProperty.arrow_mk_iso_iff
      (RingHom.toMorphismProperty fun φ ↦ Function.Injective φ)
      (arrowIsoΓSpecOfIsAffine (CommRingCat.ofHom (algebraMap R K)))).1
        (FaithfulSMul.algebraMap_injective R K)
  rw [Scheme.Hom.comp_appTop] at hinj
  exact Function.Injective.of_comp (f := k.appTop) hinj

/-- A separated morphism of algebraic spaces satisfies the uniqueness part of the valuative
criterion. See also [EGA, II 7.3.2]. -/
@[stacks 03KU]
theorem valuativeCriterion_uniqueness_of_isSeparated (f : X ⟶ Y)
    (hf : IsSeparated B S hS f) : ValuativeCriterion.Uniqueness f := by
  intro v
  refine ⟨fun x₁ x₂ ↦ ?_⟩
  have hxy : x₁.map ≫ f = x₂.map ≫ f := x₁.special_comm.trans x₂.special_comm.symm
  let w := pullback.lift x₁.map x₂.map hxy
  have hw₁ : w ≫ pullback.fst f f = x₁.map := pullback.lift_fst _ _ _
  have hw₂ : w ≫ pullback.snd f f = x₂.map := pullback.lift_snd _ _ _
  have hgen : v.generic ≫ pullback.diagonal f = yoneda.map v.fracHom ≫ w := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc, hw₁]
      exact x₁.generic_comm'.symm
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, Category.assoc, hw₂]
      exact x₂.generic_comm'.symm
  have sq := hf.rep.isPullback w
  have _ : _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (hf.rep.snd w)) := hf.property_snd w
  obtain ⟨k, hk⟩ := yoneda.map_surjective (sq.lift v.generic (yoneda.map v.fracHom) hgen)
  have hks : k ≫ hf.rep.snd w = v.fracHom := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, hk, sq.lift_snd]
  have _ : IsIso ((BigFppfOver.toScheme B S hS).map (hf.rep.snd w)) :=
    isIso_of_isClosedImmersion_of_comp_eq (R := v.R) (K := v.K) _
      ((BigFppfOver.toScheme B S hS).map k)
      (((BigFppfOver.toScheme B S hS).map_comp _ _).symm.trans (congrArg _ hks))
  have _ : IsIso (hf.rep.snd w) := isIso_of_reflects_iso _ (BigFppfOver.toScheme B S hS)
  have hmap : w ≫ pullback.fst f f = w ≫ pullback.snd f f := by
    rw [← cancel_epi (yoneda.map (hf.rep.snd w)), ← Category.assoc, ← Category.assoc, ← sq.w,
      Category.assoc, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd]
  rw [hw₁, hw₂] at hmap
  cases x₁; cases x₂; cases hmap; rfl

/-! ### Universal closedness from the existence part -/

/-- Let `f : F ⟶ U` be a morphism to a scheme that satisfies the existence part of the valuative
criterion, let `p` be a point of `F` and `q` a specialization of `f p`. There is a valuative square
for `f` with generic point `p` whose closed point maps to `q`, and it has a lift after a dominating
extension. -/
private theorem exists_valuativeSquare_of_specializes {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (U : BigFppfOver B S hS) (f : F ⟶ yoneda.obj U)
    (p : FieldValuedPoint B S hS F) (q : FieldValuedPoint B S hS (yoneda.obj U))
    (hsp : schemePoint B S hS U (FieldValuedPoint.map B S hS F f p) ⤳
      schemePoint B S hS U q)
    (hval : ValuativeCriterion.Existence f) :
    ∃ (v : ValuativeSquare f) (e : v.DominatingExtension), Nonempty e.square.Lift ∧
      ∃ k : siteObject B S hS v.field_mem
          (Spec.map (CommRingCat.ofHom (algebraMap v.R v.K)) ≫ v.base) ⟶
            p.siteObject B S hS F,
        v.generic = yoneda.map k ≫ yonedaEquiv.symm p.value ∧
        schemePoint B S hS U (FieldValuedPoint.map B S hS
            (yoneda.obj (siteObject B S hS v.ring_mem v.base)) v.special
            (schemePointRepresentative B S hS (siteObject B S hS v.ring_mem v.base)
              (IsLocalRing.closedPoint v.R))) = schemePoint B S hS U q := by
  let u : p.siteObject B S hS F ⟶ U := (FieldValuedPoint.map B S hS F f p).value
  obtain ⟨A, m, hm, hy, -⟩ := exists_valuationSubring_map_closedPoint_eq
    ((BigFppfOver.toScheme B S hS).map u) (schemePoint B S hS U q) hsp
  have hA : B.Contains (Spec (.of A)) := Scheme.size_Spec_lt_of_subring B.aleph0_lt_cutoff
    B.cutoff_isStrongPrelimit A.toSubring p.contained
  let s : siteObject B S hS hA (m ≫ B.inclusion.map U.hom) ⟶ U :=
    Over.homMk (ObjectProperty.homMk m : B.obj hA ⟶ U.left) rfl
  let i : siteObject B S hS p.contained (Spec.map (CommRingCat.ofHom
      (algebraMap A p.carrier)) ≫ m ≫ B.inclusion.map U.hom) ⟶ p.siteObject B S hS F :=
    Over.homMk (𝟙 (B.obj p.contained)) (ObjectProperty.hom_ext _ (by
      change p.toBase = _
      rw [← Category.assoc, hm]
      exact (congrArg B.inclusion.map (Over.w u)).symm))
  have hu : yonedaEquiv.symm p.value ≫ f = yoneda.map u :=
    (yonedaEquiv_symm_naturality_right (p.siteObject B S hS F) f p.value).trans
      (yonedaEquiv.symm_apply_eq.2 (yonedaEquiv_yoneda_map u).symm)
  let v : ValuativeSquare f :=
    { R := A, K := p.carrier, ring_mem := hA, field_mem := p.contained
      base := m ≫ B.inclusion.map U.hom
      generic := yoneda.map i ≫ yonedaEquiv.symm p.value
      special := yoneda.map s
      comm := by
        rw [Category.assoc, hu, ← yoneda.map_comp, ← yoneda.map_comp]
        refine congrArg yoneda.map (Over.OverMorphism.ext (ObjectProperty.hom_ext _ ?_))
        exact (Category.id_comp _).trans hm.symm }
  obtain ⟨e, hlift⟩ := hval v
  refine ⟨v, e, hlift, i, rfl, ?_⟩
  rw [schemePoint_map_yoneda]
  exact (congrArg m (schemePointRepresentative_point B S hS _ _)).trans hy

section PointTopology

attribute [local instance] pointTopology

/-- A specialization of points of a scheme is a specialization of points of the algebraic space it
represents. -/
theorem specializes_class_of_schemePoint_specializes (U : BigFppfOver B S hS)
    (p q : FieldValuedPoint B S hS (yoneda.obj U))
    (h : schemePoint B S hS U p ⤳ schemePoint B S hS U q) :
    p.class B S hS (yoneda.obj U) ⤳ q.class B S hS (yoneda.obj U) := by
  refine (schemePointsHomeomorph B S hS U).isInducing.specializes_iff.mp ?_
  rw [schemePointsHomeomorph_apply, schemePointsHomeomorph_apply,
    pointsToScheme_class, pointsToScheme_class]
  exact h

/-- Every point of the spectrum of a local ring specializes to its closed point. -/
private theorem specializes_class_closedPoint {R : Type u} [CommRing R] [IsLocalRing R]
    (hR : B.Contains (Spec (.of R))) (b : Spec (.of R) ⟶ S)
    (z : points B S hS (yoneda.obj (siteObject B S hS hR b))) :
    z ⤳ (schemePointRepresentative B S hS (siteObject B S hS hR b)
      (IsLocalRing.closedPoint R)).class B S hS _ := by
  obtain ⟨z, rfl⟩ := Quot.exists_rep z
  refine specializes_class_of_schemePoint_specializes _ z _ ?_
  exact (IsLocalRing.specializes_closedPoint (R := R) _).trans (specializes_of_eq
    (schemePointRepresentative_point B S hS (siteObject B S hS hR b)
      (IsLocalRing.closedPoint R)).symm)

/-- In a dominating extension the closed point maps to the closed point. -/
private theorem ValuativeSquare.DominatingExtension.pointsMap_specialOver {f : X ⟶ Y}
    {q : ValuativeSquare f} (e : q.DominatingExtension) :
    pointsMap B S hS _ (yoneda.map e.specialOver)
        ((schemePointRepresentative B S hS (siteObject B S hS e.square.ring_mem e.square.base)
          (IsLocalRing.closedPoint e.square.R)).class B S hS _) =
      (schemePointRepresentative B S hS (siteObject B S hS q.ring_mem q.base)
        (IsLocalRing.closedPoint q.R)).class B S hS _ := by
  rw [pointsMap_class]
  refine class_eq_class_of_schemePoint_eq _ _ _ ?_
  rw [schemePoint_map_yoneda]
  refine (congrArg _ (schemePointRepresentative_point B S hS _ _)).trans
    (Eq.trans ?_ (schemePointRepresentative_point B S hS _ _).symm)
  have _ : IsLocalHom e.ringMap := e.isLocalHom
  change B.inclusion.map e.specialOver.left (IsLocalRing.closedPoint e.square.R) = _
  rw [e.specialOver_left]
  exact IsLocalRing.comap_closedPoint e.ringMap

/-- Let a valuative square for `f : F ⟶ G` with generic point `p` have a lift after a dominating
extension. There is a specialization of `p` in `F` whose image in `G` is the image of the closed
point of the valuation ring. -/
theorem exists_specializes_pointsMap_eq_of_lift {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : F ⟶ G} (v : ValuativeSquare f) (e : v.DominatingExtension) (l : e.square.Lift)
    (p : FieldValuedPoint B S hS F)
    (k : siteObject B S hS v.field_mem
        (Spec.map (CommRingCat.ofHom (algebraMap v.R v.K)) ≫ v.base) ⟶
          p.siteObject B S hS F)
    (hgeneric : v.generic = yoneda.map k ≫ yonedaEquiv.symm p.value) :
    ∃ r : points B S hS F, p.class B S hS F ⤳ r ∧
      pointsMap B S hS F f r = (FieldValuedPoint.map B S hS
        (yoneda.obj (siteObject B S hS v.ring_mem v.base)) v.special
        (schemePointRepresentative B S hS (siteObject B S hS v.ring_mem v.base)
          (IsLocalRing.closedPoint v.R))).class B S hS G := by
  let c := (schemePointRepresentative B S hS (siteObject B S hS e.square.ring_mem e.square.base)
    (IsLocalRing.closedPoint e.square.R)).class B S hS _
  let t := (schemePointRepresentative B S hS (siteObject B S hS e.square.field_mem
    (Spec.map (CommRingCat.ofHom (algebraMap e.square.R e.square.K)) ≫ e.square.base))
      (IsLocalRing.closedPoint e.square.K)).class B S hS _
  refine ⟨pointsMap B S hS _ l.map c, ?_, ?_⟩
  · have h := (specializes_class_closedPoint e.square.ring_mem e.square.base
      (pointsMap B S hS _ (yoneda.map e.square.fracHom) t)).map (continuous_pointsMap B S hS l.map)
    rwa [← pointsMap_comp_apply, l.generic_comm', e.generic_comm, hgeneric, pointsMap_comp_apply,
      pointsMap_comp_apply, FieldValuedPoint.pointsMap_eq_class] at h
  · rw [← pointsMap_comp_apply, l.special_comm, e.special_comm, pointsMap_comp_apply,
      e.pointsMap_specialOver, pointsMap_class]

/-- Let `f : F ⟶ U` be a morphism to a scheme that satisfies the existence part of the valuative
criterion. Every specialization of `f p` is the image of a specialization of `p`. -/
private theorem exists_specializes_pointsMap_eq_of_valuativeExistence
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (U : BigFppfOver B S hS) (f : F ⟶ yoneda.obj U)
    (p : FieldValuedPoint B S hS F) (q : FieldValuedPoint B S hS (yoneda.obj U))
    (hsp : schemePoint B S hS U (FieldValuedPoint.map B S hS F f p) ⤳
      schemePoint B S hS U q)
    (hval : ValuativeCriterion.Existence f) :
    ∃ r : points B S hS F, p.class B S hS F ⤳ r ∧
      pointsMap B S hS F f r = q.class B S hS (yoneda.obj U) := by
  obtain ⟨v, e, ⟨l⟩, k, hgeneric, hcenter⟩ :=
    exists_valuativeSquare_of_specializes U f p q hsp hval
  obtain ⟨r, hr, hfr⟩ := exists_specializes_pointsMap_eq_of_lift v e l p k hgeneric
  exact ⟨r, hr, hfr.trans (class_eq_class_of_schemePoint_eq U _ _ hcenter)⟩

/-- Let `X ⟶ Y` be a morphism of affine schemes and `V` a closed subset of `X`. If the image of `V`
is stable under specialization, then it is closed. -/
private theorem isClosed_image_of_stableUnderSpecialization {X Y : Scheme.{u}} [IsAffine X]
    [IsAffine Y] (m : X ⟶ Y) {V : Set X} (hV : IsClosed V)
    (h : StableUnderSpecialization (m '' V)) : IsClosed (m '' V) := by
  let a := X.isoSpec.hom.homeomorph
  let b := Y.isoSpec.hom.homeomorph
  have hab : b '' (m '' V) = PrimeSpectrum.comap m.appTop.hom '' (a '' V) :=
    (Set.image_image b m V).trans ((Set.image_congr fun x _ ↦
      (congrArg (fun t ↦ t x) (Scheme.isoSpec_hom_naturality m)).symm).trans
        (Set.image_image (PrimeSpectrum.comap m.appTop.hom) a V).symm)
  rw [← b.isClosed_image, hab]
  exact PrimeSpectrum.isClosed_image_of_stableUnderSpecialization _ _ (a.isClosedMap V hV)
    (hab ▸ b.isClosedMap.specializingMap.stableUnderSpecialization_image h)

/-- Let `A ⟶ U` be a morphism of affine schemes and `P` a closed set of points of `A`. If the image
of `P` is stable under specialization, then it is closed. -/
private theorem isClosed_image_pointsMap_yoneda_map {A U : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj A)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] (k : A ⟶ U)
    {P : Set (points B S hS (yoneda.obj A))} (hP : IsClosed P)
    (h : StableUnderSpecialization (pointsMap B S hS _ (yoneda.map k) '' P)) :
    IsClosed (pointsMap B S hS _ (yoneda.map k) '' P) := by
  let a := schemePointsHomeomorph B S hS A
  let b := schemePointsHomeomorph B S hS U
  have hab : b '' (pointsMap B S hS _ (yoneda.map k) '' P) =
      (BigFppfOver.toScheme B S hS).map k '' (a '' P) := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ ↦ pointsToScheme_pointsMap_yoneda B S hS k x
  rw [← b.isClosed_image, hab]
  exact isClosed_image_of_stableUnderSpecialization _ (a.isClosedMap P hP)
    (hab ▸ b.isClosedMap.specializingMap.stableUnderSpecialization_image h)

/-- A quasi-compact morphism from an algebraic space to an affine scheme that satisfies the
existence part of the valuative criterion is closed. -/
private theorem isClosedMap_pointsMap_of_isAffine_target
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (U : BigFppfOver B S hS) (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U))
    (f : F ⟶ yoneda.obj U) (hf : IsQuasiCompact B S hS f)
    (hval : ValuativeCriterion.Existence f) :
    IsClosedMap (pointsMap B S hS F f) := by
  classical
  have : CompactSpace ((BigFppfOver.toScheme B S hS).obj U) :=
    Scheme.compactSpace_of_isAffine _
  have hUqc : IsQuasiCompactSpace B S hS (yoneda.obj U) :=
    (isQuasiCompactSpace_iff_compactSpace_points B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)).2 (compactSpace_points_yoneda B S hS U)
  have hFqc : IsQuasiCompactSpace B S hS F :=
    isQuasiCompactSpace_of_iso B S hS (asIso (pullback.snd (𝟙 (yoneda.obj U)) f))
      (hf (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U) hUqc (𝟙 _))
  obtain ⟨A, φ, hAaffine, hφsurj, hφetale⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS F hF).mp hFqc
  have hφsurjPoints : Function.Surjective (pointsMap B S hS (yoneda.obj A) φ) :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS F hF A φ).mp hφsurj
  have hAaff : IsAffine ((BigFppfOver.toScheme B S hS).obj A) := hAaffine
  obtain ⟨k, hk⟩ := yoneda.map_surjective (φ ≫ f)
  intro C hC
  have himage : pointsMap B S hS F f '' C =
      pointsMap B S hS _ (yoneda.map k) '' (pointsMap B S hS (yoneda.obj A) φ ⁻¹' C) := by
    rw [hk, pointsMap_comp, Set.image_comp, Set.image_preimage_eq C hφsurjPoints]
  rw [himage]
  refine isClosed_image_pointsMap_yoneda_map k (hC.preimage (continuous_pointsMap B S hS φ)) ?_
  rw [← himage]
  rintro _ y hxy ⟨w, hw, rfl⟩
  obtain ⟨p, rfl⟩ := Quot.exists_rep w
  obtain ⟨q, rfl⟩ := Quot.exists_rep y
  obtain ⟨r, hr, hrf⟩ := exists_specializes_pointsMap_eq_of_valuativeExistence U f p q
    (hxy.map (schemePointsHomeomorph B S hS U).continuous) hval
  exact ⟨r, hr.mem_closed hC hw, hrf⟩

/-- A quasi-compact morphism of algebraic spaces that satisfies the existence part of the valuative
criterion is universally closed. -/
@[stacks 03KA]
theorem universallyClosed_of_isQuasiCompact_of_valuativeCriterion_existence
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hf : IsQuasiCompact B S hS f) (hval : ValuativeCriterion.Existence f) :
    UniversallyClosed B S hS f :=
  universallyClosed_of_isClosedMorphism_yoneda B S hS f
    (isClosedMorphism_pullback_fst_of_affine B S hS f fun W g hW ↦
      isClosedMap_pointsMap_of_isAffine_target
        (isAlgebraicSpace_pullback B S hS g f (isAlgebraicSpace_yoneda B S hS W) hX hY)
        W hW (pullback.fst g f)
        (isQuasiCompact_of_isPullback B S hS (IsPullback.of_hasPullback g f).flip hf)
        (valuativeCriterion_existence_of_isPullback (IsPullback.of_hasPullback g f).flip hval))

/-! ### The existence part from universal closedness -/

/-- A closed set of points of a scheme that contains a point specializing to every point is the
whole scheme. -/
theorem eq_univ_of_isClosed_of_specializes (U : BigFppfOver B S hS)
    (W : Set (points B S hS (yoneda.obj U))) (hW : IsClosed W)
    (c : points B S hS (yoneda.obj U)) (hc : c ∈ W)
    (hspec : ∀ t : (BigFppfOver.toScheme B S hS).obj U,
      pointsToScheme B S hS U c ⤳ t) :
    W = Set.univ := by
  have key : ∀ t : points B S hS (yoneda.obj U),
      (schemePointsHomeomorph B S hS U).symm (pointsToScheme B S hS U t) = t :=
    fun t ↦ (schemePointsHomeomorph B S hS U).symm_apply_apply t
  refine Set.eq_univ_of_forall fun z ↦ ?_
  have h := (hspec (pointsToScheme B S hS U z)).map
    (schemePointsHomeomorph B S hS U).symm.continuous
  rw [key c, key z] at h
  exact hW.stableUnderSpecialization h hc

/-- Let `Spec K ⟶ X`, `Spec R ⟶ Y` be a valuative square for a quasi-separated morphism `X ⟶ Y`. The
induced section `Spec K ⟶ Spec R ×_Y X` is quasi-compact. -/
private theorem isQuasiCompact_lift_of_isQuasiSeparated {f : X ⟶ Y}
    (hf : IsQuasiSeparated B S hS f) (q : ValuativeSquare f) :
    IsQuasiCompact B S hS (pullback.lift (yoneda.map q.fracHom) q.generic q.comm'.symm) := by
  have hA := isAlgebraicSpace_yoneda B S hS (siteObject B S hS q.ring_mem q.base)
  have hsep : IsQuasiSeparated B S hS (pullback.fst q.special f) :=
    (MorphismProperty.IsStableUnderBaseChange.diagonal
      (P := quasiCompactPresheafProperty B S hS)).of_isPullback
        (IsPullback.of_hasPullback q.special f).flip hf
  refine isQuasiCompact_of_comp_of_isQuasiSeparated B S hS _ (pullback.fst q.special f)
    (isAlgebraicSpace_yoneda B S hS _) hA ?_ hsep
  rw [pullback.lift_fst]
  exact isQuasiCompact_yoneda_map_of_isAffineHom B S hS q.fracHom
    (inferInstanceAs (_root_.AlgebraicGeometry.IsAffineHom
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)))))

/-- Let `p : P ⟶ Spec R` be closed on points and let `g : Spec K ⟶ P` be a morphism over `Spec R`.
The closure of the image of `g` contains a point over the closed point of `Spec R`. -/
private theorem exists_mem_closure_range_pointsMap_eq_closedPoint {f : X ⟶ Y}
    (q : ValuativeSquare f) {P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (p : P ⟶ yoneda.obj (siteObject B S hS q.ring_mem q.base))
    (g : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ P)
    (hgp : g ≫ p = yoneda.map q.fracHom) (hp : IsClosedMap (pointsMap B S hS P p)) :
    ∃ x ∈ closure (Set.range (pointsMap B S hS _ g)), pointsMap B S hS P p x =
      (schemePointRepresentative B S hS (siteObject B S hS q.ring_mem q.base)
        (IsLocalRing.closedPoint q.R)).class B S hS _ := by
  let t := (schemePointRepresentative B S hS (siteObject B S hS q.field_mem
    (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base))
      (IsLocalRing.closedPoint q.K)).class B S hS _
  have ht : pointsToScheme B S hS (siteObject B S hS q.ring_mem q.base)
      (pointsMap B S hS P p (pointsMap B S hS _ g t)) = genericPoint (Spec (.of q.R)) := by
    rw [← pointsMap_comp_apply, hgp, pointsToScheme_pointsMap_yoneda]
    exact (congrArg _ (schemePointRepresentative_point B S hS _ _)).trans
      spec_algebraMap_closedPoint_eq_genericPoint
  have h := eq_univ_of_isClosed_of_specializes _
    (pointsMap B S hS P p '' closure (Set.range (pointsMap B S hS _ g)))
    (hp _ isClosed_closure) (pointsMap B S hS P p (pointsMap B S hS _ g t))
    ⟨pointsMap B S hS _ g t, subset_closure ⟨_, rfl⟩, rfl⟩ fun s ↦ by
      rw [ht]
      exact (genericPoint_spec (Spec (.of q.R))).specializes (Set.mem_univ s)
  exact h.ge (Set.mem_univ _)

/-- Let `Spec K' ⟶ Spec R'` lie over the morphism `Spec K ⟶ Spec R` of a valuative square for `f`,
with the closed point over the closed point. A morphism `Spec R' ⟶ X` that is compatible with the
square is a lift after a dominating extension. -/
private theorem ValuativeSquare.exists_dominatingExtension_lift {f : X ⟶ Y}
    (q : ValuativeSquare f) {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {h : F ⟶ G}
    (q' : ValuativeSquare h)
    (a : siteObject B S hS q'.field_mem
        (Spec.map (CommRingCat.ofHom (algebraMap q'.R q'.K)) ≫ q'.base) ⟶
      siteObject B S hS q.field_mem
        (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base))
    (b : siteObject B S hS q'.ring_mem q'.base ⟶ siteObject B S hS q.ring_mem q.base)
    (hab : a ≫ q.fracHom = q'.fracHom ≫ b)
    (hb : (BigFppfOver.toScheme B S hS).map b (IsLocalRing.closedPoint q'.R) =
      IsLocalRing.closedPoint q.R)
    (l : yoneda.obj (siteObject B S hS q'.ring_mem q'.base) ⟶ X)
    (hl : yoneda.map q'.fracHom ≫ l = yoneda.map a ≫ q.generic)
    (hl' : l ≫ f = yoneda.map b ≫ q.special) :
    ∃ e : q.DominatingExtension, Nonempty e.square.Lift := by
  obtain ⟨φ, hφ⟩ : ∃ φ : q.K →+* q'.K, Spec.map (CommRingCat.ofHom φ) = B.inclusion.map a.left :=
    ⟨(Spec.preimage (B.inclusion.map a.left)).hom, Spec.map_preimage _⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : q.R →+* q'.R, Spec.map (CommRingCat.ofHom ρ) = B.inclusion.map b.left :=
    ⟨(Spec.preimage (B.inclusion.map b.left)).hom, Spec.map_preimage _⟩
  have hρφ : CommRingCat.ofHom ((algebraMap q'.R q'.K).comp ρ) =
      CommRingCat.ofHom (φ.comp (algebraMap q.R q.K)) := by
    apply Spec.map_injective
    rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, hρ, hφ]
    exact (congrArg (fun k ↦ B.inclusion.map (Over.Hom.left k)) hab).symm
  exact ⟨{
    square :=
      { R := q'.R, K := q'.K, ring_mem := q'.ring_mem, field_mem := q'.field_mem
        base := q'.base, generic := yoneda.map a ≫ q.generic
        special := yoneda.map b ≫ q.special
        comm := by rw [← hl, Category.assoc, hl'] }
    ringMap := ρ
    fieldMap := φ
    isLocalHom := (IsLocalRing.isLocalHom_iff_comap_closedPoint ρ).2
      ((congrArg (fun k : Spec (.of q'.R) ⟶ Spec (.of q.R) ↦ k (IsLocalRing.closedPoint q'.R))
        hρ).trans hb)
    fraction_comm := congrArg CommRingCat.Hom.hom hρφ
    base_comm := by
      rw [hρ]
      exact (congrArg B.inclusion.map (Over.w b)).symm
    genericOver := a
    genericOver_left := hφ.symm
    specialOver := b
    specialOver_left := hρ.symm
    generic_comm := rfl
    special_comm := rfl }, ⟨⟨l, hl, hl'⟩⟩⟩

/-- A quasi-separated and universally closed morphism of algebraic spaces satisfies the existence
part of the valuative criterion. -/
@[stacks 0A3X "part (1)"]
theorem valuativeCriterion_existence_of_isQuasiSeparated_of_universallyClosed
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hqs : IsQuasiSeparated B S hS f) (huc : UniversallyClosed B S hS f) :
    ValuativeCriterion.Existence f := by
  intro q
  have hA := isAlgebraicSpace_yoneda B S hS (siteObject B S hS q.ring_mem q.base)
  have hP := isAlgebraicSpace_pullback B S hS q.special f hA hX hY
  let g := pullback.lift (yoneda.map q.fracHom) q.generic q.comm'.symm
  have hg : IsQuasiCompact B S hS g := isQuasiCompact_lift_of_isQuasiSeparated hqs q
  obtain ⟨x, hx, hxc⟩ := exists_mem_closure_range_pointsMap_eq_closedPoint q _ g
    (pullback.lift_fst _ _ _) (huc _ hA q.special)
  rw [← range_pointsMap_ι_schemeTheoreticImage_eq_closure_of_isQuasiCompact B S hS g
    (isAlgebraicSpace_yoneda B S hS _) hP hg] at hx
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨q', w, hw, hwz⟩ := exists_valuativeSquare_toSchemeTheoreticImage B S hS g
    (isAlgebraicSpace_yoneda B S hS _) hP hg z
  let c := q'.special ≫ (schemeTheoreticImageSubfunctor B S hS g).ι
  have hc : yoneda.map q'.fracHom ≫ c = q'.generic ≫ g := by
    rw [← Category.assoc, ← q'.comm', Category.assoc, toSchemeTheoreticImage_ι]
  obtain ⟨a, ha⟩ := yoneda.map_surjective q'.generic
  obtain ⟨b, hb⟩ := yoneda.map_surjective (c ≫ pullback.fst q.special f)
  refine q.exists_dominatingExtension_lift q' a b (yoneda.map_injective ?_) ?_
    (c ≫ pullback.snd q.special f) ?_ ?_
  · rw [yoneda.map_comp, yoneda.map_comp, ha, hb, ← Category.assoc, hc, Category.assoc,
      pullback.lift_fst]
  · have h := pointsToScheme_pointsMap_yoneda B S hS b w
    rw [hb, pointsMap_comp_apply, pointsMap_comp_apply, hwz, hxc, hw] at h
    exact h.symm.trans (schemePointRepresentative_point B S hS _ _)
  · rw [ha, ← Category.assoc, hc, Category.assoc, pullback.lift_snd]
  · rw [hb, Category.assoc c, Category.assoc c, pullback.condition]

end PointTopology

/-! ### Lifting along flat morphisms -/

/-- Let `A` be a valuation ring and `A ⟶ C` a flat local homomorphism to a local ring. There is a
homomorphism from `C` to a valuation ring of the residue field of a prime ideal of `C` whose
composite with `A ⟶ C` is an extension of valuation rings. -/
private theorem exists_valuationSubring_isExtension {A C : Type u} [CommRing A] [IsDomain A]
    [ValuationRing A] [CommRing C] [IsLocalRing C] (α : A →+* C) (hα : α.Flat) [IsLocalHom α] :
    ∃ (P : Ideal C) (_ : P.IsPrime) (W : ValuationSubring (FractionRing (C ⧸ P))) (γ : C →+* W),
      ValuationRing.IsExtension (γ.comp α) := by
  let _ : Algebra A C := α.toAlgebra
  have _ : Module.Flat A C := hα
  have _ : IsLocalHom (algebraMap A C) := ‹IsLocalHom α›
  have hff : RingHom.FaithfullyFlat (algebraMap A C) :=
    RingHom.faithfullyFlat_algebraMap_iff.2 Module.FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨P, hP⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hff).2
    ⟨⊥, Ideal.isPrime_bot⟩
  let ρ : C →+* FractionRing (C ⧸ P.asIdeal) :=
    (algebraMap (C ⧸ P.asIdeal) _).comp (Ideal.Quotient.mk P.asIdeal)
  have hker : RingHom.ker ρ = P.asIdeal := by
    rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot _).1
      (IsFractionRing.injective (C ⧸ P.asIdeal) _), ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hinj : Function.Injective (ρ.comp α) := by
    rw [RingHom.injective_iff_ker_eq_bot, ← RingHom.comap_ker, hker]
    exact congrArg PrimeSpectrum.asIdeal hP
  obtain ⟨W, hW, hloc⟩ := IsLocalRing.exists_factor_valuationRing ρ
  have _ : IsLocalHom (ρ.codRestrict W.toSubring hW) := hloc
  exact ⟨P.asIdeal, P.isPrime, W, ρ.codRestrict W.toSubring hW,
    fun b c h ↦ hinj (congrArg Subtype.val h), RingHom.isLocalHom_comp _ α⟩

/-- The spectrum of a valuation ring of the residue field of a prime ideal of a local ring of `U`
belongs to the site. -/
private theorem contains_Spec_valuationSubring (U : BigFppfOver B S hS)
    (u : (BigFppfOver.toScheme B S hS).obj U)
    (P : Ideal (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) [P.IsPrime]
    (W : ValuationSubring (FractionRing
      (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u ⧸ P))) :
    B.Contains (Spec (.of W)) := by
  have hD : Cardinal.mk (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u ⧸ P) ≤
      ((BigFppfOver.toScheme B S hS).obj U).size :=
    (Cardinal.mk_le_of_surjective Ideal.Quotient.mk_surjective).trans (Scheme.mk_stalk_le_size _ u)
  have hK := (Cardinal.mk_le_of_isLocalization (nonZeroDivisors _) (FractionRing
    (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u ⧸ P))).trans
      (max_le ((BigFppfOver.toScheme B S hS).obj U).aleph0_le_size hD)
  exact Scheme.size_Spec_lt_of_subring B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit W.toSubring
    (Scheme.size_Spec_lt_of_mk_le B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit (CommRingCat.of _)
      U.left.2 (hK.trans (Cardinal.self_le_power _ Cardinal.one_le_aleph0)))

/-- A flat morphism `k : W ⟶ Spec A` that maps `u` to the closed point is given at `u` by a flat
local homomorphism from `A` to the local ring. -/
private theorem exists_flat_isLocalHom_stalk {W : Scheme.{u}} {A : Type u} [CommRing A]
    [IsLocalRing A] (k : W ⟶ Spec (.of A)) [Flat k] (u : W) (h : k u = IsLocalRing.closedPoint A) :
    ∃ α : A →+* W.presheaf.stalk u, α.Flat ∧ IsLocalHom α ∧
      Spec.map (CommRingCat.ofHom α) = W.fromSpecStalk u ≫ k := by
  let e : CommRingCat.of A ≅ (Spec (.of A)).presheaf.stalk (k u) :=
    (AlgebraicGeometry.stalkClosedPointIso (.of A)).symm ≪≫
      (Spec (.of A)).presheaf.stalkCongr (.of_eq h.symm)
  have he : Spec.map e.hom = (Spec (.of A)).fromSpecStalk (k u) := by
    rw [Iso.trans_hom, Iso.symm_hom, Spec.map_comp, AlgebraicGeometry.Spec_stalkClosedPointIso]
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk (Inseparable.of_eq h.symm).ge
  have hbij := ConcreteCategory.bijective_of_isIso e.hom
  have _ : IsLocalHom e.hom.hom := IsLocalHom.of_surjective e.hom.hom hbij.2
  refine ⟨(e.hom ≫ k.stalkMap u).hom,
    RingHom.Flat.comp (RingHom.Flat.of_bijective hbij) (Flat.stalkMap k u),
    RingHom.isLocalHom_comp (k.stalkMap u).hom e.hom.hom, ?_⟩
  rw [CommRingCat.ofHom_hom, Spec.map_comp, he, Scheme.SpecMap_stalkMap_fromSpecStalk]

/-- Let `f : X ⟶ Y` be flat, `V` a scheme and `g : V ⟶ Y` a morphism that maps a point `p` of `V`
into the image of `X`. There are a scheme `U` flat over `V` with a point over `p` and a morphism
`U ⟶ X` over `Y`. -/
private theorem exists_flat_chart_of_isFlat (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsFlat B S hS f) (V : BigFppfOver B S hS)
    (g : yoneda.obj V ⟶ Y) (p : points B S hS (yoneda.obj V))
    (h : ∃ x : points B S hS X, pointsMap B S hS X f x = pointsMap B S hS (yoneda.obj V) g p) :
    ∃ (U : BigFppfOver B S hS) (h : U ⟶ V) (l : yoneda.obj U ⟶ X)
      (u : (BigFppfOver.toScheme B S hS).obj U), l ≫ f = yoneda.map h ≫ g ∧
        Flat ((BigFppfOver.toScheme B S hS).map h) ∧
        (BigFppfOver.toScheme B S hS).map h u = pointsToScheme B S hS V p := by
  obtain ⟨x, hx⟩ := h
  have hV := isAlgebraicSpace_yoneda B S hS V
  have sq := AlgebraicSpaces.isPullback_fiberProduct B S hS
    (ObjectProperty.homMk f : (⟨X, hX⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
    (ObjectProperty.homMk g : (⟨yoneda.obj V, hV⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
  obtain ⟨w, -, hw⟩ := exists_point_of_isPullback B S hS sq x p hx
  have hP := isAlgebraicSpace_pullback B S hS f g hX hV hY
  obtain ⟨U, a, ha, haE⟩ := hP.exists_atlas
  obtain ⟨z, rfl⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS _ hP U a).mp ha w
  obtain ⟨h, hh⟩ := yoneda.map_surjective (a ≫ pullback.snd f g)
  refine ⟨U, h, a ≫ pullback.fst f g, pointsToScheme B S hS U z, ?_, ?_, ?_⟩
  · rw [hh, Category.assoc, Category.assoc, pullback.condition]
  · exact (isFlat_isStableUnderBaseChange B S hS).of_isPullback sq hf U V a
      (𝟙 (yoneda.obj V)) h haE (presheaf_etale_of_iso B S hS (Iso.refl (yoneda.obj V)))
      (by rw [hh, Category.comp_id]; rfl)
  · rw [← pointsToScheme_pointsMap_yoneda, hh, pointsMap_comp_apply]
    exact congrArg _ hw

/-- Let `f : X ⟶ Y` be a flat morphism of algebraic spaces, let `A` be a valuation ring and let
`Spec A ⟶ Y` be a morphism whose closed point maps into the image of `|X|`. There are an extension
of valuation rings `A ⟶ A'` and a morphism `Spec A' ⟶ X` over `Spec A ⟶ Y`. -/
@[stacks 089F]
theorem exists_valuationRing_extension_lift_of_isFlat
    (A : Type u) [CommRing A] [IsDomain A] [ValuationRing A]
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y) (hf : IsFlat B S hS f)
    (V : BigFppfOver B S hS)
    (e : (BigFppfOver.toScheme B S hS).obj V ≅ Spec (.of A))
    (g : yoneda.obj V ⟶ Y)
    (p : FieldValuedPoint B S hS (yoneda.obj V))
    (hp : e.hom ((BigFppfOver.toScheme B S hS).map p.value
      (IsLocalRing.closedPoint p.carrier)) = IsLocalRing.closedPoint A)
    (himage : ∃ x : points B S hS X, pointsMap B S hS X f x =
      pointsMap B S hS (yoneda.obj V) g (p.class B S hS (yoneda.obj V))) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : IsDomain A') (_ : ValuationRing A') (ι : A →+* A'),
      ValuationRing.IsExtension ι ∧
      ∃ (V' : BigFppfOver B S hS)
        (e' : (BigFppfOver.toScheme B S hS).obj V' ≅ Spec (.of A'))
        (j : V' ⟶ V) (lift : yoneda.obj V' ⟶ X),
        (BigFppfOver.toScheme B S hS).map j ≫ e.hom =
          e'.hom ≫ Spec.map (CommRingCat.ofHom ι) ∧
        lift ≫ f = yoneda.map j ≫ g := by
  obtain ⟨U, h, l, u, hl, _, hu⟩ := exists_flat_chart_of_isFlat hX hY f hf V g _ himage
  obtain ⟨α, hα, _, hαk⟩ := exists_flat_isLocalHom_stalk
    ((BigFppfOver.toScheme B S hS).map h ≫ e.hom) u (by
      rw [Scheme.Hom.comp_apply, hu]
      exact hp)
  obtain ⟨P, _, W, γ, hγ⟩ := exists_valuationSubring_isExtension α hα
  let m : Spec (.of W) ⟶ (BigFppfOver.toScheme B S hS).obj U :=
    Spec.map (CommRingCat.ofHom γ) ≫ ((BigFppfOver.toScheme B S hS).obj U).fromSpecStalk u
  have hm : (m ≫ (BigFppfOver.toScheme B S hS).map h) ≫ e.hom =
      Spec.map (CommRingCat.ofHom (γ.comp α)) := by
    rw [Category.assoc, Category.assoc, ← hαk, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hW := contains_Spec_valuationSubring U u P W
  let s : siteObject B S hS hW (m ≫ B.inclusion.map U.hom) ⟶ U :=
    Over.homMk (ObjectProperty.homMk m : B.obj hW ⟶ U.left) rfl
  refine ⟨W, inferInstance, inferInstance, inferInstance, γ.comp α, hγ, _, Iso.refl _, s ≫ h,
    yoneda.map s ≫ l, ?_, ?_⟩
  · rw [Functor.map_comp, Iso.refl_hom, Category.id_comp]
    exact hm
  · rw [yoneda.map_comp, Category.assoc (yoneda.map s), Category.assoc (yoneda.map s), hl]

end AlgebraicGeometry.Space

end
