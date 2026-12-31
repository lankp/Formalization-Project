/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SurjectiveOnPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Diagonal
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibre
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback

/-!
# Surjectivity of a morphism of algebraic spaces, tested on points

Let `f : F ⟶ G` be a relatively representable morphism of presheaves on the big fppf site of `S`.
The base changes of `f` along schemes are surjective exactly when $|F| \to |G|$ is surjective.

## Main definitions

* `AlgebraicGeometry.Space.schemePointRepresentative`: the field-valued point given by the residue
  field at a point of the scheme.

## Main results

* `AlgebraicGeometry.Space.isSurjective_of_presheafSurjective`,
  `AlgebraicGeometry.Space.presheafSurjective_of_isSurjective`: the two implications.
* `AlgebraicGeometry.Space.presheafSurjective_iff_isSurjective_yoneda`: the criterion for a morphism
  from a scheme to an algebraic space.
* `AlgebraicGeometry.Space.isSurjective_of_isPullback`: surjectivity on points is stable under base
  change.

## References

* [Stacks Project, Tag 03H5](https://stacks.math.columbia.edu/tag/03H5)
* [Stacks Project, Tag 03MD](https://stacks.math.columbia.edu/tag/03MD)
* [Stacks Project, Tag 03MH](https://stacks.math.columbia.edu/tag/03MH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

attribute [local instance] preservesLimitsOfShape_walkingCospan_toScheme

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Points of a represented presheaf -/

/-- The field-valued point of `yoneda.obj T` given by the residue field at a point `x` of the scheme
`T`. -/
noncomputable def schemePointRepresentative (T : BigFppfOver B S hS)
    (x : (BigFppfOver.toScheme B S hS).obj T) :
    FieldValuedPoint B S hS (yoneda.obj T) := by
  let Z := (BigFppfOver.toScheme B S hS).obj T
  let hK : B.Contains (Spec (Z.residueField x)) :=
    B.residueField_spec_contains T.left.property x
  let kobj : B.Schemes := B.obj hK
  let f : kobj ⟶ T.left :=
    B.inclusion.preimage (X := kobj) (Y := T.left) (Z.fromSpecResidueField x)
  refine ⟨Z.residueField x, hK, B.inclusion.map (f ≫ T.hom), ?_⟩
  change (Over.mk (f ≫ T.hom) : BigFppfOver B S hS) ⟶ T
  exact Over.homMk f

/-- The point underlying the field-valued point given by the residue field at `x` is `x`. -/
theorem schemePointRepresentative_point (T : BigFppfOver B S hS)
    (x : (BigFppfOver.toScheme B S hS).obj T) :
    schemePoint B S hS T (schemePointRepresentative B S hS T x) = x := by
  let Z := (BigFppfOver.toScheme B S hS).obj T
  let kobj : B.Schemes := B.obj (B.residueField_spec_contains T.left.property x)
  change (B.inclusion.map (B.inclusion.preimage (X := kobj) (Y := T.left)
    (Z.fromSpecResidueField x))) _ = x
  rw [B.inclusion.map_preimage]
  exact Scheme.fromSpecResidueField_apply x _

/-- A field-valued point of `yoneda.obj U` represents the same point as the residue field at its
image. -/
theorem schemePointRepresentative_class (U : BigFppfOver B S hS)
    (p : FieldValuedPoint B S hS (yoneda.obj U)) :
    (schemePointRepresentative B S hS U
        ((BigFppfOver.toScheme B S hS).map p.value
          (IsLocalRing.closedPoint p.carrier))).class B S hS (yoneda.obj U) =
      p.class B S hS (yoneda.obj U) :=
  injective_pointsToScheme B S hS U (schemePointRepresentative_point B S hS U _)

/-- A family of morphisms of the site jointly surjective on schemes is jointly surjective on points.
-/
theorem jointlySurjective_yoneda_of_scheme {I : Type v} {T : BigFppfOver B S hS}
    (U : I → BigFppfOver B S hS) (f : ∀ i, U i ⟶ T)
    (h : ∀ x : (BigFppfOver.toScheme B S hS).obj T,
      ∃ i, ∃ y : (BigFppfOver.toScheme B S hS).obj (U i),
        (BigFppfOver.toScheme B S hS).map (f i) y = x) :
    (⋃ i, Set.range (pointsMap B S hS (yoneda.obj (U i)) (yoneda.map (f i)))) = Set.univ := by
  refine Set.eq_univ_of_forall fun p ↦ ?_
  obtain ⟨i, y, hy⟩ := h (pointsToScheme B S hS T p)
  exact Set.mem_iUnion.mpr ⟨i, exists_pointsMap_yonedaMap_eq_of_mem_range B S hS (f i) p ⟨y, hy⟩⟩

/-! ### The two notions of surjectivity -/

/-- A morphism of presheaves on the big fppf site of `S` whose base changes along schemes are
surjective is surjective on points. -/
theorem isSurjective_of_presheafSurjective {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    (hf : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f) :
    IsSurjective B S hS f := by
  intro y
  obtain ⟨q, rfl⟩ := Quot.exists_rep y
  obtain ⟨z, hz⟩ := (surjective_pointsMap_yoneda_iff B S hS
    (hf.rep.snd (yonedaEquiv.symm q.value))).2 (hf.property_snd _).surj
    ((FieldValuedPoint.tautological B S hS q).class B S hS _)
  exact ⟨pointsMap B S hS _ (hf.rep.fst _) z,
    (pointsMap_apply_comm B S hS (hf.rep.w _) z).trans ((congrArg _ hz).trans
      (FieldValuedPoint.pointsMap_class_tautological B S hS q))⟩

/-- A relatively representable morphism of presheaves on the big fppf site of `S` which is
surjective on points has surjective base changes along schemes. -/
theorem presheafSurjective_of_isSurjective {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    (hrep : yoneda.relativelyRepresentable f) (hf : IsSurjective B S hS f) :
    (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f := by
  have : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  exact MorphismProperty.relative_of_snd hrep fun _ g ↦
    ⟨(surjective_pointsMap_yoneda_iff B S hS (hrep.snd g)).1
      (surjective_pointsMap_of_isPullback B S hS (hrep.isPullback g) hf)⟩

/-! ### The criterion for algebraic spaces -/

/-- A relatively representable morphism of algebraic spaces over `S` has surjective base changes
along schemes exactly when it is surjective on points. -/
theorem presheafSurjective_iff_isSurjective {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (_hF : IsAlgebraicSpace B S hS F) (_hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G)
    (hrep : yoneda.relativelyRepresentable f) :
    (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f ↔ IsSurjective B S hS f :=
  ⟨isSurjective_of_presheafSurjective B S hS f,
    presheafSurjective_of_isSurjective B S hS f hrep⟩

/-- A morphism from a scheme over `S` to an algebraic space over `S` has surjective base changes
along schemes exactly when it is surjective on points. -/
@[stacks 03H5]
theorem presheafSurjective_iff_isSurjective_yoneda (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ F) :
    (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f ↔ IsSurjective B S hS f :=
  ⟨isSurjective_of_presheafSurjective B S hS f,
    presheafSurjective_of_isSurjective B S hS f (hF.diagonal_representable.of_diag f)⟩

/-! ### Morphisms of the site, and base change -/

/-- A morphism of the big fppf site of `S` is surjective after Yoneda exactly when it is surjective
on points. -/
theorem surjective_yonedaMap_iff_surjective_pointsMap {U V : BigFppfOver B S hS} (h : U ⟶ V) :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map h) ↔
      Function.Surjective (pointsMap B S hS (yoneda.obj U) (yoneda.map h)) :=
  (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ h).trans
    ((AlgebraicGeometry.surjective_iff _).trans (surjective_pointsMap_yoneda_iff B S hS h).symm)

/-- A morphism of the site whose morphism of schemes is surjective is surjective on points. -/
theorem isSurjective_yoneda_map {U V : BigFppfOver B S hS} (h : U ⟶ V)
    (hh : AlgebraicGeometry.Surjective ((BigFppfOver.toScheme B S hS).map h)) :
    IsSurjective B S hS (yoneda.map h) :=
  (surjective_pointsMap_yoneda_iff B S hS h).2 hh.surj

/-- A base change of a morphism of algebraic spaces surjective on points is surjective on points. -/
@[stacks 03MH]
theorem isSurjective_of_isPullback {W Z X Y : AlgebraicSpaces B S hS}
    {p : W ⟶ Z} {q : W ⟶ X} {g : Z ⟶ Y} {f : X ⟶ Y}
    (sq : IsPullback p q g f) (hg : IsSurjective B S hS g.hom) :
    IsSurjective B S hS q.hom := by
  intro x
  obtain ⟨z, hz⟩ := hg (pointsMap B S hS X.1 f.hom x)
  obtain ⟨w, -, hwq⟩ := exists_point_of_isPullback B S hS sq z x hz
  exact ⟨w, hwq⟩

end AlgebraicGeometry.Space

end
