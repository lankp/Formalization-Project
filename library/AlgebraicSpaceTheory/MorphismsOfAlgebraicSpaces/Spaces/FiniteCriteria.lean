/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.UniversallyBoundedFibresOpenCover
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFinite

/-!
# Finite morphisms and base changes along affine schemes

Let `P` be a property of morphisms of schemes that is local on the target. A representable morphism
of algebraic spaces has `P` after every base change if it has `P` after every base change along an
affine scheme. In particular a representable morphism is finite if and only if its base changes
along schemes are finite.

## References

* [Stacks Project, Tag 03ZQ](https://stacks.math.columbia.edu/tag/03ZQ)
* [Stacks Project, Tag 03ZP](https://stacks.math.columbia.edu/tag/03ZP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Morphisms locally of finite type -/

/-- Being locally of finite type is local on the target. -/
theorem isZariskiLocalAtTarget_locallyOfFiniteType :
    IsZariskiLocalAtTarget
      (@_root_.AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) :=
  @HasAffineProperty.instIsZariskiLocalAtTarget _ _
    (@HasRingHomProperty.HasAffineProperty _ _
      instHasRingHomPropertyLocallyOfFiniteTypeFiniteType)

/-! ### Base changes along affine schemes -/

section Criterion

variable {B S hS}

/-- Let `P` be local on the target, `f` a representable morphism and `a ⟶ Y` a morphism from a
scheme. If the base change of `f` along every affine open subset of `a` has `P`, then so has the
base change along `a`. -/
theorem property_snd_of_affineOpens
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hrep : yoneda.relativelyRepresentable f) {a : BigFppfOver B S hS}
    (g : yoneda.obj a ⟶ Y)
    (haff : ∀ V : ((BigFppfOver.toScheme B S hS).obj a).affineOpens,
      ∃ (W : BigFppfOver B S hS) (p : W ⟶ openSiteObject B S hS a V.1) (i : yoneda.obj W ⟶ X),
        P ((BigFppfOver.toScheme B S hS).map p) ∧
          IsPullback i (yoneda.map p) f (yoneda.map (openSiteObjectHom B S hS a V.1) ≫ g)) :
    P ((BigFppfOver.toScheme B S hS).map (hrep.snd g)) := by
  have _ := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  refine IsZariskiLocalAtTarget.of_iSup_eq_top
    (fun V : ((BigFppfOver.toScheme B S hS).obj a).affineOpens ↦ V.1)
    (iSup_affineOpens_eq_top _) fun V ↦ ?_
  obtain ⟨W, p, i, hP, hpb⟩ := haff V
  have hsq := hrep.isPullback g
  -- the affine datum over `V` is the base change of the canonical square along `V`
  obtain ⟨m, hm⟩ : ∃ m, yoneda.map m =
      hsq.lift i (yoneda.map p ≫ yoneda.map (openSiteObjectHom B S hS a V.1)) (by simp [hpb.w]) :=
    ⟨_, yoneda.map_preimage _⟩
  have key : IsPullback (yoneda.map m) (yoneda.map p) (yoneda.map (hrep.snd g))
      (yoneda.map (openSiteObjectHom B S hS a V.1)) := by
    rw [hm]
    exact hpb.of_right' hsq
  have hw : m ≫ hrep.snd g = p ≫ openSiteObjectHom B S hS a V.1 :=
    yoneda.map_injective (by simp [hm])
  -- `yoneda` reflects it, `toScheme` preserves it, and `V` is where it lands
  have hsch := (IsPullback.of_map yoneda hw key).map (BigFppfOver.toScheme B S hS)
  rw [map_openSiteObjectHom] at hsch
  have hres := isPullback_morphismRestrict
    ((BigFppfOver.toScheme B S hS).map (hrep.snd g)) V.1
  refine (P.arrow_mk_iso_iff (Arrow.isoMk (hsch.flip.isoIsPullback _ _ hres)
    (Iso.refl _) ?_)).mp hP
  exact (hsch.flip.isoIsPullback_hom_fst _ _ hres).trans (Category.comp_id _).symm

/-- Let `P` be local on the target. A representable morphism has `P` after every base change if it
has `P` after every base change along an affine scheme. -/
theorem presheaf_inverseImage_of_isAffine_test
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hrep : yoneda.relativelyRepresentable f)
    (haff : ∀ (U : BigFppfOver B S hS), IsAffine ((BigFppfOver.toScheme B S hS).obj U) →
      ∀ (ξ : yoneda.obj U ⟶ Y), ∃ (V : BigFppfOver B S hS) (p : V ⟶ U) (i : yoneda.obj V ⟶ X),
        P ((BigFppfOver.toScheme B S hS).map p) ∧ IsPullback i (yoneda.map p) f ξ) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f :=
  MorphismProperty.relative_of_snd hrep fun {a} g ↦
    property_snd_of_affineOpens P hrep g fun V ↦
      haff (openSiteObject B S hS a V.1) V.2 (yoneda.map (openSiteObjectHom B S hS a V.1) ≫ g)

/-- Let `P` be a property of affine morphisms. If a representable morphism has `P` after every base
change, then its base changes along affine schemes are affine schemes. -/
theorem isAffine_test_of_presheaf_inverseImage
    (P : MorphismProperty Scheme.{u})
    (hPaff : ∀ {A C : Scheme.{u}} (q : A ⟶ C), P q → IsAffineHom q)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hf : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f)
    (U : BigFppfOver B S hS) (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U))
    (ξ : yoneda.obj U ⟶ Y) :
    ∃ (V : BigFppfOver B S hS) (p : V ⟶ U) (i : yoneda.obj V ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧
        P ((BigFppfOver.toScheme B S hS).map p) ∧ IsPullback i (yoneda.map p) f ξ := by
  obtain ⟨V, p, i, hpb⟩ := hf.rep ξ
  have hP : P ((BigFppfOver.toScheme B S hS).map p) := hf.property ξ i p hpb
  have _ := hPaff _ hP
  have _ := hU
  exact ⟨V, p, i, isAffine_of_isAffineHom ((BigFppfOver.toScheme B S hS).map p), hP, hpb⟩

end Criterion

/-! ### Finite and integral morphisms of algebraic spaces -/

section Conditions

variable {B S hS} {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)

/-- The base changes of a representable finite morphism along schemes are finite. -/
theorem presheaf_isFinite_of_isFinite
    (hrep : yoneda.relativelyRepresentable f) (h : IsFinite B S hS f) :
    (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsFinite.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f := by
  have _ := isZariskiLocalAtTarget_isIntegralHom.{u}
  have _ := isZariskiLocalAtTarget_locallyOfFiniteType.{u}
  have aux : ∀ (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P],
      (∀ {A C : Scheme.{u}} (q : A ⟶ C), AlgebraicGeometry.IsFinite q → P q) →
        (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f := by
    intro P _ hP
    refine presheaf_inverseImage_of_isAffine_test _ hrep fun U hU ξ ↦ ?_
    obtain ⟨V, p, i, _, hfin, hpb⟩ := h U hU ξ
    exact ⟨V, p, i, hP _ hfin, hpb⟩
  have hint := aux (@_root_.AlgebraicGeometry.IsIntegralHom.{u}) fun _ hfin ↦
    ((_root_.AlgebraicGeometry.IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).1 hfin).1
  have hft := aux (@_root_.AlgebraicGeometry.LocallyOfFiniteType.{u}) fun _ hfin ↦
    ((_root_.AlgebraicGeometry.IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).1 hfin).2
  exact ⟨hrep, fun {_ _} g fst snd hsq ↦
    (_root_.AlgebraicGeometry.IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).2
      ⟨hint.property g fst snd hsq, hft.property g fst snd hsq⟩⟩

end Conditions

end AlgebraicGeometry.Space

end
