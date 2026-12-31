/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartFibrePropertyDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.FiniteFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint

/-!
# Properties of the fibres of a representable morphism to an algebraic space

Let `f : V ⟶ X` be a representable morphism from a scheme and `P` a property of morphisms of schemes
that is local on the target for the fpqc topology. Whether the fibre of `f` over a point with values
in a field has `P` depends only on the point of `X`.

## Main results

* `AlgebraicGeometry.Space.property_representedFibre_iff_of_dominates`: invariance under extension
  of the field.
* `AlgebraicGeometry.Space.property_representedFibre_iff_of_class_eq`: the fibres over two points
  with values in fields that give the same point of `X`.

## References

* [Stacks Project, Tag 02VO](https://stacks.math.columbia.edu/tag/02VO)
* [Stacks Project, Tag 03BU](https://stacks.math.columbia.edu/tag/03BU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A property that respects isomorphisms holds for one projection of a fibre product if and only if
it holds for the corresponding projection of the fibre product with the factors exchanged. -/
private theorem property_pullback_snd_iff_fst
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso] {X Y Z : Scheme.{u}} (f : X ⟶ Z)
    (g : Y ⟶ Z) : P (pullback.snd f g) ↔ P (pullback.fst g f) := by
  rw [← pullbackSymmetry_hom_comp_fst f g]
  exact P.cancel_left_of_respectsIso _ _

/-- A property that respects isomorphisms holds for a projection of a fibre product in the site if
and only if it holds for that of the fibre product of schemes. -/
theorem property_map_pullback_snd_iff_pullback_fst
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {A C T : BigFppfOver B S hS} (a : A ⟶ T) (c : C ⟶ T) :
    P ((BigFppfOver.toScheme B S hS).map (pullback.snd a c)) ↔
      P (pullback.fst ((BigFppfOver.toScheme B S hS).map c)
        ((BigFppfOver.toScheme B S hS).map a)) := by
  let T' := BigFppfOver.toScheme B S hS
  have : PreservesLimitsOfShape WalkingCospan T' := by
    apply comp_preservesLimitsOfShape
  let e := ((IsPullback.of_hasPullback a c).map T').isoIsPullback _ _
    (IsPullback.of_hasPullback (T'.map a) (T'.map c))
  have he : e.hom ≫ pullback.snd (T'.map a) (T'.map c) = T'.map (pullback.snd a c) :=
    IsPullback.isoIsPullback_hom_snd _ _ _ _
  rw [← he, P.cancel_left_of_respectsIso]
  exact property_pullback_snd_iff_fst P _ _

/-- A property that respects isomorphisms holds for the fibre product of `f` with `T ⟶ A ⟶ X` if and
only if it holds for the base change to `T` of the fibre product with `A ⟶ X`. -/
theorem property_representedPullback_assoc
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {V A T : BigFppfOver B S hS}
    (f : yoneda.obj V ⟶ X) (hf : yoneda.relativelyRepresentable f)
    (a : yoneda.obj A ⟶ X) (c : T ⟶ A) :
    P ((BigFppfOver.toScheme B S hS).map (hf.snd (yoneda.map c ≫ a))) ↔
      P ((BigFppfOver.toScheme B S hS).map (pullback.snd (hf.snd a) c)) := by
  let T' := BigFppfOver.toScheme B S hS
  have hcomp := ((IsPullback.of_hasPullback (hf.snd a) c).map yoneda).paste_horiz
    (hf.isPullback a)
  let htarget := hf.isPullback (yoneda.map c ≫ a)
  let e := yoneda.preimageIso (hcomp.isoIsPullback _ _ htarget)
  have he : e.hom ≫ hf.snd (yoneda.map c ≫ a) = pullback.snd (hf.snd a) c := by
    apply yoneda.map_injective
    simp [e]
  have he' : (T'.mapIso e).hom ≫ T'.map (hf.snd (yoneda.map c ≫ a)) =
      T'.map (pullback.snd (hf.snd a) c) := by
    change T'.map e.hom ≫ _ = _
    rw [← Functor.map_comp, he]
  rw [← he']
  exact (MorphismProperty.cancel_left_of_respectsIso P (T'.mapIso e).hom
    (T'.map (hf.snd (yoneda.map c ≫ a)))).symm

/-- A property that is local on the target for the fpqc topology holds for the fibre of `f` over a
point with values in a field if and only if it holds after extension of the field. -/
theorem property_representedFibre_iff_of_dominates
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    (hloc : MorphismProperty.IsLocalAtTarget P Scheme.fpqcPrecoverage)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {V : BigFppfOver B S hS}
    (f : yoneda.obj V ⟶ X) (hf : yoneda.relativelyRepresentable f)
    (p q : FieldValuedPoint B S hS X)
    (hpq : FieldValuedPoint.Dominates B S hS X q p) :
    P ((BigFppfOver.toScheme B S hS).map (hf.snd (yonedaEquiv.symm p.value))) ↔
      P ((BigFppfOver.toScheme B S hS).map (hf.snd (yonedaEquiv.symm q.value))) := by
  have := hloc
  let T' := BigFppfOver.toScheme B S hS
  let αp := yonedaEquiv.symm p.value
  obtain ⟨c, hc⟩ := hpq
  have hα : yoneda.map c ≫ αp = yonedaEquiv.symm q.value := by
    apply yonedaEquiv.injective
    rw [← yonedaEquiv_naturality αp c]
    simpa [αp] using hc
  have hrepr : P (T'.map (hf.snd (yonedaEquiv.symm q.value))) ↔
      P (T'.map (pullback.snd (hf.snd αp) c)) := by
    rw [← hα]
    exact property_representedPullback_assoc B S hS P f hf αp c
  have hext : P (T'.map (hf.snd αp)) ↔ P (pullback.snd (T'.map (hf.snd αp)) (T'.map c)) :=
    property_iff_fpqc_singleton_pullback P _ _ (fpqc_singleton_of_fieldSpecHom (T'.map c))
  exact (hext.trans ((property_pullback_snd_iff_fst P _ _).trans
    (property_map_pullback_snd_iff_pullback_fst B S hS P (hf.snd αp) c).symm)).trans hrepr.symm

/-- A property that is local on the target for the fpqc topology holds for the fibre of `f` over one
of two equivalent points with values in fields if and only if it holds over the other. -/
theorem property_representedFibre_iff_of_class_eq
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    (hloc : MorphismProperty.IsLocalAtTarget P Scheme.fpqcPrecoverage)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {V : BigFppfOver B S hS}
    (f : yoneda.obj V ⟶ X) (hf : yoneda.relativelyRepresentable f)
    (p q : FieldValuedPoint B S hS X)
    (hclass : p.class B S hS X = q.class B S hS X) :
    P ((BigFppfOver.toScheme B S hS).map (hf.snd (yonedaEquiv.symm p.value))) ↔
      P ((BigFppfOver.toScheme B S hS).map (hf.snd (yonedaEquiv.symm q.value))) := by
  obtain ⟨r, hp, hq⟩ := (FieldValuedPoint.class_eq_class_iff B S hS X p q).mp hclass
  exact (property_representedFibre_iff_of_dominates B S hS P hloc f hf p r hp).trans
    (property_representedFibre_iff_of_dominates B S hS P hloc f hf q r hq).symm

end AlgebraicGeometry.Space
