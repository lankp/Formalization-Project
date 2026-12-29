/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartFibrePropertyDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.FiniteFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointTopologyEtaleOpen

/-!
# The fibre locus of a chart descends to the space

Let `X` be an algebraic space over a scheme `S` contained in a big fppf site `B`, let
`f : h_V ⟶ X` be a morphism from a representable presheaf, and let `a : h_A ⟶ X` be a chart.
For a morphism property `P` of schemes, consider the condition "the represented fibre of `f`
over a field-valued point of `X` satisfies `P`". This file proves that the condition depends
only on the *class* of that field-valued point, that is, only on the corresponding point of
`X` in the sense of Tag 03BU, and draws the consequence for the chart: the set of points of
`h_A` at which the fibre satisfies `P` is the preimage along the chart of a set of points of
`X`, and when it is closed and the chart is surjective étale, that set of points of `X` is
closed.

This is the step of the proof of Stacks 07S8 which turns a stratification of the chart into a
stratification of the space: in the source it reads "the formation of these closed subsets
commutes with base change … in other words the closed subsets `Y_r ⊂ U` are `R`-invariant …
this means that `|Y_r|` is the inverse image of a closed subset `Z_r ⊂ |X|`". Nothing here is
a Stacks tag of its own.

## Main definitions

No new definitions are introduced.

## Main results

* `AlgebraicGeometry.Space.property_representedFibre_iff_of_dominates` and
  `AlgebraicGeometry.Space.property_representedFibre_iff_of_class_eq`: the property `P` of the
  represented fibre of `f` over a field-valued point of `X` is unchanged when that point is
  replaced by one it dominates, and therefore depends only on its class. These are the general
  forms, for an arbitrary morphism property local at the target for the fpqc topology, of the
  invariance which the proof of Tag 086T establishes for the degree-at-least condition.

## Implementation notes

The invariance under domination is the argument of the source read for a single property. A
morphism of field spectra is by itself an fpqc covering
(`AlgebraicGeometry.Space.fpqc_singleton_of_fieldSpecHom`), so a property local at the target
for the fpqc topology may be tested after base change along it
(`AlgebraicGeometry.Space.property_iff_fpqc_singleton_pullback`); the two represented fibres
differ by exactly that base change, up to the two reassociations
`AlgebraicGeometry.Space.property_representedPullback_assoc` and
`AlgebraicGeometry.Space.property_map_pullback_snd_iff_pullback_fst`, which only need `P` to
respect isomorphisms.

`AlgebraicGeometry.Space.FibreDegreeGe` and the three private lemmas
`fibreDegreeGe_iff_sourceIso`, `fibreDegreeGe_iff_sitePullback` and
`fibreDegreeGe_iff_representedPullback_assoc` of
`library/AlgebraicSpaceTheory/DecentAlgebraicSpaces/Spaces/FibreDegreeStratification.lean` are the
special case of
the lemmas of this file for the disjunction of two properties; they are private there, so they
cannot be reused, and they are subsumed by the general forms proved here.

The descent of the locus is the quotient-map property of a surjective étale chart on points,
`AlgebraicGeometry.Space.isQuotientMap_pointsMap_of_presheafEtale`, which is clause (3) of
Tag 03BX together with clause (2): a set of points of `X` is closed exactly when its preimage
in the chart is closed, and the preimage of the image of a saturated set is the set itself.

## References

* [Stacks Project, Tag 03BU](https://stacks.math.columbia.edu/tag/03BU)
* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Tag 02VO](https://stacks.math.columbia.edu/tag/02VO)
* [Stacks Project, Tag 07S8](https://stacks.math.columbia.edu/tag/07S8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Reassociating a represented fibre -/

/-- A morphism property respecting isomorphisms holds of one projection of a pullback exactly
when it holds of the other projection of the swapped pullback. -/
private theorem property_pullback_snd_iff_fst
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso] {X Y Z : Scheme.{u}} (f : X ⟶ Z)
    (g : Y ⟶ Z) : P (pullback.snd f g) ↔ P (pullback.fst g f) := by
  rw [← pullbackSymmetry_hom_comp_fst f g]
  exact P.cancel_left_of_respectsIso _ _

/-- A morphism property respecting isomorphisms holds of the underlying morphism of schemes of
a fibre product formed in the site exactly when it holds of the corresponding projection of the
fibre product of the underlying schemes: the forgetful functor to schemes preserves pullbacks,
so the two differ by an isomorphism of the source.

This is the general form of the private lemma `fibreDegreeGe_iff_sitePullback` of
`library/AlgebraicSpaceTheory/DecentAlgebraicSpaces/Spaces/FibreDegreeStratification.lean`. -/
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

/-- Representing the fibre product of `f` with a chart precomposed by a morphism of the site is
the same as restricting the already represented fibre product along that morphism, for any
morphism property respecting isomorphisms.

This is the general form of the private lemma `fibreDegreeGe_iff_representedPullback_assoc` of
`library/AlgebraicSpaceTheory/DecentAlgebraicSpaces/Spaces/FibreDegreeStratification.lean`. -/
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

/-! ### Invariance of the fibre property under the point class -/

/-- **The property `P` of the represented fibre of `f` is unchanged when a field-valued point
of the target is replaced by one it dominates.** The two represented fibres differ by a base
change along a morphism of spectra of fields, which is an fpqc covering, so a property local at
the target for the fpqc topology cannot distinguish them.

This is the general form of the private lemma `fibreDegreeGe_iff_fieldPoint_dominates` of
`library/AlgebraicSpaceTheory/DecentAlgebraicSpaces/Spaces/FibreDegreeStratification.lean`. -/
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

/-- **The property `P` of the represented fibre of `f` over a field-valued point of the target
depends only on the class of that point**, that is, only on the corresponding point of `X` in
the sense of Tag 03BU. Two field-valued points have the same class exactly when they have a
common extension, and the fibre property is invariant under domination.

This is the general form of the private lemma `fibreDegreeGe_iff_fieldPoint_class_eq` of
`library/AlgebraicSpaceTheory/DecentAlgebraicSpaces/Spaces/FibreDegreeStratification.lean`. -/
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

end
