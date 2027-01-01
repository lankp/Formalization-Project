/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Flat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MoreOnMorphisms.Defs
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Descent.EtaleLocal.Fiber
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.CohenMacaulay.Representable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.Pushouts.FormalGlueingCovering

/-!
# Flat morphisms of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.isFlat_iff_forall_isFlatAt`: a morphism is flat exactly when it is flat
  at every point.
* `AlgebraicGeometry.Space.isFlat_tfae`: the equivalent conditions for a morphism to be flat, by
  base changes to schemes and by étale charts ([Stacks, Tag 03MM]).
* `AlgebraicGeometry.Space.universallyOpen_of_isFlat_of_isLocallyOfFinitePresentation`: a flat
  morphism locally of finite presentation is universally open ([Stacks, Tag 042S]).

## References

* [Stacks Project, Tag 03ML](https://stacks.math.columbia.edu/tag/03ML)
* [Stacks Project, Tag 03MM](https://stacks.math.columbia.edu/tag/03MM)
* [Stacks Project, Tag 042S](https://stacks.math.columbia.edu/tag/042S)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)


variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism is flat exactly when it is flat at every point of its source. -/
theorem isFlat_iff_forall_isFlatAt (f : X ⟶ Y) :
    IsFlat B S hS f ↔ ∀ x : points B S hS X, IsFlatAt B S hS f x := by
  constructor
  · intro hf x c
    have : _root_.AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map c.h) :=
      hf c.U c.V c.a c.b c.h c.a_etale c.b_etale c.comm
    exact MorphismOfGerms.isFlat_ofSchemeHom _ _
  · intro hp U V a b h ha hb hab
    refine _root_.AlgebraicGeometry.Flat.of_stalkMap
      ((BigFppfOver.toScheme B S hS).map h) fun z ↦ ?_
    set p := schemePointRepresentative B S hS U z with hpdef
    let c : EtaleChartAtPoint B S hS f
        (pointsMap B S hS (yoneda.obj U) a (p.class B S hS (yoneda.obj U))) :=
      { U := U, V := V, a := a, b := b, h := h, a_etale := ha, b_etale := hb
        comm := hab, representative := p
        point := IsLocalRing.closedPoint p.carrier, maps_to := rfl }
    have hpoint : c.sourcePoint B S hS = z := schemePointRepresentative_point B S hS U z
    have hflatAt := flatAt_of_isFlat_germ
      ((BigFppfOver.toScheme B S hS).map h) _ (hp _ c)
    change _root_.AlgebraicGeometry.IsFlatAt
      ((BigFppfOver.toScheme B S hS).map h).toLRSHom.toShHom z
    simpa only [hpoint] using hflatAt

/-- **Stacks 03MM.** Equivalent conditions on a morphism `f : X ⟶ Y` of algebraic spaces: it is
flat; it is flat at every point; its base change along every morphism from a scheme, or from an
affine scheme, is flat; its base change along some surjective étale chart of `Y` is flat; its
composite with some surjective étale chart of `X` is flat; it is flat on every square of étale
charts, or on one which is surjective onto `X`; it is flat on Zariski coverings of the target and
the source. -/
@[stacks 03MM, stacks 08EW "the equivalence of (1) and (2): flat iff flat at every point of |X|"]
theorem isFlat_tfae (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y) :
    List.TFAE [
      IsFlat B S hS f,
      ∀ x : points B S hS X, IsFlatAt B S hS f x,
      ∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ Y),
        IsFlat B S hS (pullback.fst g f),
      ∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ Y),
        IsAffine ((BigFppfOver.toScheme B S hS).obj Z) → IsFlat B S hS (pullback.fst g f),
      ∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ Y),
        IsSurjective B S hS g ∧ IsEtale B S hS g ∧ IsFlat B S hS (pullback.fst g f),
      ∃ (U : BigFppfOver B S hS) (p : yoneda.obj U ⟶ X),
        IsSurjective B S hS p ∧ IsEtale B S hS p ∧ IsFlat B S hS (p ≫ f),
      ∀ (U V : BigFppfOver B S hS) (p : yoneda.obj U ⟶ X) (q : yoneda.obj V ⟶ Y) (a : U ⟶ V),
        IsEtale B S hS p → IsEtale B S hS q → p ≫ f = yoneda.map a ≫ q →
          IsFlat B S hS (yoneda.map a),
      ∃ (U V : BigFppfOver B S hS) (p : yoneda.obj U ⟶ X) (q : yoneda.obj V ⟶ Y) (a : U ⟶ V),
        IsEtale B S hS p ∧ IsEtale B S hS q ∧ IsSurjective B S hS p ∧
          p ≫ f = yoneda.map a ≫ q ∧ IsFlat B S hS (yoneda.map a),
      ∃ (I : Type u) (Yopen : I → Subfunctor Y) (J : I → Type u)
        (Xopen : ∀ i, J i → Subfunctor (pullback f (Yopen i).ι)),
        IsZariskiCover B S hS I Yopen ∧ (∀ i, IsZariskiCover B S hS (J i) (Xopen i)) ∧
          ∀ i j, IsFlat B S hS ((Xopen i j).ι ≫ pullback.snd f (Yopen i).ι)
    ] := by
  have hgen := holdsOnEveryEtaleChart_tfae B S hS (@_root_.AlgebraicGeometry.Flat.{u})
    _root_.AlgebraicGeometry.Flat.isEtaleLocalOnSourceAndTarget inferInstance inferInstance
    (fun _ hg ↦ have := hg; inferInstance) hX hY f
  tfae_have 1 ↔ 2 := isFlat_iff_forall_isFlatAt B S hS f
  tfae_have 1 ↔ 3 := hgen.out 1 3
  tfae_have 1 ↔ 4 := hgen.out 1 4
  tfae_have 1 ↔ 5 := hgen.out 1 5
  tfae_have 1 ↔ 6 := hgen.out 1 6
  tfae_have 1 ↔ 7 := hgen.out 1 7
  tfae_have 1 ↔ 8 := hgen.out 1 8
  tfae_have 1 ↔ 9 := hgen.out 1 9
  tfae_finish

section UniversallyOpen

attribute [local instance] pointTopology

/-- **Stacks 042S.** A flat morphism locally of finite presentation is universally open. -/
@[stacks 042S, ega "IV 2.4.6" "in particular clause", ega "IV 15.2.1" "flat+lfp ⇒ univ open"]
theorem universallyOpen_of_isFlat_of_isLocallyOfFinitePresentation
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hflat : IsFlat B S hS f) (hfp : IsLocallyOfFinitePresentation B S hS f) :
    UniversallyOpen B S hS f := by
  have hmul := isMultiplicative_presheaf_etale B S hS
  refine ((universallyOpen_tfae B S hS hX hY f).out 2 1).mp fun T g ↦ ?_
  have hQ := isAlgebraicSpace_pullback B S hS g f (isAlgebraicSpace_yoneda B S hS T) hX hY
  obtain ⟨U, a, haSurj, haEtale⟩ := hQ.exists_atlas
  obtain ⟨h, hh⟩ := yoneda.map_surjective (a ≫ pullback.fst g f)
  have hchart {P : MorphismProperty Scheme.{u}}
      (hP : HoldsOnEveryEtaleChart B S hS P (pullback.fst g f)) :
      P ((BigFppfOver.toScheme B S hS).map h) :=
    hP U T a (𝟙 _) h haEtale (hmul.id_mem _) (by rw [Category.comp_id, hh])
  have hflat' := (isFlat_tfae B S hS hX hY f).out 1 3
  have : _root_.AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map h) :=
    hchart (hflat'.1 hflat T g)
  have hfp' := (holdsOnEveryEtaleChart_tfae B S hS _
    _root_.AlgebraicGeometry.LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget
    inferInstance inferInstance (fun _ hg ↦ have := hg; inferInstance) hX hY f).out 1 3
  have : _root_.AlgebraicGeometry.LocallyOfFinitePresentation
      ((BigFppfOver.toScheme B S hS).map h) :=
    hchart (hfp'.1 hfp T g)
  have hopen := (isOpenMap_pointsMap_yoneda_iff B S hS h).mpr
    (Scheme.Hom.isOpenMap ((BigFppfOver.toScheme B S hS).map h))
  rw [hh, pointsMap_comp] at hopen
  exact .of_comp (continuous_pointsMap B S hS a)
    ((presheafSurjective_iff_isSurjective_yoneda B S hS _ hQ U a).mp haSurj) hopen

end UniversallyOpen

end AlgebraicGeometry.Space

end
