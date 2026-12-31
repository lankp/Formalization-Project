/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/RelativelyPure/ImpurityDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.MoreOnFlatness.PureModules.Impurities
public import SchemeTheory.MoreOnFlatness.RelativelyPure.RelativeAssassin

/-!
# Impurities descend along base changes

An impurity of a base change of a module over the point `s'` is an impurity of the module
over the image of `s'`.

## Main definitions

* `AlgebraicGeometry.ImpurityDiagram.alongBaseChange`: the composite of the test family of an
  impurity diagram with a base change.

## Main results

* `AlgebraicGeometry.isImpurity_alongBaseChange`: impurities descend along base changes.
* `AlgebraicGeometry.isImpurity_map`: impurities descend along finite morphisms of test schemes.

## References

* [Stacks Project, Tag 05J6](https://stacks.math.columbia.edu/tag/05J6)
* [Stacks Project, Tag 05J7](https://stacks.math.columbia.edu/tag/05J7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The impurity diagram over `S` obtained from one over a base change `S'` by composing its test
family with `S' ⟶ S`. -/
abbrev ImpurityDiagram.alongBaseChange {P Q : PrePureSituation.{u}} (g : Q.S ⟶ P.S)
    (hg : g.base Q.s = P.s) (toX : Q.X ⟶ P.X) (hpb : IsPullback toX Q.f P.f g)
    (E : ImpurityDiagram Q) : ImpurityDiagram P where
  T := E.T
  g := E.g ≫ g
  t' := E.t'
  t := E.t
  specializes := E.specializes
  mapsToChosenPoint := by
    rw [← E.mapsToChosenPoint] at hg
    simpa using hg
  X_T := E.X_T
  toX := E.toX ≫ toX
  toT := E.toT
  isPullback := E.isPullback.paste_horiz hpb
  xi := E.xi
  xi_liesOver := E.xi_liesOver

/-- An impurity of a base change of a module is an impurity of the module. -/
theorem isImpurity_alongBaseChange {P Q : PrePureSituation.{u}} (g : Q.S ⟶ P.S)
    (hg : g.base Q.s = P.s) (toX : Q.X ⟶ P.X) (hpb : IsPullback toX Q.f P.f g)
    (hF : Q.F ≅ (Scheme.Modules.pullback toX).obj P.F)
    (E : ImpurityDiagram Q) (hE : IsImpurity Q E) :
    IsImpurity P (ImpurityDiagram.alongBaseChange g hg toX hpb E) := by
  refine ⟨?_, hE.2⟩
  let e : (Scheme.Modules.pullback (E.toX ≫ toX)).obj P.F ≅ E.pulledBack Q :=
    ((Scheme.Modules.pullbackComp E.toX toX).app P.F).symm ≪≫
      ((Scheme.Modules.pullback E.toX).mapIso hF).symm
  exact relativeAssassin_eq_of_moduleIso E.toT e ▸ hE.1

/-- The image of an impurity diagram under a morphism `p : T ⟶ U` over `S`. -/
abbrev ImpurityDiagram.map {P : PrePureSituation.{u}} (D : ImpurityDiagram P) {U : Scheme.{u}}
    (p : D.T ⟶ U) (j : U ⟶ P.S) (h : p ≫ j = D.g) : ImpurityDiagram P where
  T := U
  g := j
  t' := p D.t'
  t := p D.t
  specializes := D.specializes.map p.continuous
  mapsToChosenPoint := by
    rw [← Scheme.Hom.comp_apply, h]
    exact D.mapsToChosenPoint
  X_T := pullback P.f j
  toX := pullback.fst P.f j
  toT := pullback.snd P.f j
  isPullback := IsPullback.of_hasPullback P.f j
  xi := pullback.lift D.toX (D.toT ≫ p) (by rw [D.isPullback.w, Category.assoc, h]) D.xi
  xi_liesOver := by
    rw [← Scheme.Hom.comp_apply, pullback.lift_snd, Scheme.Hom.comp_apply]
    exact congrArg p D.xi_liesOver

/-- Let `p : T ⟶ U` be a finite morphism over `S` such that `t` is the only point over its image.
Then the image of an impurity over `T` is an impurity over `U`. -/
theorem isImpurity_map {P : PrePureSituation.{u}} {D : ImpurityDiagram P} (hD : IsImpurity P D)
    {U : Scheme.{u}} (p : D.T ⟶ U) [IsFinite p] (j : U ⟶ P.S) (h : p ≫ j = D.g)
    (hp : ∀ y, p y = p D.t → y = D.t) : IsImpurity P (D.map p j h) := by
  let x : D.X_T ⟶ pullback P.f j :=
    pullback.lift D.toX (D.toT ≫ p) (by rw [D.isPullback.w, Category.assoc, h])
  have hfst : x ≫ pullback.fst P.f j = D.toX := pullback.lift_fst _ _ _
  have hsnd : x ≫ pullback.snd P.f j = D.toT ≫ p := pullback.lift_snd _ _ _
  have hx : IsPullback x D.toT (pullback.snd P.f j) p :=
    IsPullback.of_right (by rw [hfst, h]; exact D.isPullback) hsnd
      (IsPullback.of_hasPullback P.f j)
  have : IsFinite x := MorphismProperty.of_isPullback hx.flip inferInstance
  constructor
  · let e : (Scheme.Modules.pullback x).obj
        ((Scheme.Modules.pullback (pullback.fst P.f j)).obj P.F) ≅ D.pulledBack P :=
      (Scheme.Modules.pullbackComp _ _).app P.F ≪≫ (Scheme.Modules.pullbackCongr hfst).app P.F
    exact map_mem_relativeAssassin_of_isPullback hx _
      (relativeAssassin_eq_of_moduleIso D.toT e ▸ hD.1)
  · refine Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hy, hyt⟩ ↦ ?_
    rw [← Set.image_singleton, x.isClosedMap.closure_image_eq_of_continuous x.continuous] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [Scheme.Hom.range_fiberι, Set.mem_preimage, ← Scheme.Hom.comp_apply, hsnd] at hyt
    refine Set.eq_empty_iff_forall_notMem.mp hD.2 z ⟨hz, ?_⟩
    rw [Scheme.Hom.range_fiberι]
    exact hp _ hyt

end AlgebraicGeometry
