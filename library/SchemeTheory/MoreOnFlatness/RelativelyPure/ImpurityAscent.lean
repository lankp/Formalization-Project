/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/RelativelyPure/ImpurityAscent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.Divisors.MorphismAssociatedPoints.BaseChange
public import SchemeTheory.MoreOnFlatness.RelativelyPure.BaseChange
public import SchemeTheory.MoreOnFlatness.RelativelyPure.RelativeAssassin

/-!
# Impurities ascend along flat base changes

An impurity of a module over the point `s` gives one of its base change along `g : S' ⟶ S`
over each point `s'` above `s` at which `g` is flat.

## Main definitions

* `AlgebraicGeometry.ImpurityDiagram.baseChange`: the base change of an impurity diagram.
* `AlgebraicGeometry.ImpurityDiagram.restrict`: the restriction of an impurity diagram to a scheme
  over its test scheme.

## Main results

* `AlgebraicGeometry.exists_specializes_pullback_of_isFlatAt`: lifting a specialization to a fibre
  product.
* `AlgebraicGeometry.exists_isImpurity_baseChange`: impurities ascend along flat base changes.
* `AlgebraicGeometry.exists_isImpurity_restrict`: impurities restrict to impurities along flat
  morphisms to the test scheme.

## References

* [Stacks Project, Tag 05J9](https://stacks.math.columbia.edu/tag/05J9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Topology

universe u

namespace AlgebraicGeometry

/-- Let `f : T ⟶ S` and `g : S' ⟶ S` be morphisms, `t' ⤳ t` a specialization in `T` and `s'` a point
of `S'` with the same image as `t` at which `g` is flat.  Then there is a specialization in
`T ×_S S'` over `t' ⤳ t` whose special point lies over `s'`. -/
theorem exists_specializes_pullback_of_isFlatAt {T S S' : Scheme.{u}} (f : T ⟶ S)
    (g : S' ⟶ S) {t' t : T} (s' : S') (ht : t' ⤳ t) (hpoint : f t = g s')
    (hflat : IsFlatAt g.toLRSHom.toShHom s') :
    ∃ z' z : ↑(pullback f g),
      pullback.fst f g z' = t' ∧ pullback.fst f g z = t ∧ pullback.snd f g z = s' ∧ z' ⤳ z := by
  have : Flat (S'.fromSpecStalk s' ≫ g) := by
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk]
    have : Flat (Spec.map (g.stalkMap s')) := Flat.SpecMap_iff.2 hflat
    have := flat_fromSpecStalk S (g s')
    infer_instance
  let c : Spec (S'.presheaf.stalk s') := IsLocalRing.closedPoint (S'.presheaf.stalk s')
  have hc : S'.fromSpecStalk s' c = s' := Scheme.fromSpecStalk_closedPoint
  obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback (f := f)
    (g := S'.fromSpecStalk s' ≫ g) t c (by rw [Scheme.Hom.comp_apply, hc, hpoint])
  obtain ⟨z', hz'z, hz't⟩ :=
    Flat.generalizingMap (pullback.fst f (S'.fromSpecStalk s' ≫ g)) (hz.symm ▸ ht)
  let m : pullback f (S'.fromSpecStalk s' ≫ g) ⟶ pullback f g :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ S'.fromSpecStalk s') (by
      rw [pullback.condition, Category.assoc])
  have hfst (y) : pullback.fst f g (m y) = pullback.fst f (S'.fromSpecStalk s' ≫ g) y := by
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
  refine ⟨m z', m z, (hfst z').trans hz't, (hfst z).trans hz, ?_, hz'z.map m.continuous⟩
  rw [← Scheme.Hom.comp_apply, pullback.lift_snd, Scheme.Hom.comp_apply, hz', hc]

/-- The base change of an impurity diagram along `g : S' ⟶ S`, for a specialization `t₁' ⤳ t₁` in
`T ×_S S'` with `t₁` over the chosen point `s'` of `S'`, and a point `y` over `t₁'`. -/
abbrev ImpurityDiagram.baseChange {P : PrePureSituation.{u}} (D : ImpurityDiagram P)
    {S' : Scheme.{u}} (g : S' ⟶ P.S) (s' : S') {t₁' t₁ : ↑(pullback D.g g)} (h : t₁' ⤳ t₁)
    (ht : pullback.snd D.g g t₁ = s') {y : ↑(pullback D.toT (pullback.fst D.g g))}
    (hy : pullback.snd D.toT (pullback.fst D.g g) y = t₁') :
    ImpurityDiagram (P.baseChange g s') where
  T := pullback D.g g
  g := pullback.snd D.g g
  t' := t₁'
  t := t₁
  specializes := h
  mapsToChosenPoint := ht
  X_T := pullback D.toT (pullback.fst D.g g)
  toX := pullback.lift (pullback.fst _ _ ≫ D.toX) (pullback.snd _ _ ≫ pullback.snd D.g g) (by
    rw [Category.assoc, D.isPullback.w, pullback.condition_assoc, pullback.condition,
      Category.assoc])
  toT := pullback.snd _ _
  isPullback := by
    refine IsPullback.of_right (h₁₂ := pullback.fst P.f g) (v₁₃ := P.f) (h₂₂ := g) ?_
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback P.f g)
    rw [pullback.lift_fst, ← pullback.condition]
    exact (IsPullback.of_hasPullback D.toT (pullback.fst D.g g)).paste_horiz D.isPullback
  xi := y
  xi_liesOver := hy

/-- The restriction of an impurity diagram to a scheme `V` over the test scheme `T`, for a
specialization `v' ⤳ v` in `V` over `t' ⤳ t` and a point `y` of `X_V` over `v'`. -/
abbrev ImpurityDiagram.restrict {P : PrePureSituation.{u}} (D : ImpurityDiagram P)
    {V : Scheme.{u}} (h : V ⟶ D.T) {v' v : V} (hv' : v' ⤳ v) (hv : h v = D.t)
    {y : ↑(pullback D.toT h)} (hy : pullback.snd D.toT h y = v') : ImpurityDiagram P where
  T := V
  g := h ≫ D.g
  t' := v'
  t := v
  specializes := hv'
  mapsToChosenPoint := by rw [Scheme.Hom.comp_apply, hv, D.mapsToChosenPoint]
  X_T := pullback D.toT h
  toX := pullback.fst D.toT h ≫ D.toX
  toT := pullback.snd D.toT h
  isPullback := (IsPullback.of_hasPullback D.toT h).paste_horiz D.isPullback
  xi := y
  xi_liesOver := hy

/-- If `h : V ⟶ T` is flat and `v` a point of `V` over `t`, then an impurity over `T` restricts to
an impurity over `V` at `v`. -/
theorem exists_isImpurity_restrict {P : PrePureSituation.{u}} {D : ImpurityDiagram P}
    (hD : IsImpurity P D) {V : Scheme.{u}} (h : V ⟶ D.T) [Flat h] {v : V} (hv : h v = D.t) :
    ∃ (v' : V) (hv' : v' ⤳ v) (y : ↑(pullback D.toT h)) (hy : pullback.snd D.toT h y = v'),
      IsImpurity P (D.restrict h hv' hv hy) := by
  obtain ⟨v', hv', ht'⟩ := Flat.generalizingMap h (hv.symm ▸ D.specializes)
  have : LocallyOfFiniteType D.toT := MorphismProperty.of_isPullback D.isPullback inferInstance
  obtain ⟨y, hy, hyv, hyF⟩ := exists_mem_relativeAssassin_pullback D.toT h (D.pulledBack P) hD.1
    (D.xi_liesOver.trans ht'.symm)
  exact ⟨v', hv', y, hyv,
    relativeAssassin_eq_of_moduleIso _ ((Scheme.Modules.pullbackComp _ D.toX).app P.F) ▸ hyF,
    closure_inter_range_fiberι_eq_empty pullback.condition (by rw [hy, hv]; exact hD.2)⟩

/-- If `D` is an impurity over the chosen point `s` of `S` and `g : S' ⟶ S` is flat at a point `s'`
over `s`, then some base change of `D` along `g` is an impurity over `s'`. -/
theorem exists_isImpurity_baseChange {P : PrePureSituation.{u}} {D : ImpurityDiagram P}
    (hD : IsImpurity P D) {S' : Scheme.{u}} (g : S' ⟶ P.S) {s' : S'} (hs : g s' = P.s)
    (hflat : IsFlatAt g.toLRSHom.toShHom s') :
    ∃ (t₁' t₁ : ↑(pullback D.g g)) (h : t₁' ⤳ t₁) (ht : pullback.snd D.g g t₁ = s')
      (y : ↑(pullback D.toT (pullback.fst D.g g)))
      (hy : pullback.snd D.toT (pullback.fst D.g g) y = t₁'),
      pullback.fst D.g g t₁ = D.t ∧ IsImpurity (P.baseChange g s') (D.baseChange g s' h ht hy) := by
  obtain ⟨t₁', t₁, ht', ht, hts, h⟩ := exists_specializes_pullback_of_isFlatAt D.g g s'
    D.specializes (D.mapsToChosenPoint.trans hs.symm) hflat
  have : LocallyOfFiniteType D.toT := MorphismProperty.of_isPullback D.isPullback inferInstance
  obtain ⟨y, hy, hyt, hyF⟩ := exists_mem_relativeAssassin_pullback D.toT (pullback.fst D.g g)
    (D.pulledBack P) hD.1 (D.xi_liesOver.trans ht'.symm)
  refine ⟨t₁', t₁, h, hts, y, hyt, ht, ?_, ?_⟩
  · let E := D.baseChange g s' h hts hyt
    have hE : E.toX ≫ pullback.fst P.f g = pullback.fst _ _ ≫ D.toX := pullback.lift_fst _ _ _
    let e : E.pulledBack (P.baseChange g s') ≅ (Scheme.Modules.pullback
        (pullback.fst D.toT (pullback.fst D.g g))).obj (D.pulledBack P) :=
      (Scheme.Modules.pullbackComp E.toX (pullback.fst P.f g)).app P.F ≪≫
        (Scheme.Modules.pullbackCongr hE).app P.F ≪≫
          (Scheme.Modules.pullbackComp _ D.toX).symm.app P.F
    exact relativeAssassin_eq_of_moduleIso _ e ▸ hyF
  · exact closure_inter_range_fiberι_eq_empty pullback.condition (by rw [hy, ht]; exact hD.2)

end AlgebraicGeometry
