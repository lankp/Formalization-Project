/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/ProjectionFormulaOpenImmersionBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import Preliminaries.CohomologyOfSheaves.BaseChange.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaPerfect
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.OpenImmersions
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral

/-!
# The projection formula is local on the base

Let `X' ⟶ X` over an open immersion `g : Y' ⟶ Y` be a cartesian square of schemes, with vertical
arrows `f'` and `f`.  If the projection formula map for `f'` is an isomorphism at the restricted
complexes, then so is the restriction to `Y'` of that for `f`.  This is a step in the proof of
[Stacks, Tag 08EU].

## Main results

*
  `DCAG.Cohomology.DerivedProjectionFormula.isIso_derivedPullback_map_projectionFormulaMap_of_isOpenImmersion`:
  this statement.

## References

* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 0B6B](https://stacks.math.columbia.edu/tag/0B6B)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces DCAG.DerivedTensor.RingedSite

namespace DCAG.Cohomology.DerivedProjectionFormula

/-! ### The compatibility square -/

section Abstract

variable {P P' Q Q' : Type*} [Category P] [Category P'] [Category Q] [Category Q']

/-- In the compatibility of the projection formula map with base change, [Stacks, Tag 0B6B], let
all maps but the image under `Lg` of the projection formula map `p` be isomorphisms.  Then this
image is an isomorphism. -/
theorem isIso_map_of_projectionFormulaBaseChangeSquare
    (Rf : Q ⥤ P) (Rf' : Q' ⥤ P') (Lf : P ⥤ Q) (Lf' : P' ⥤ Q') (Lg : P ⥤ P') (Lg' : Q ⥤ Q')
    (AP : P × P ⥤ P) (AQ : Q × Q ⥤ Q) (AP' : P' × P' ⥤ P') (AQ' : Q' × Q' ⥤ Q')
    (αg : AP ⋙ Lg ⟶ Lg.prod Lg ⋙ AP') (αg' : AQ ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ AQ')
    (E : Q) (K : P)
    (p : AP.obj (Rf.obj E, K) ⟶ Rf.obj (AQ.obj (E, Lf.obj K)))
    (bc : Lg.obj (Rf.obj (AQ.obj (E, Lf.obj K))) ⟶ Rf'.obj (Lg'.obj (AQ.obj (E, Lf.obj K))))
    (bcE : Lg.obj (Rf.obj E) ⟶ Rf'.obj (Lg'.obj E))
    (c : Lg'.obj (Lf.obj K) ⟶ Lf'.obj (Lg.obj K))
    (p' : AP'.obj (Rf'.obj (Lg'.obj E), Lg.obj K) ⟶
      Rf'.obj (AQ'.obj (Lg'.obj E, Lf'.obj (Lg.obj K))))
    (hsq : ProjectionFormulaBaseChangeSquare Rf Rf' Lf Lf' Lg Lg' AP AQ AP' AQ' αg αg' E K
      p bc bcE c p')
    (hαg : IsIso (αg.app (Rf.obj E, K))) (hαg' : IsIso (αg'.app (E, Lf.obj K)))
    (hbcE : IsIso bcE) (hbc : IsIso bc) (hc : IsIso c) (hp' : IsIso p') :
    IsIso (Lg.map p) := by
  have := hαg
  have := hαg'
  have := hbcE
  have := hbc
  have := hc
  have := hp'
  have hbcEprod : IsIso ((bcE ×ₘ 𝟙 (Lg.obj K) :
      ((Lg.obj (Rf.obj E), Lg.obj K) : P' × P') ⟶ (Rf'.obj (Lg'.obj E), Lg.obj K))) :=
    (isIso_prod_iff P' P').2 ⟨hbcE, inferInstance⟩
  have hcprod : IsIso ((𝟙 (Lg'.obj E) ×ₘ c :
      ((Lg'.obj E, Lg'.obj (Lf.obj K)) : Q' × Q') ⟶ (Lg'.obj E, Lf'.obj (Lg.obj K)))) :=
    (isIso_prod_iff Q' Q').2 ⟨inferInstance, hc⟩
  have heq : αg.app (Rf.obj E, K) ≫ AP'.map (bcE ×ₘ 𝟙 (Lg.obj K)) ≫ p' =
      Lg.map p ≫ bc ≫ Rf'.map (αg'.app (E, Lf.obj K) ≫ AQ'.map (𝟙 (Lg'.obj E) ×ₘ c)) := hsq
  have hleft : IsIso (αg.app (Rf.obj E, K) ≫ AP'.map (bcE ×ₘ 𝟙 (Lg.obj K)) ≫ p') :=
    inferInstance
  rw [heq] at hleft
  exact IsIso.of_isIso_comp_right (Lg.map p)
    (bc ≫ Rf'.map (αg'.app (E, Lf.obj K) ≫ AQ'.map (𝟙 (Lg'.obj E) ×ₘ c)))

end Abstract

/-! ### Schemes -/

section Schemes

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X' X Y' Y : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X'.toRingedSpace.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X'.toRingedSpace.carrier).WEqualsLocallyBijective
    AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology X.toRingedSpace.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.toRingedSpace.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y'.toRingedSpace.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y'.toRingedSpace.carrier).WEqualsLocallyBijective
    AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.toRingedSpace.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.toRingedSpace.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Let `X' ⟶ X` over an open immersion `g : Y' ⟶ Y` be a cartesian square of schemes, with
vertical arrows `f'` and `f`.  If the projection formula map for `f'` is an isomorphism at the
pullbacks of `E` and `K`, then the pullback along `g` of that for `f` at `E` and `K` is an
isomorphism.  This is a step in the proof of [Stacks, Tag 08EU]. -/
theorem isIso_derivedPullback_map_projectionFormulaMap_of_isOpenImmersion
    [AlgebraicGeometry.IsOpenImmersion g] (sq : IsPullback g' f' f g)
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)))
    (h : IsIso (projectionFormulaMap f'.toLRSHom.toShHom
      ((derivedPullback g'.toLRSHom.toShHom).obj E)
      ((derivedPullback g.toLRSHom.toShHom).obj K))) :
    IsIso ((derivedPullback g.toLRSHom.toShHom).map
      (projectionFormulaMap f.toLRSHom.toShHom E K)) :=
  have : AlgebraicGeometry.IsOpenImmersion g' :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsOpenImmersion) sq.flip inferInstance
  DCAG.Cohomology.ProjectionFormulaPerfect.isIso_derivedPullback_map_projectionFormulaMap
    _ _ _ _
    (AlgebraicGeometry.isPullback_toShHom_of_isOpenImmersion g' f' f g sq) E K h

end Schemes

end DCAG.Cohomology.DerivedProjectionFormula

end
