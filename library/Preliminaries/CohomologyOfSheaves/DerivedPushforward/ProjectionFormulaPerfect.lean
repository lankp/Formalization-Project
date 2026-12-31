/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ProjectionFormulaPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Preliminaries.Categories.Adjunction.CounitHomExt
public import Preliminaries.Categories.Adjunction.MateOfInvertibleCounit
public import Preliminaries.CohomologyOfSheaves.BaseChange.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedLocality.InvertibilityOnAnOpenCover
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ConnectivityOnABasis
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaBaseChange
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaStrictlyPerfect
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaUnitKFlat
public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.Basic
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.UnboundedDerivedPushforward
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# The projection morphism is local on the target

Consider a Cartesian square of ringed spaces with `f : X ⟶ Y`, an open immersion `g : Y' ⟶ Y` and
base change `f' : X' ⟶ Y'`. If the projection morphism of `f'` at the restrictions of `E` and `K` is
an isomorphism, then so is the restriction to `Y'` of the projection morphism of `f` at `E` and `K`.

## Main results

* `DCAG.Cohomology.ProjectionFormulaPerfect.isIso_derivedPullback_map_projectionFormulaMap`: the
  statement.

## References

* [Stacks Project, Tag 0B54](https://stacks.math.columbia.edu/tag/0B54)
* [Stacks Project, Tag 0B6B](https://stacks.math.columbia.edu/tag/0B6B)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction StrictlyPerfect
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.DerivedProjectionFormula
open DCAG.DerivedTensor.RingedSite

universe u

noncomputable section

namespace DCAG.Cohomology.ProjectionFormulaPerfect

/-- Presheaves of abelian groups on a ringed space have a sheafification. -/
theorem hasSheafifyOpens (Z : RingedSpace.{u, u}) :
    HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u} :=
  DCAG.AssociatedSheaf.hasModuleSheafify.{u, u} Z

/-- A morphism of presheaves of abelian groups on a ringed space is an isomorphism after
sheafification if and only if it is locally bijective. -/
theorem wEqualsLocallyBijectiveOpens (Z : RingedSpace.{u, u}) :
    (Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective.{u, u} Z

attribute [local instance] HasDerivedCategory.standard

/-- If `a ≫ b = c ≫ d` and `a`, `b`, `d` are isomorphisms, then so is `c`. -/
theorem isIso_of_comp_eq {C : Type*} [Category C] {W X Y Z : C} {a : W ⟶ X} {b : X ⟶ Y}
    {c : W ⟶ Z} {d : Z ⟶ Y} (hab : a ≫ b = c ≫ d)
    (ha : IsIso a) (hb : IsIso b) (hd : IsIso d) : IsIso c := by
  have hcd : IsIso (c ≫ d) := hab ▸ IsIso.comp_isIso
  exact (isIso_comp_right_iff c d).mp hcd

variable {X' X Y' Y : RingedSpace.{u, u}}
  (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X'.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X'.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y'.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y'.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Let `g' ≫ f = f' ≫ g` be a Cartesian square of ringed spaces in which `g` and `g'` are open
immersions. If the projection morphism of `f'` at `Lg'^* E` and `Lg^* K` is an isomorphism, then so
is the image under `Lg^*` of the projection morphism of `f` at `E` and `K`. -/
@[stacks 08EU "localization on the target"]
theorem isIso_derivedPullback_map_projectionFormulaMap
    [SheafedSpace.IsOpenImmersion g'] [SheafedSpace.IsOpenImmersion g]
    (sq : IsPullback g' f' f g)
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)))
    (h : IsIso (projectionFormulaMap f' ((derivedPullback g').obj E)
      ((derivedPullback g).obj K))) :
    IsIso ((derivedPullback g).map (projectionFormulaMap f E K)) := by
  have hbc := DCAG.Cohomology.DerivedBaseChange.isIso_derivedBaseChangeMap_of_isOpenImmersions
    g' f' f g sq
  have key : _ = _ := projectionFormulaMap_derivedBaseChangeMap g' f' f g sq.w E K
  refine isIso_of_comp_eq key
    ((DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso g).app _).isIso_hom ?_ ?_
  · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ h
    refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
    exact ⟨⟨Prod.mkHom (inv (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap
      g' f' f g sq.w E)) (𝟙 _), by ext <;> simp, by ext <;> simp⟩⟩
  · refine @IsIso.comp_isIso _ _ _ _ _ _ _ (hbc _) ?_
    refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
    refine @IsIso.comp_isIso _ _ _ _ _ _ _
      ((DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso g').app _).isIso_hom ?_
    refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
    exact ⟨⟨Prod.mkHom (𝟙 _) ((derivedPullbackSquareIso g' f' f g sq.w).hom.app K),
      by ext <;> simp, by ext <;> simp⟩⟩

end DCAG.Cohomology.ProjectionFormulaPerfect

end

end
