/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/CoherentStackSpanIso.lean and
StacksFrontier/AlgebraicGeometry/Quot/QuotientFunctorBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteLocallyFreeCoherent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ImageOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FibreDimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModulePullbackPermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusOnCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteSeparatedRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedMonoCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.ModulePullbackFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceDeterminedByPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.SelfProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import Preliminaries.ModulesOnSites.Stacks.CoherentLocallyNoetherian
public import SchemeTheory.EtaleMorphismsOfSchemes.UniversallyInjectiveUnramified.ClosedImmersion
public import SchemeTheory.MoreOnMorphisms.QuasiFiniteEtaleLocalisation
public import SchemeTheory.MorphismsOfSchemes.Pullback.AffineOpens

/-!
# The pullback of modules along an isomorphism of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.faithful_modulePullback_of_isIso`: the pullback is a faithful functor.
* `AlgebraicGeometry.Space.isFlatOver_modulePullback_iso_iff`,
  `AlgebraicGeometry.Space.isFinitePresentationOnSite_modulePullback_iso_iff`: a module is flat over
  an algebraic space, or of finite presentation, if and only if its pullback is.

## References

* [Stacks, Tags 03LU and 05VY]
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The pullback of modules along an isomorphism of algebraic spaces is faithful. -/
theorem faithful_modulePullback_of_isIso {Z X₀ : AlgebraicSpaces B S hS} (r : Z ⟶ X₀) [IsIso r] :
    (modulePullback B S hS r).Faithful :=
  Functor.Faithful.of_comp_iso (G := modulePullback B S hS (inv r))
    (modulePullbackCompIso B S hS (inv r) r ≪≫
      eqToIso (congrArg (modulePullback B S hS) (IsIso.inv_hom_id r)) ≪≫
      modulePullbackIdIso B S hS X₀)

/-- Let `e` be an isomorphism onto `X` and $g \colon X \to Z$.  A quasi-coherent module `M` on `X`
is flat over `Z` if and only if its pullback along `e` is ([Stacks, Tag 05VY]). -/
theorem isFlatOver_modulePullback_iso_iff {X X' Z : AlgebraicSpaces B S hS} (e : X' ≅ X)
    (g : X ⟶ Z) (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite) :
    IsFlatOver B S hS X'.2 (e.hom ≫ g).hom ((modulePullback B S hS e.hom).obj M) ↔
      IsFlatOver B S hS X.2 g.hom M := by
  have := hM
  exact (isFlatOver_modulePullback_iff_of_isSurjective_of_isFlat B S hS e.hom g M
    (isSurjective_of_isIso B S hS e.hom.hom)
    (isFlat_of_isEtale B S hS (isEtale_of_isIso B S hS e.hom.hom))).symm

/-- A module is of finite presentation if and only if its pullback along an isomorphism of algebraic
spaces is. -/
theorem isFinitePresentationOnSite_modulePullback_iso_iff {X X' : AlgebraicSpaces B S hS}
    (e : X' ≅ X) (M : Modules.{u, u} B S hS X.1 X.2) :
    ((modulePullback B S hS e.hom).obj M).IsFinitePresentationOnSite ↔
      M.IsFinitePresentationOnSite := by
  refine ⟨fun h ↦ ?_, fun h ↦ isFinitePresentationOnSite_modulePullback B S hS e.hom M h⟩
  refine SheafOfModules.IsFinitePresentationOnSite.of_iso
    (((modulePushforwardCoherence B S hS).modulePullbackEquivalence e).unitIso.app M).symm ?_
  exact isFinitePresentationOnSite_modulePullback B S hS e.inv _ h

end AlgebraicGeometry.Space
