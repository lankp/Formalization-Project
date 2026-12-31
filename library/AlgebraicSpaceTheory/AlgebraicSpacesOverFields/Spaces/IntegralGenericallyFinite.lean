/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IntegralGenericallyFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.DominantGenericPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FieldFibreTopologicalDimension
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FiniteProperQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RelativeDimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperClosedSubsetBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedAffineBase
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.LargeFieldPoints
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# Quasi-finite points and transcendence degree

## Main results

* `AlgebraicGeometry.Space.hasTranscendenceDegreeAt_zero_of_isQuasiFiniteAt`: a morphism of
  algebraic spaces has transcendence degree zero at a point where it is quasi-finite

## References

* [Stacks Project, Tag 0AD5](https://stacks.math.columbia.edu/tag/0AD5)
* [Stacks Project, Tag 06RX](https://stacks.math.columbia.edu/tag/06RX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `p : U ⟶ V` be a locally quasi-finite morphism of schemes.  The extension
`κ(u) / κ(p u)` has transcendence degree zero for each `u ∈ U`. -/
private theorem toENat_trdeg_residueField_eq_zero_of_locallyQuasiFinite {U V : Scheme.{u}}
    (p : U ⟶ V) [LocallyQuasiFinite p] (u : U) :
    letI : Algebra (V.residueField (p u)) (U.residueField u) :=
      (p.residueFieldMap u).hom.toAlgebra
    Cardinal.toENat (Algebra.trdeg (V.residueField (p u)) (U.residueField u)) = 0 := by
  let _ : Algebra (V.residueField (p u)) (U.residueField u) :=
    (p.residueFieldMap u).hom.toAlgebra
  have : Module.Finite (V.residueField (p u)) (U.residueField u) :=
    residueField_module_finite_of_locallyQuasiFinite p u
  have : Algebra.IsAlgebraic (V.residueField (p u)) (U.residueField u) :=
    Algebra.IsAlgebraic.of_finite _ _
  rw [_root_.trdeg_eq_zero (R := V.residueField (p u)) (A := U.residueField u)]
  simp

/-- A morphism of algebraic spaces over `S` that is quasi-finite at `x` has transcendence degree
zero at `x`. -/
@[stacks 0AD5 "condition (4) implies condition (1)"]
theorem hasTranscendenceDegreeAt_zero_of_isQuasiFiniteAt
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    {x : points B S hS X} (h : IsQuasiFiniteAt B S hS f x) :
    HasTranscendenceDegreeAt B S hS f x 0 := by
  obtain ⟨U, hU, x', hx', hqf⟩ := h
  have hUf : HasTranscendenceDegreeAt B S hS (U.ι ≫ f) x' 0 := by
    obtain ⟨c⟩ := exists_etaleChartAtPoint B S hS hU.1 hY (U.ι ≫ f) x'
    rw [hasTranscendenceDegreeAt_iff_of_chart B S hS 0 (U.ι ≫ f) x' c]
    have hP := hqf c.U c.V c.a c.b c.h c.a_etale c.b_etale c.comm
    have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map c.h) := hP.1
    have : LocallyQuasiFinite ((BigFppfOver.toScheme B S hS).map c.h) := hP.2
    exact toENat_trdeg_residueField_eq_zero_of_locallyQuasiFinite _ (c.sourcePoint B S hS)
  have hx := (hasTranscendenceDegreeAt_comp_iff_of_isLocallyQuasiFinite B S hS hU.1 hX hY
    U.ι f (isLocallyQuasiFinite_of_isEtale B S hS hX (isEtale_ι_of_isOpenSubspace hU)) x' 0).1
    hUf
  rwa [hx'] at hx

end AlgebraicGeometry.Space
