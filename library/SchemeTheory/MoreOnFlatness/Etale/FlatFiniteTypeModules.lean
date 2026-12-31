/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/FlatFiniteTypeModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.StalkFinitePresentation
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.PullbackFlatness
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# Flatness of the restriction of a module to an open subscheme

## Main results

* `AlgebraicGeometry.isFlatOverAt_pullback_ι_iff`: the restriction of a module to an open subscheme
  is flat over the base at a point if and only if the module is
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The restriction of a module to an open subscheme is flat over the base at a point if and only if
the module is. -/
theorem isFlatOverAt_pullback_ι_iff {P T : Scheme.{u}} (h : P ⟶ T) (V : P.Opens)
    (G : P.Modules) (p : V) :
    IsFlatOverAt (V.ι ≫ h).toLRSHom.toShHom ((Scheme.Modules.pullback V.ι).obj G) p ↔
      IsFlatOverAt h.toLRSHom.toShHom G (V.ι p) :=
  (isFlatOverAt_iff_modulePullback_isFlatOverAt V.ι h G p (Flat.stalkMap V.ι p)).symm

end AlgebraicGeometry

end
