/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffinePushforwardQuasicoherentExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleAffinePushforwardExactness
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctions
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedGlobalSections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IsoInvariance
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineBaseChangeChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic

/-!
# The direct image along an affine morphism of algebraic spaces is exact on quasi-coherent modules

Let `h : Z ⟶ W` be an affine morphism of algebraic spaces over a scheme `S` contained in a big fppf
site `B`.

## Main results

* `AlgebraicGeometry.Space.shortExact_map_modulePushforward_of_isAffineHom`: `h_*` carries the short
  exact sequence of a quasi-coherent submodule of a quasi-coherent module and its quotient to a
  short exact sequence.
* `AlgebraicGeometry.Space.preservesCokernel_submoduleι_modulePushforward_of_isAffineHom`: `h_*`
  preserves the cokernel of the inclusion of a quasi-coherent submodule of a quasi-coherent module.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Z W : AlgebraicSpaces B S hS}

/-- The direct image along an affine morphism carries the short exact sequence of a quasi-coherent
submodule of a quasi-coherent module to a short exact sequence. -/
theorem shortExact_map_modulePushforward_of_isAffineHom (h : Z ⟶ W)
    (hh : IsAffineHom B S hS h.hom) (G : Modules.{u, u} B S hS Z.1 Z.2)
    (hG : G.IsQuasicoherentOnSite) (K : G.Submodule)
    (hK : K.toSheafOfModules.IsQuasicoherentOnSite) :
    ((submoduleQuotientShortComplex B S hS Z G K).map
      (modulePushforward B S hS h)).ShortExact := by
  have hlim : PreservesLimits (modulePushforward B S hS h) :=
    (modulePullbackAdjunction B S hS h).rightAdjoint_preservesLimits
  have hfk := KernelFork.mapIsLimit _
    (shortExact_submoduleQuotientShortComplex B S hS Z G K).fIsKernel (modulePushforward B S hS h)
  have hcok : (cokernel K.ι).IsQuasicoherentOnSite :=
    isQuasicoherentOnSite_cokernel B S hS Z.1 Z.2 K.ι
  exact { exact := ShortComplex.exact_of_f_is_kernel _ hfk
          mono_f := mono_of_isLimit_fork hfk
          epi_g := epi_modulePushforward_map_of_isAffineHom h hh hG hcok (cokernel.π K.ι) }

/-- **The direct image along an affine morphism of algebraic spaces preserves the cokernel of the
inclusion of a quasi-coherent submodule of a quasi-coherent module.** -/
theorem preservesCokernel_submoduleι_modulePushforward_of_isAffineHom (h : Z ⟶ W)
    (hh : IsAffineHom B S hS h.hom) (G : Modules.{u, u} B S hS Z.1 Z.2)
    (hG : G.IsQuasicoherentOnSite) (K : G.Submodule)
    (hK : K.toSheafOfModules.IsQuasicoherentOnSite) :
    PreservesColimit (parallelPair K.ι 0) (modulePushforward B S hS h) := by
  have hSE := shortExact_map_modulePushforward_of_isAffineHom B S hS h hh G hG K hK
  refine preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel K.ι) ?_
  exact (CokernelCofork.isColimitMapCoconeEquiv _ (modulePushforward B S hS h)).2
    hSE.gIsCokernel

end AlgebraicGeometry.Space
