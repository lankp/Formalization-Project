/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/HigherDirectImageBaseChangeAffineDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageBaseChangeAffine
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModulesHasDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ToposModuleDerivedBaseChangeMap
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ToposModuleBaseChangeComparison
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ToposModuleDerivedBaseChangeHigher

/-!
# The base change map in the derived category over affine bases

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace BaseChangeDiagram

variable (D : BaseChangeDiagram B S hS)

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] modulesAbelianSmallEtale
attribute [local instance] hasInjectiveResolutions_modules enoughInjectives_modules
attribute [local instance] degreewiseBaseChangeHasDerivedCategory

/-- For affine bases, a flat `g` and a quasi-compact and quasi-separated `f`, the morphism
`g^* Rf_* 𝓕 ⟶ Rf'_* (g')^* 𝓕` is an isomorphism for a quasi-coherent `𝓕`. -/
theorem isIso_toposModuleDerivedBaseChangeMap_app_single_of_affine
    [PreservesFiniteLimits (modulePullback B S hS D.g)]
    [PreservesFiniteColimits (modulePullback B S hS D.g)]
    (hg : IsFlat B S hS D.g.hom)
    (hqc : IsQuasiCompact B S hS D.f.hom) (hqs : IsQuasiSeparated B S hS D.f.hom)
    (V₀ : SmallEtale B S hS D.Y.1) [IsIso V₀.obj.hom] [IsAffine (chartScheme V₀)]
    (V₀' : SmallEtale B S hS D.Y'.1) [IsIso V₀'.obj.hom] [IsAffine (chartScheme V₀')] :
    IsIso ((toposModuleDerivedBaseChangeMap D.f D.g D.f' D.g' D.isPullback.w).app
      ((DerivedCategory.Plus.singleFunctor (Modules.{u, u} B S hS D.X.1 D.X.2) 0).obj D.F)) := by
  have := D.preservesFiniteLimits_pullback_g' hg
  have := preservesFiniteColimits_modulePullback_smallEtale B S hS D.g'
  have := D.quasiIso_resolutionComparison hg
  have hq : QuasiIso (DCAG.Cohomology.RightDerivedCoEdge.baseChangeComplexMap
      (modulePullbackAdjunction B S hS D.g) (modulePullbackAdjunction B S hS D.g')
      (modulePushforwardSquareComparisonIso D.f D.g D.f' D.g' D.isPullback.w)
      (injectiveResolution D.F).cocomplex (D.resolutionComparison hg)) :=
    ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).2
      (D.isIso_homologyMap_baseChange_affine hg hqc hqs
        V₀ V₀' n)⟩
  exact
    DCAG.Cohomology.RightDerivedCoEdge.isIso_derived_app_single_of_quasiIso_baseChangeComplexMap
      (toposModulePushforward D.f) (toposModulePushforward D.f') (modulePullback B S hS D.g)
      (modulePullback B S hS D.g') (toposModuleBaseChangeMap D.f D.g D.f' D.g' D.isPullback.w)
      (asIso (modulePullback B S hS D.g).rightDerivedFunctorPlusUnith)
      (modulePullbackAdjunction B S hS D.g) (modulePullbackAdjunction B S hS D.g')
      (modulePushforwardSquareComparisonIso D.f D.g D.f' D.g' D.isPullback.w)
      (toposModulePushforwardIsoModulePushforward D.f)
      (toposModulePushforwardIsoModulePushforward D.f')
      (by rw [toposModuleBaseChangeMap_eq_moduleBaseChangeMap, moduleBaseChangeMap_eq_mate]; rfl)
      D.F (injectiveResolution D.pulledBack) (D.resolutionComparison hg) hq

end BaseChangeDiagram

end AlgebraicGeometry.Space
