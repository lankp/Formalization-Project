/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedZariskiRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import Preliminaries.MoreOnAlgebra.KFlat.ProjectiveResolution
public import Preliminaries.MoreOnAlgebra.Homotopy
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleSections
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartZariskiStalkOrdinary
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartStalkTensorIsomorphism
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionFunctorial
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms

/-!
# Modules on the algebraic space represented by a scheme

Let `U` be an object of the big fppf site over `S`. The identity is an étale chart of the algebraic
space represented by `U`. Restriction to this chart takes modules on the small étale site of the
algebraic space to modules on the Zariski site of the scheme `U`.

## Main definitions

* `AlgebraicGeometry.Space.selfChart`: the identity as an étale chart.
* `AlgebraicGeometry.Space.representedZariskiRestrictionFunctor`: the restriction to the Zariski
  site.

## Main results

* `AlgebraicGeometry.Space.isEtale_schemeSpaceMap`: an étale morphism of schemes is étale as a
  morphism of algebraic spaces.

## References

* [Stacks Project, Lemma 71.2.1 (Tag 0CTW)](https://stacks.math.columbia.edu/tag/0CTW)
* [Stacks Project, Tag 056L](https://stacks.math.columbia.edu/tag/056L)
* [Stacks Project, Tag 03BV](https://stacks.math.columbia.edu/tag/03BV)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
* [Stacks Project, Tag 05VP](https://stacks.math.columbia.edu/tag/05VP)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-! ### The identity chart of a represented presheaf -/

/-- The identity of a represented presheaf is an étale chart. -/
theorem isEtaleChart_id_yoneda :
    IsEtaleChart B S hS (yoneda.obj U) (CostructuredArrow.mk (𝟙 (yoneda.obj U))) :=
  presheaf_etale_id B S hS U

/-- The identity as an étale chart of the algebraic space represented by `U`. -/
def selfChart : SmallEtale B S hS (yoneda.obj U) :=
  ⟨CostructuredArrow.mk (𝟙 (yoneda.obj U)), isEtaleChart_id_yoneda B S hS U⟩

/-! ### Restricting a module to the representing scheme -/

/-- The functor from the modules on the small étale site of the algebraic space represented by `U`
to the modules on the Zariski site of the scheme `U`. -/
noncomputable def representedZariskiRestrictionFunctor
    (hU : IsAlgebraicSpace B S hS (yoneda.obj U)) :
    Modules.{u, u} B S hS (yoneda.obj U) hU ⥤
      ((BigFppfOver.toScheme B S hS).obj U).Modules :=
  restrictToChartFunctor B S hS hU (selfChart B S hS U)

/-- The restriction of a module on the algebraic space represented by `U` to the Zariski site of the
scheme `U`. -/
noncomputable def representedZariskiRestriction
    (hU : IsAlgebraicSpace B S hS (yoneda.obj U))
    (M : Modules.{u, u} B S hS (yoneda.obj U) hU) :
    ((BigFppfOver.toScheme B S hS).obj U).Modules :=
  restrictToChart B S hS hU M (selfChart B S hS U)

/-- The isomorphism of restrictions to the Zariski site given by an isomorphism of modules. -/
noncomputable def representedZariskiRestrictionIso
    (hU : IsAlgebraicSpace B S hS (yoneda.obj U))
    {M N : Modules.{u, u} B S hS (yoneda.obj U) hU} (e : M ≅ N) :
    representedZariskiRestriction B S hS U hU M ≅
      representedZariskiRestriction B S hS U hU N :=
  (representedZariskiRestrictionFunctor B S hS U hU).mapIso e

/-! ### Charts coming from an étale morphism of the site -/

section EtaleHom

variable {U' : BigFppfOver B S hS}

/-- An étale morphism of schemes in the site is étale as a morphism of algebraic spaces. -/
theorem isEtale_schemeSpaceMap (g : U ⟶ U')
    (hg : AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map g)) :
    IsEtale B S hS (schemeSpaceMap g).hom :=
  (isEtale_iff_presheaf_of_yoneda B S hS (yoneda.map g)).2
    ((presheaf_yoneda_map_etale_iff B S hS g).2 hg)

end EtaleHom

end AlgebraicGeometry.Space
