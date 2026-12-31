/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatModuleEtaleChartTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Different.Support.EtaleDiscreteFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Specializations
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModulePointChartIndependence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae03KM
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRestriction
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import SchemeTheory.Descent.Finiteness.PushforwardFinite
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.MoreOnFlatness.Etale.FlatFiniteTypeModules
public import SchemeTheory.MoreOnFlatness.Etale.FlatFiniteTypeNeighborhood

/-!
# The restriction to an étale chart as a pullback

Let `U ⟶ X` be an étale morphism from a scheme to an algebraic space. The restriction of a
quasi-coherent `𝒪_X`-module to the chart `U` is isomorphic to its pullback to the algebraic space
`U`, read on the scheme `U`.

## References

* [Stacks Project, Tag 05VU](https://stacks.math.columbia.edu/tag/05VU)
* [Stacks Project, Tag 05VV](https://stacks.math.columbia.edu/tag/05VV)
* [Stacks Project, Tag 08KT](https://stacks.math.columbia.edu/tag/08KT)
* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An étale morphism from a scheme to `X` as an étale chart of `X`. -/
def etaleChartOfIsEtale {X : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS}
    (a : yoneda.obj U ⟶ X.1) (ha : IsEtale B S hS a) : SmallEtale B S hS X.1 :=
  ⟨CostructuredArrow.mk a, (isEtale_iff_presheaf_of_yoneda B S hS a).1 ha⟩

/-- The pullback of a module along the identity of a scheme of the site is the module. -/
def pullbackToSchemeMapIdIso (U : BigFppfOver B S hS)
    (M : ((BigFppfOver.toScheme B S hS).obj U).Modules) :
    (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map (𝟙 U))).obj M ≅ M :=
  eqToIso (congrArg (fun φ ↦ (Scheme.Modules.pullback φ).obj M)
      ((BigFppfOver.toScheme B S hS).map_id U)) ≪≫
    (Scheme.Modules.pullbackId ((BigFppfOver.toScheme B S hS).obj U)).app M

/-- Let `a : U ⟶ X` be an étale morphism from a scheme. The restriction of a quasi-coherent
`𝒪_X`-module to the chart `U` is isomorphic to the module on the scheme `U` that its pullback along
`a` defines. -/
def restrictToChartIsoRepresentedZariskiRestrictionPullback {X : AlgebraicSpaces B S hS}
    {U : BigFppfOver B S hS} (a : yoneda.obj U ⟶ X.1) (ha : IsEtale B S hS a)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) :
    restrictToChart B S hS X.2 F (etaleChartOfIsEtale B S hS a ha) ≅
      representedZariskiRestriction B S hS U (isAlgebraicSpace_yoneda B S hS U)
        ((modulePullback B S hS
          (ObjectProperty.homMk a : schemeSpace U ⟶ X)).obj F) :=
  (pullbackToSchemeMapIdIso B S hS U
      (restrictToChart B S hS X.2 F (etaleChartOfIsEtale B S hS a ha))).symm ≪≫
    restrictToChartBaseChangeIso B S hS (X := schemeSpace U) (Z := X)
      (ObjectProperty.homMk a) F hF (etaleChartOfIsEtale B S hS a ha)
      (selfChart B S hS U) (𝟙 U)
      (congrArg (fun φ : yoneda.obj U ⟶ yoneda.obj U ↦ φ ≫ a) (yoneda.map_id U))

end AlgebraicGeometry.Space

end
