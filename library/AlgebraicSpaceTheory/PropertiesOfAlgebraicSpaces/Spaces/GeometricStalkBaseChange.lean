/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricStalkBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import SchemeTheory.Varieties.Geometrically.Reduced
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RegularSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import Preliminaries.SitesAndSheaves.Point.OpensPointFiberStalk
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselization

/-!
# From the local ring of an étale chart to the étale local ring

Let $X$ be an algebraic space, $\bar x$ a geometric point, $(U, \bar u)$ an étale neighbourhood of
$\bar x$ whose chart is a scheme, and $u$ the image of $\bar u$ in $U$. For an $𝒪_X$-module $F$,
this file defines the map $𝒪_{U, u} → 𝒪_{X, \bar x}$ and the module $(F|_U)_u ⊗_{𝒪_{U, u}} 𝒪_{X,
\bar x}$, which is $F_{\bar x}$ for a quasi-coherent $F$ ([Stacks, Tag 05VP]).

## Main definitions

* `AlgebraicGeometry.Space.chartLocalRing`: the local ring $𝒪_{U, u}$.
* `AlgebraicGeometry.Space.chartLocalRingToEtaleLocalRing`: the map $𝒪_{U, u} → 𝒪_{X, \bar x}$.
* `AlgebraicGeometry.Space.chartZariskiModuleStalk`: the stalk $(F|_U)_u$.
* `AlgebraicGeometry.Space.chartStalkTensorEtaleLocalRing`: the module $(F|_U)_u ⊗_{𝒪_{U, u}} 𝒪_{X,
  \bar x}$.

## Main results

* `AlgebraicGeometry.Space.chartLocalRingToEtaleLocalRing_germ`: the map of local rings sends germs
  to germs.
* `AlgebraicGeometry.Space.faithfullyFlat_chartLocalRingToEtaleLocalRing`: it is faithfully flat.

## References

* [Stacks Project, Tag 05VP](https://stacks.math.columbia.edu/tag/05VP)
* [Stacks Project, Tag 04KF](https://stacks.math.columbia.edu/tag/04KF)
-/

@[expose] public section

open CategoryTheory IsLocalRing Opposite TopologicalSpace

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)

/-- The local ring $𝒪_{U, u}$ of the scheme of an étale neighbourhood of a geometric point. -/
noncomputable abbrev chartLocalRing {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) : CommRingCat.{u} :=
  (chartScheme V.chart).presheaf.stalk (chartPoint B S hS X V)

/-- The local ring $𝒪_{U, u}$ with the separable closure of its residue field in the residue field
of the geometric point. -/
noncomputable abbrev chartHenselizationTower {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) :
    HenselizationTower ↥(chartLocalRing B S hS X V)
      (separableClosure (ResidueField ↥(chartLocalRing B S hS X V))
        (chartGeometricPoint V).residueField) :=
  geometricHenselizationTower (chartScheme V.chart) (chartGeometricPoint V)

/-- The point $u$ of the site of opens of the scheme of an étale neighbourhood. -/
noncomputable abbrev chartZariskiPoint {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) :
    GrothendieckTopology.Point.{u} (Opens.grothendieckTopology (chartScheme V.chart)) :=
  Opens.pointGrothendieckTopology (chartPoint B S hS X V)

/-- The isomorphism of the stalk of the structure sheaf at
`AlgebraicGeometry.Space.chartZariskiPoint` with the local ring $𝒪_{U, u}$. -/
noncomputable abbrev chartZariskiFiberIso {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) :
    ((chartZariskiPoint B S hS X V).presheafFiber (A := CommRingCat.{u})).obj
        (chartScheme V.chart).presheaf ≅ chartLocalRing B S hS X V :=
  Opens.pointFiberStalkIso (chartPoint B S hS X V) (chartScheme V.chart).presheaf

include hX

/-- The isomorphism of the strict henselization of $𝒪_{U, u}$ with the étale local ring $𝒪_{X, \bar
x}$ (Tag 04KF). -/
noncomputable abbrev chartStrictHenselizationEquiv {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) :
    (chartHenselizationTower B S hS X V).strictHenselization ≃+* ↥(etaleLocalRing B S hS X x) :=
  strictHenselizationEquivEtaleLocalRing hX V (bigEtaleSiteOfFppfSite B)
    V.chart.obj.left.left.property (chartHenselizationTower B S hS X V)

/-- The map $𝒪_{U, u} → 𝒪_{X, \bar x}$ from the local ring of an étale chart at a point below $\bar
x$ to the étale local ring. -/
@[stacks 05VP "the canonical map O_{U, u} → O_{X, xbar}"]
noncomputable def chartLocalRingToEtaleLocalRing {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) :
    ↥(chartLocalRing B S hS X V) →+* ↥(etaleLocalRing B S hS X x) :=
  (chartStrictHenselizationEquiv B S hS X hX V).toRingHom.comp
    (algebraMap ↥(chartLocalRing B S hS X V)
      (chartHenselizationTower B S hS X V).strictHenselization)

/-- The map $𝒪_{U, u} → 𝒪_{X, \bar x}$ sends the germ at $u$ of a function on $U$ to its germ at
$\bar x$. -/
@[stacks 05VP "the comparison map is the identity on germs of regular functions"]
theorem chartLocalRingToEtaleLocalRing_germ {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (a : Γ(chartScheme V.chart, ⊤)) :
    chartLocalRingToEtaleLocalRing B S hS X hX V
        ((chartScheme V.chart).presheaf.germ ⊤ (chartPoint B S hS X V) trivial a) =
      etaleLocalRingGerm B S hS X x (op V) a :=
  strictHenselizationEquivEtaleLocalRing_germ hX V (bigEtaleSiteOfFppfSite B)
    V.chart.obj.left.left.property (chartHenselizationTower B S hS X V) a

/-- The map $𝒪_{U, u} → 𝒪_{X, \bar x}$ is faithfully flat. -/
@[stacks 05VP "the base-change map is faithfully flat"]
theorem faithfullyFlat_chartLocalRingToEtaleLocalRing {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) :
    (chartLocalRingToEtaleLocalRing B S hS X hX V).FaithfullyFlat := by
  have hFF : Module.FaithfullyFlat ↥(chartLocalRing B S hS X V)
      (chartHenselizationTower B S hS X V).strictHenselization :=
    IsLocalRing.IsHenselization.faithfullyFlat
      (L := separableClosure (ResidueField ↥(chartLocalRing B S hS X V))
        (chartGeometricPoint V).residueField)
  let _ : Algebra ↥(chartLocalRing B S hS X V) ↥(etaleLocalRing B S hS X x) :=
    (chartLocalRingToEtaleLocalRing B S hS X hX V).toAlgebra
  let e : (chartHenselizationTower B S hS X V).strictHenselization ≃ₐ[
      ↥(chartLocalRing B S hS X V)] ↥(etaleLocalRing B S hS X x) :=
    { chartStrictHenselizationEquiv B S hS X hX V with commutes' := fun _ ↦ rfl }
  exact Module.FaithfullyFlat.of_linearEquiv _ _ e.toLinearEquiv.symm

/-- The map $𝒪_{U, u} → 𝒪_{X, \bar x}$ is flat. -/
@[stacks 05VP "the base-change map is flat"]
theorem flat_chartLocalRingToEtaleLocalRing {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) :
    (chartLocalRingToEtaleLocalRing B S hS X hX V).Flat :=
  (faithfullyFlat_chartLocalRingToEtaleLocalRing B S hS X hX V).flat

/-- The map $𝒪_{U, u} → 𝒪_{X, \bar x}$ is injective. -/
theorem injective_chartLocalRingToEtaleLocalRing {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) :
    Function.Injective (chartLocalRingToEtaleLocalRing B S hS X hX V) :=
  (faithfullyFlat_chartLocalRingToEtaleLocalRing B S hS X hX V).injective

/-- The functor $- ⊗_{𝒪_{U, u}} 𝒪_{X, \bar x}$ from modules over $𝒪_{U, u}$ to modules over $𝒪_{X,
\bar x}$. -/
@[stacks 05VP "the base-change functor - ⊗_{O_{U, u}} O_{X, xbar}"]
noncomputable def chartStalkBaseChange {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) :
    ModuleCat.{max u m} ↥(chartLocalRing B S hS X V) ⥤
      ModuleCat.{max (u + 1) m} ↥(etaleLocalRing B S hS X x) :=
  ModuleCat.extendScalars (chartLocalRingToEtaleLocalRing B S hS X hX V)

/-- The stalk $(F|_U)_u$ of the restriction of an $𝒪_X$-module to the opens of an étale
neighbourhood, as a module over $𝒪_{U, u}$. -/
@[stacks 05VP "the Zariski stalk of the chart restriction, the left factor of the tensor"]
noncomputable def chartZariskiModuleStalk {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, m} B S hS X hX) :
    ModuleCat.{max u m} ↥(chartLocalRing B S hS X V) :=
  (ModuleCat.restrictScalars (chartZariskiFiberIso B S hS X V).inv.hom).obj
    (DCAG.moduleStalkLarge (chartZariskiPoint B S hS X V)
      (show Sheaf (Opens.grothendieckTopology (chartScheme V.chart)) CommRingCat.{u} from
        (chartScheme V.chart).sheaf)
      (restrictToChart B S hS hX F V.chart))

/-- The module $(F|_U)_u ⊗_{𝒪_{U, u}} 𝒪_{X, \bar x}$ over the étale local ring (Tag 05VP). -/
@[stacks 05VP "the left-hand side (phi^* F)_u ⊗_{O_{U, u}} O_{X, xbar}"]
noncomputable def chartStalkTensorEtaleLocalRing {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, m} B S hS X hX) :
    ModuleCat.{max (u + 1) m} ↥(etaleLocalRing B S hS X x) :=
  (chartStalkBaseChange.{u, m} B S hS X hX V).obj
    (chartZariskiModuleStalk B S hS X hX V F)

end AlgebraicGeometry.Space

end
