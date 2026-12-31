/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/ProperSmoothFormsPerfectBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerFiniteType
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerRank
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleKGroup
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerInvertible
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionMonoidal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Sheaf
public import Preliminaries.SheavesOfModules.SymmetricPullback.Iso
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.DeRham.Complex.DifferentialForms
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import Preliminaries.DerivedCategories.CartanEilenbergResolutions.Basic
public import Mathlib.CategoryTheory.Abelian.Exact
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Filtration
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerComparison
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.ModulesOnSites.Sheaf.SectionwiseAlgebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.DividedPowerAlgebra.Crystalline.Differentials.Connection
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk
public import Preliminaries.ModulesOnSites.Sheaf.HomogeneousProdLeft
public import Preliminaries.SheavesOfModules.Differentials
public import Preliminaries.SheavesOfModules.Differentials.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.Qcqs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Morphisms.Differentials.FiniteType
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.DerivedScalarRestriction
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.PushforwardOfAnInjective
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModuleFunctors
public import SchemeTheory.Descent.VectorBundleCodimensionOne
public import SchemeTheory.MorphismsOfSchemes.Smooth.DifferentialsLocallyFree
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatPushforwardBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleComparison
public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree

/-!
# The relative differential forms of a smooth morphism

Let `f : X ⟶ S` be a smooth morphism of schemes. The sheaf `Ω^p_{X/S}` of relative differential
`p`-forms is the degree-`p` exterior power of `Ω_{X/S}`, which is finite locally free by
[Stacks, Tag 02G1]. This file proves that every exterior power of a finite locally free sheaf of
modules is again finite locally free, and reads off the properties of `Ω^p_{X/S}` that the
proofs of [Stacks, Tag 0FM0] use: finite local freeness, finite presentation, flatness over
`S`, perfectness of `Ω^p_{X/S}` placed in degree zero as an object of `D(𝒪_X)`, and the vanishing
of the forms of high degree over a quasi-compact open.

## Main results

* `AlgebraicGeometry.ProperSmoothDeRham.isFiniteLocallyFree_exteriorPower`: on any site, every
  exterior power of a finite locally free sheaf of modules is finite locally free. This is
  clause (6) of [Stacks, Tag 01CK] for the exterior power in the finite locally free case;
  `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower` is the version
  that tracks the rank and therefore needs the rank to be constant, which it need not be for an
  unranked finite locally free sheaf.

The four assertions of [Stacks, Tag 0FM0] are
`AlgebraicGeometry.ProperSmoothDeRham.isPerfect_derivedPushforward_forms` and
`AlgebraicGeometry.ProperSmoothDeRham.isIso_derivedBaseChangeMap_forms` for `Rf_*Ω^p_{X/S}`,
and `AlgebraicGeometry.ProperSmoothDeRham.isPerfect_derivedPushforward_deRhamComplex` and
`AlgebraicGeometry.ProperSmoothDeRham.isIso_derivedBaseChangeMap_deRhamComplex` for
`Rf_*Ω^•_{X/S}`.

## Implementation notes

**The exterior power of a finite locally free sheaf.** The proof is the proof of
`DCAG.SheafOfModules.isFiniteLocallyFreeOfRank_exteriorPower` with the rank bookkeeping
deleted. Finite local freeness of `F` gives local generators data `q` whose projections
`free (γ i) ⟶ F|_{X i}` are invertible with `γ i` finite; the composite of
`DCAG.SheafOfModules.exteriorPowerOverIso` — which passes from the exterior power computed on
the site to the one computed on the slice site over `X i` — with
`DCAG.SheafOfModules.exteriorPowerFreeIsoOfIsoAnyIndex` — which computes the exterior power of
a free sheaf on an arbitrary index type, well-ordered here to supply the linear order Mathlib's
exterior basis needs — trivialises `⋀ⁿ F` over `X i` on the `n`-element subsets of `γ i`, of
which there are finitely many. That trivialisation is turned back into generators by
`SheafOfModules.GeneratingSections.ofEpi` of the canonical basis of the free sheaf, exactly as
`AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_iff` does for a single open.

**The two copies of finite local freeness.** The statement is at
`AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree`, the class carrying [Stacks, Tag 01C6]
(2), which is the one [Stacks, Tag 02G1] concludes. The finite-presentation and perfectness
results consume the other copy, `DCAG.FiniteLocallyFree.IsFiniteLocallyFree`; the two are
crossed by `DCAG.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree`.

**Flatness over the base.** `Ω^p_{X/S}` is finite locally free over `𝒪_X` and `𝒪_X` is flat
over `𝒪_S` because `f` is flat ([Stacks, Tag 02N3], and a smooth morphism is flat), so the
stalks of `Ω^p_{X/S}` are flat over the stalks of `𝒪_S`. That composition is
`AlgebraicGeometry.VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree`.

## References

* [Stacks Project, Tag 0FM0](https://stacks.math.columbia.edu/tag/0FM0)
* [Stacks Project, Tag 02G1](https://stacks.math.columbia.edu/tag/02G1)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
* [Stacks Project, Tag 05P2](https://stacks.math.columbia.edu/tag/05P2)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction StrictlyPerfect

universe v u₁ u

namespace AlgebraicGeometry.ProperSmoothDeRham

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback StrictlyPerfect.structureSheafOfRings
  StrictlyPerfect.structureModule

/-- The category of `𝒪_X`-modules at the spelling
`DCAG.DerivedTensor.RingedSite.Modules` the derived tensor product is written at is abelian:
it is `AlgebraicGeometry.Scheme.Modules` with the structure sheaf of rings spelled through
`CategoryTheory.Sheaf.toRingCat`, so this is the instance for the latter, restated. It is local
and is needed only because in the import closure of this file — which contains the sheaf-algebra
development that `Ω^p_{X/S}` is built from — instance search no longer crosses the two spellings
on its own. -/
local instance abelianDerivedTensorModules (X : Scheme.{u}) :
    Abelian (DCAG.DerivedTensor.RingedSite.Modules X.sheaf) :=
  inferInstanceAs (Abelian X.Modules)

/-! ### Exterior powers of a finite locally free sheaf of modules -/

section Site

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  {Osharp : Sheaf J CommRingCat.{u}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]
  [∀ U : C, (J.over U).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
  {F : _root_.SheafOfModules.{u} (Sheaf.toRingCat J Osharp)}

/-- **A trivialising covering of a finite locally free sheaf of modules trivialises its exterior
powers.** If `F` is finite locally free, there is a trivialising covering of `F` by objects
`X i` with finite index types `γ i` over which every exterior power `⋀ⁿ F` is free on the
`n`-element subsets of `γ i`.

The isomorphism is the composite of `DCAG.SheafOfModules.exteriorPowerOverIso` — which passes
from the exterior power computed on the site to the one computed on the slice site over `X i` —
with `DCAG.SheafOfModules.exteriorPowerFreeIsoOfIsoAnyIndex`, which computes the exterior power
of a free sheaf on an arbitrary index type, well-ordered here to supply the linear order
Mathlib's exterior basis needs. -/
@[sga "6 X 6.1" "special case"]
public theorem exists_exteriorPower_over_iso_free
    (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras J F)
    [hF : SheafOfModules.IsFiniteLocallyFree.{u, v, u₁} F] :
    ∃ q : F.LocalGeneratorsData.{u₁}, (∀ i, Finite (q.generators i).I) ∧
      ∀ (i : q.I) (n : ℕ), Nonempty ((A.exteriorPower n).over (q.X i) ≅
        _root_.SheafOfModules.free (R := (Sheaf.toRingCat J Osharp).over (q.X i))
          ↥(Set.powersetCard ((q.generators i).I) n)) := by
  classical
  obtain ⟨q, hfree, hfin⟩ := hF.exists_isFiniteLocallyFreeData
  refine ⟨q, fun i => (hfin.isFiniteType i).finite, fun i n => ?_⟩
  let _ : LinearOrder ((q.generators i).I) := IsWellOrder.linearOrder WellOrderingRel
  have : IsIso (q.generators i).π := hfree.isIso i
  let B := _root_.SheafOfModules.algebras (Osharp := Osharp.over (q.X i)) (J.over (q.X i))
    (show _root_.SheafOfModules.{u} (Sheaf.toRingCat (J.over (q.X i)) (Osharp.over (q.X i)))
      from F.over (q.X i))
  exact ⟨(DCAG.SheafOfModules.exteriorPowerOverIso F (q.X i) n A.exterior A.exteriorGenerator
      A.exterior_isExteriorAlgebra B.exterior B.exteriorGenerator
      B.exterior_isExteriorAlgebra).trans
    (DCAG.SheafOfModules.exteriorPowerFreeIsoOfIsoAnyIndex (J.over (q.X i))
      ((q.generators i).I) n B (asIso (q.generators i).π).symm)⟩

/-- **Every exterior power of a finite locally free sheaf of modules is finite locally free.**
This is clause (6) of [Stacks, Tag 01CK] for the exterior power, in the case of a *finite*
locally free sheaf, and with no claim about ranks — which is what makes it applicable to a
sheaf whose local rank is not constant.

A trivialising covering for `F` with index types `γ i` is a trivialising covering for `⋀ⁿ F`
with index types the `n`-element subsets of `γ i`, which are finite in number because the `γ i`
are finite (`exists_exteriorPower_over_iso_free`). -/
@[ega "0 5.5.4" "partial", sga "6 X 6.1" "special case"]
public theorem isFiniteLocallyFree_exteriorPower
    (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras J F) (n : ℕ)
    [SheafOfModules.IsFiniteLocallyFree.{u, v, u₁} F] :
    SheafOfModules.IsFiniteLocallyFree.{u, v, u₁} (A.exteriorPower n) := by
  classical
  obtain ⟨q, hfin, hE⟩ := exists_exteriorPower_over_iso_free A
  have E : ∀ i : q.I, (A.exteriorPower n).over (q.X i) ≅
      _root_.SheafOfModules.free (R := (Sheaf.toRingCat J Osharp).over (q.X i))
        ↥(Set.powersetCard ((q.generators i).I) n) := fun i => (hE i n).some
  have hfinite : ∀ i : q.I, Finite ↥(Set.powersetCard ((q.generators i).I) n) := fun i =>
    have : Finite ((q.generators i).I) := hfin i
    inferInstance
  refine ⟨⟨⟨q.I, q.X, q.coversTop, fun i =>
      (_root_.SheafOfModules.free.generatingSections
        ↥(Set.powersetCard ((q.generators i).I) n)).ofEpi (E i).inv⟩, ?_, ?_⟩⟩
  · constructor
    intro i
    change IsIso ((_root_.SheafOfModules.free.generatingSections
      ↥(Set.powersetCard ((q.generators i).I) n)).ofEpi (E i).inv).π
    have h0 : IsIso (_root_.SheafOfModules.free.generatingSections
        (R := (Sheaf.toRingCat J Osharp).over (q.X i))
        ↥(Set.powersetCard ((q.generators i).I) n)).π := by
      rw [_root_.SheafOfModules.free.generatingSections_π]
      exact IsIso.id _
    rw [_root_.SheafOfModules.GeneratingSections.ofEpi_π]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h0 inferInstance
  · constructor
    intro i
    exact ⟨hfinite i⟩

end Site

/-- **Every exterior power of a finite locally free sheaf of modules on a scheme is finite
locally free.** This is `AlgebraicGeometry.ProperSmoothDeRham.isFiniteLocallyFree_exteriorPower`
at the chosen exterior algebra `SheafOfModules.algebras`, the one
`AlgebraicGeometry.Scheme.Modules.exteriorPower` is defined from. The one `haveI` restates the
hypothesis at `CategoryTheory.Sheaf.toRingCat`, the spelling of the structure sheaf of rings
the site-level development uses; it is definitionally the same sheaf of rings as
`AlgebraicGeometry.Scheme.ringCatSheaf` but does not match it at reducible transparency. -/
@[sga "6 X 6.1" "special case"]
public theorem isFiniteLocallyFree_exteriorPower_scheme {X : Scheme.{u}} (F : X.Modules)
    [hF : SheafOfModules.IsFiniteLocallyFree.{u, u, u} F] (n : ℕ) :
    SheafOfModules.IsFiniteLocallyFree.{u, u, u} (Scheme.Modules.exteriorPower F (n : ℤ)) :=
  have : SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (R := Sheaf.toRingCat (_root_.Opens.grothendieckTopology X) X.sheaf) F := hF
  isFiniteLocallyFree_exteriorPower
    (J := _root_.Opens.grothendieckTopology X) (Osharp := X.sheaf)
    (_root_.SheafOfModules.algebras _ F) n

end AlgebraicGeometry.ProperSmoothDeRham

end
