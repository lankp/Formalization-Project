/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/BeilinsonCoherentCharacterization.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleComparison
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.MayerVietorisAndLimits.BasisOfOpens
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.FiniteFreeRepresentation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.LocalApproximation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DifferentialGradedSheaves.DeRham.Complex.ExteriorAlgebraComparison
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.HomogeneousProdLeft
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerInvertible
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorAlgebraPullbackIso
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerRank
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExteriorSymmetricConstruction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TwistSectionRing
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import Preliminaries.SheavesOfModules.SymmetricPullback.Iso
public import Preliminaries.SheavesOnSpaces.SymmetricPullback.Transpose
public import Preliminaries.SitesAndSheaves.LocallyBijective
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistTensorPow
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# Finiteness of `Ext` over a field, and the derived tensor product on projective space

Two notions for the characterization of the bounded coherent complexes on projective space over a
field `k` [Stacks, Tag 0FYB].

## Main definitions

* `DCAG.AlgebraicGeometry.BeilinsonCoherentCharacterization.HasFiniteTotalExt`:
  `∑ dim_k Ext^i(E, L)` is finite.
* `DCAG.AlgebraicGeometry.BeilinsonCoherentCharacterization.projSpaceSite`: the ringed site of
  opens of `ℙⁿ_k`.
* `DCAG.AlgebraicGeometry.BeilinsonCoherentCharacterization.projDerivedTensor`: the derived tensor
  product on `D(𝒪_{ℙⁿ_k})`.

## Implementation notes

Instance search does not see that `(AlgebraicGeometry.RingedSpace.toRingedSite X).O` is `X.sheaf`.
So three instances for the tensor product of `𝒪_X`-modules are stated here for
`AlgebraicGeometry.RingedSpace.toRingedSite X`.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FYB](https://stacks.math.columbia.edu/tag/0FYB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace DCAG.AlgebraicGeometry.BeilinsonCoherentCharacterization

universe u

attribute [local instance] HasDerivedCategory.standard

/-! ### The tensor product of sheaves of modules at the site of opens

The tensor product of `𝒪_X`-modules is additive in each variable, and the terms of the tensor
product of two complexes of `𝒪_X`-modules exist. The derived tensor product
`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct` needs both. -/

/-- The tensor product of `𝒪_X`-modules is additive in the first variable. -/
local instance opensSheafTensorAdditive (X : RingedSpace.{u, u}) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (AlgebraicGeometry.RingedSpace.toRingedSite X).O).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_additive
    (J := _root_.Opens.grothendieckTopology X.carrier) X.sheaf

/-- The functor `M ⊗ -` on `𝒪_X`-modules is additive. -/
local instance opensSheafTensorObjAdditive (X : RingedSpace.{u, u})
    (M : SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.RingedSpace.toRingedSite X).O)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (AlgebraicGeometry.RingedSpace.toRingedSite X).O).obj M).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive
    (J := _root_.Opens.grothendieckTopology X.carrier) X.sheaf M

/-- The tensor product of two complexes of `𝒪_X`-modules exists. -/
local instance opensHasMapBifunctorSheafTensor (X : RingedSpace.{u, u})
    (K L : CochainComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u}
        (AlgebraicGeometry.RingedSpace.toRingedSite X).O)) ℤ) :
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        (AlgebraicGeometry.RingedSpace.toRingedSite X).O)
      (ComplexShape.up ℤ) :=
  DCAG.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor
    (J := _root_.Opens.grothendieckTopology X.carrier) X.sheaf K L

/-! ### Finite total `Ext` over the base field -/

/-- For two objects of the derived category of a scheme over `Spec k`, the sum `∑ dim_k Ext^i(E, L)`
is finite: each `Ext^i(E, L)` is a finite `k`-module, and only finitely many are nonzero. -/
def HasFiniteTotalExt (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k)))
    (E L : DerivedCategory X.left.Modules) : Prop :=
  letI : Linear k X.left.Modules := AlgebraicGeometry.modulesLinear k X
  (∀ i : ℤ, Module.Finite k (DerivedCategory.Ext E L i)) ∧
    {i : ℤ | ¬ Subsingleton (DerivedCategory.Ext E L i)}.Finite

/-! ### The derived tensor product on projective space -/

variable (k : Type u) [Field k] (n : ℕ)

/-- The ringed site of opens of `ℙⁿ_k`. An abbreviation, so that the lemmas on
`AlgebraicGeometry.RingedSpace.toRingedSite`
apply. -/
abbrev projSpaceSite : _root_.AlgebraicGeometry.RingedSite.{u, u, u} :=
  AlgebraicGeometry.RingedSpace.toRingedSite
    (projectiveSpaceOverRing n (CommRingCat.of k)).toRingedSpace

/-- The derived tensor product on `D(𝒪_{ℙⁿ_k})` [Stacks, Tag 06YU]. An abbreviation, so that the
lemmas on ringed sites apply. -/
abbrev projDerivedTensor :
    DCAG.DerivedTensor.RingedSite.DerivedTensorProduct (projSpaceSite k n).O :=
  DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct (projSpaceSite k n).O

end DCAG.AlgebraicGeometry.BeilinsonCoherentCharacterization
