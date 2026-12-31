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
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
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
So three instances for
the tensor product of `𝒪_X`-modules are stated here for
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

/-! ### The standing hypotheses of the derived tensor product, at a site of opens

The tensor product of `O_X`-modules is additive in each variable and the degreewise tensor
products of two complexes of `O_X`-modules have total complexes.  These are the standing
hypotheses of the derived tensor product of [Stacks, Tag 06YU]:
`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct` cannot be stated without them, so they
are needed to state conditions (2) and (4) below at all.

They are theorems rather than hypotheses here.  `DCAG.SheafOfModules.Tensor.sheafTensor` is
additive in each variable over any site with the sheafification hypotheses
(`DCAG.SheafOfModules.Tensor.sheafTensor_additive` and its companions), and the site of opens
of a ringed space has them.  What is missing is only that instance search does not reach those
theorems at the spelling in which the goals arise here: the ring sheaf is
`(AlgebraicGeometry.RingedSpace.toRingedSite X).O`, and
`AlgebraicGeometry.RingedSpace.toRingedSite` is a plain `def`, so the discrimination key of the
goal is `RingedSite.O (AlgebraicGeometry.RingedSpace.toRingedSite _)` while the library instances
are keyed on `X.sheaf`; search never tries them and diverges instead.  Raising the transparency of
`AlgebraicGeometry.RingedSpace.toRingedSite` does not help, since the indexing is what has to
change and `[reducible]` cannot be set locally.  So the three are pinned by hand, exactly as
`DCAG.Cohomology.RingedSpaceCompact` pins them for the parallel
`AlgebraicGeometry.RingedSpace.toRingedSite`.

`(AlgebraicGeometry.RingedSpace.toRingedSite X).O` is `X.sheaf` — the field is projected from a
constructor application, so the two are the same term up to iota — and these are properties of that
one sheaf of rings. Nothing is identified with anything, and no statement below carries them as a
hypothesis. -/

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
