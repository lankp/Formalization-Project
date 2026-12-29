/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/BeilinsonCoherentCharacterization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleKGroup
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerInvertible
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerRank
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionMonoidal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Sheaf
public import Preliminaries.SheavesOfModules.SymmetricPullback.Iso
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistTensorPow
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleComparison
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.CohomologyOfSheaves.MayerVietorisAndLimits.InverseSystemsOnASpace
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TensorProduct

/-!
# Characterizing bounded coherent complexes on projective space over a field

Let `k` be a field, let `n ≥ 0` and let `K` be an object of `D_QCoh(𝒪_{ℙⁿ_k})`.  [Stacks, Tag
0FYB] states that the following are equivalent:

1. `K` is an object of `D^b_{Coh}(𝒪_{ℙⁿ_k})`;
2. `∑_{i ∈ ℤ} dim_k H^i(ℙⁿ_k, E ⊗^𝐋 K)` is finite for every perfect object `E` of `D(𝒪_{ℙⁿ_k})`;
3. `∑_{i ∈ ℤ} dim_k Ext^i_{ℙⁿ_k}(E, K)` is finite for every perfect object `E`;
4. `∑_{i ∈ ℤ} dim_k H^i(ℙⁿ_k, K ⊗^𝐋 𝒪(d))` is finite for `d = 0, 1, …, n`.

This file states the four conditions and proves the implication (2) ⟹ (4). The equivalence of
all four, for `K` in `D_QCoh(𝒪_{ℙⁿ_k})`, is
`DCAG.AlgebraicGeometry.BeilinsonCoherentCharacterization.tfae_isBoundedCoherent` in
`StacksFrontier/AlgebraicGeometry/Perfect/BeilinsonCoherentCharacterizationTFAE.lean`.

## Main definitions

* `HasFiniteTotalExt`: finiteness of the total dimension of `Ext^•` over the base field, for two
  objects of the derived category of modules on a scheme over `Spec k`.  Finiteness of the sum
  `∑_{i ∈ ℤ} dim_k Ext^i` is expressed without choosing bases: every `Ext^i` is a finite
  `k`-module and only finitely many of them are nonzero.

## Implementation notes

*Cohomology is `Ext` from the structure sheaf.*  `H^i(ℙⁿ_k, L)` is `Ext^i(𝒪_X[0], L)`, and
`𝒪_X[0]` is `DCAG.DerivedTensor.RingedSite.unitObject` at the ringed site of opens of `ℙⁿ_k`,
which is by definition the structure sheaf placed in cohomological degree zero.  The `k`-module
structure on `Ext` is `AlgebraicGeometry.modulesLinear`, the linear structure that the structure
morphism `ℙⁿ_k ⟶ Spec k` induces on the category of modules.

*The derived tensor product* is the canonical one of [Stacks, Tag 06YU],
`DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct`, read at the ringed site of
opens.  Its commutativity constraint at a pair of objects is
`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.braidingIso`, which is what turns
`𝒪(d) ⊗^𝐋 K` into `K ⊗^𝐋 𝒪(d)`; the source's condition (4) is written with the twist on the
right, and condition (2) quantifies over a perfect object on the left.

*Perfectness of the twist.*  Condition (2) is applied at `E = 𝒪(d)[0]`, so what (2) ⟹ (4)
needs of the twisting sheaf is exactly that it is perfect in degree zero.  That is assembled
here from three results: the twisting sheaf of `ℙⁿ_S` is invertible for every integer
`d` (`DCAG.AlgebraicGeometry.ProjTwistTensorPow.isInvertibleModule_twistOver`), an invertible
module on a scheme is finite locally free
(`AlgebraicGeometry.VectorBundleKZero.isFiniteLocallyFree_of_isInvertible`), and a finite
locally free module placed in degree zero is a perfect object
(`AlgebraicGeometry.isPerfect_singleFunctor_of_isFiniteLocallyFree`).  The two spellings of
invertibility of a sheaf of modules in this library are identified by
`DCAG.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible`.

*Which implications are proved here.*  Only (2) ⟹ (4); the remaining implications are proved
in `StacksFrontier/AlgebraicGeometry/Perfect/BeilinsonCoherentCharacterizationTFAE.lean`, see its
module documentation for the argument.

## References

* [Stacks Project, Tag 0FYB](https://stacks.math.columbia.edu/tag/0FYB)
* [Stacks Project, Tag 0FYA](https://stacks.math.columbia.edu/tag/0FYA)
* [Stacks Project, Tag 0BQU](https://stacks.math.columbia.edu/tag/0BQU)
* [Stacks Project, Tag 0FDC](https://stacks.math.columbia.edu/tag/0FDC)
* [Stacks Project, Tag 08DQ](https://stacks.math.columbia.edu/tag/08DQ)
* [Stacks Project, Tag 08E2](https://stacks.math.columbia.edu/tag/08E2)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.SpaceInverseSystems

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
`(ringedSiteOfSpace X).O`, and `ringedSiteOfSpace` is a plain `def`, so the discrimination key
of the goal is `RingedSite.O (ringedSiteOfSpace _)` while the library instances are keyed on
`X.sheaf`; search never tries them and diverges instead.  Raising the transparency of
`ringedSiteOfSpace` does not help, since the indexing is what has to change and `[reducible]`
cannot be set locally.  So the three are pinned by hand, exactly as
`DCAG.Cohomology.RingedSpaceCompact` pins them for the parallel
`AlgebraicGeometry.RingedSpace.ringedSite`.

`(ringedSiteOfSpace X).O` is `X.sheaf` — the field is projected from a constructor application,
so the two are the same term up to iota — and these are properties of that one sheaf of rings.
Nothing is identified with anything, and no statement below carries them as a hypothesis. -/

/-- `⊗_{O_X}` is additive in its first variable. -/
local instance opensSheafTensorAdditive (X : RingedSpace.{u, u}) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (ringedSiteOfSpace X).O).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_additive
    (J := _root_.Opens.grothendieckTopology X.carrier) X.sheaf

/-- `M ⊗_{O_X} -` is additive. -/
local instance opensSheafTensorObjAdditive (X : RingedSpace.{u, u})
    (M : SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSiteOfSpace X).O)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (ringedSiteOfSpace X).O).obj M).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive
    (J := _root_.Opens.grothendieckTopology X.carrier) X.sheaf M

/-- The total complex of the tensor double complex of two complexes of `O_X`-modules exists. -/
local instance opensHasMapBifunctorSheafTensor (X : RingedSpace.{u, u})
    (K L : CochainComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} (ringedSiteOfSpace X).O)) ℤ) :
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} (ringedSiteOfSpace X).O)
      (ComplexShape.up ℤ) :=
  DCAG.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor
    (J := _root_.Opens.grothendieckTopology X.carrier) X.sheaf K L

/-! ### Finite total `Ext` over the base field -/

/-- **Finiteness of `∑_{i ∈ ℤ} dim_k Ext^i(E, L)`** for two objects of the derived category of
modules on a scheme `X` over `Spec k`.

The sum is expressed without choosing bases: each `Ext^i(E, L)` is a finite `k`-module, and only
finitely many of them are nonzero.  The `k`-module structure is the one the structure morphism
`X ⟶ Spec k` induces, `AlgebraicGeometry.modulesLinear`. -/
def HasFiniteTotalExt (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k)))
    (E L : DerivedCategory X.left.Modules) : Prop :=
  letI : Linear k X.left.Modules := AlgebraicGeometry.modulesLinear k X
  (∀ i : ℤ, Module.Finite k (DerivedCategory.Ext E L i)) ∧
    {i : ℤ | ¬ Subsingleton (DerivedCategory.Ext E L i)}.Finite

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-! ### The four conditions of Tag 0FYB -/

section Conditions

variable (k) (n : ℕ)

/-- The ringed site of opens of `ℙⁿ_k`, the shape in which the derived tensor product of
[Stacks, Tag 06YU] and its commutativity constraint are available. -/
abbrev projSpaceSite : _root_.AlgebraicGeometry.RingedSite.{u, u, u} :=
  ringedSiteOfSpace (projectiveSpaceOverRing n (CommRingCat.of k)).toRingedSpace

/-- The canonical derived tensor product of [Stacks, Tag 06YU] on `D(𝒪_{ℙⁿ_k})`. -/
abbrev projDerivedTensor :
    DCAG.DerivedTensor.RingedSite.DerivedTensorProduct (projSpaceSite k n).O :=
  DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct (projSpaceSite k n).O

end Conditions

end DCAG.AlgebraicGeometry.BeilinsonCoherentCharacterization

end
