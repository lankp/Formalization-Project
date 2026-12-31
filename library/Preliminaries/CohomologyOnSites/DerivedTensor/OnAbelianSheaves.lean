/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/OnAbelianSheaves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExtensionByZeroTensor
public import Preliminaries.CohomologyOnSites.DerivedTensor.FlatnessAndRightExactness
public import Preliminaries.CohomologyOnSites.DerivedTensor.TensorSymmetry
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexComparison
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import Preliminaries.Injectives.DerivedCategory.ProductsAndCoproducts
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.ModulesOnSites.Sites.QuasiCompact.ModuleSections
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ZeroDifferentialCoproduct
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove
public import Preliminaries.MoreOnAlgebra.KFlat.FilteredColimitShifts
public import Preliminaries.MoreOnAlgebra.Perfect.Characterizing
public import Preliminaries.SitesAndSheaves.WeaklyContractible

/-!
# The derived tensor product of abelian sheaves

Let `J` be a Grothendieck topology on a small category `C`. This file builds the derived tensor
product over `ℤ`

`- ⊗^{L}_ℤ - : D(Ab(C, J)) ⥤ D(Ab(C, J)) ⥤ D(Ab(C, J))`

on the unbounded derived category of abelian sheaves, and proves the four properties a client
needs of it: it is a bifunctor, each partial functor is exact, tensoring on the right with a
fixed object commutes with countable direct sums, and the constant sheaf `ℤ` in degree zero is
a unit.

## Implementation notes

The construction is a transport, not a second development. The derived tensor product of
sheaves of modules on a ringed site is `DCAG.DerivedTensor.RingedSite` (Stacks 06YU), and an
abelian sheaf is the same thing as a sheaf of modules over the constant sheaf of rings `ℤ`: an
additive map of abelian sheaves is automatically `ℤ`-linear and an abelian sheaf carries a
unique action of the constant sheaf `ℤ`, which extends along the sheafification of the scalars.
That is `DCAG.Cohomology.full_toSheaf_of_constant_int` and
`DCAG.Cohomology.essSurj_toSheaf_of_constant_int`, used here at the sheaf of rings underlying
the constant sheaf of *commutative* rings `ℤ` — the ringed-site tensor product is built from a
`Sheaf J CommRingCat`, whereas those two lemmas take the sheaf of rings and the locally
bijective map of scalars as data. The bridge is `intRingSheafScalars`: whiskering the
sheafification unit of the constant presheaf with `forget₂ CommRingCat RingCat` changes neither
the underlying presheaf of sets nor therefore the local bijectivity, which is exactly what
`Presheaf.isLocallySurjective_iff_whisker_forget` and
`Presheaf.isLocallyInjective_forget_iff` say.

Only the *left* unit is supplied, `ℤ ⊗^{L}_ℤ K ≅ K`, since that is the one a Postnikov-system
client uses; the right unit is the same construction read through
`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.rightUnitIso`.

**What commuting with direct sums needs.** The two comparison isomorphisms of a
`DerivedTensorProduct` are natural in both variables, so for a K-flat right factor `L` the
functor `- ⊗^{L}_𝒪 Q(L)` is, after `DerivedCategory.Q`, the ordinary total tensor complex
`Tot(- ⊗_𝒪 L)`; that functor commutes with countable direct sums because `⊗_𝒪` does
(`DCAG.SheafOfModules.preservesColimitsCountable_sheafTensorObj`, which is Stacks 05NB) and
because both the double-complex construction and totalisation are computed degreewise
(`CochainComplex.KFlatBifunctor.preservesColimitsOfShape_mapBifunctorObj` and
`preservesColimitsOfShape_totalFunctor`). Passing back across `DerivedCategory.Q` is
`CategoryTheory.Limits.preservesColimitsOfShape_discrete_of_essSurj_comp`: a discrete diagram in
the derived category lifts objectwise to complexes, which is all the transfer needs. The
*variance* is the one point of friction: the existing machinery fixes the first tensor factor,
while `- ⊗^{L}_ℤ K` fixes the second, and the two are exchanged by the Koszul symmetry
`DCAG.SheafOfModules.Tensor.tensorComplexFlipIso` together with its naturality
`tensorComplexFlipIso_hom_naturality` — so no second copy of the colimit machinery in the
opposite variance is written.

**Universes.** Everything is at one universe `u`, with `C` small. This is inherited from the
ringed-site development, which pins all four universes of Stacks 06YU to a single `u` because
the existence of K-flat resolutions does; see the implementation notes of
`Preliminaries.CohomologyOnSites.DerivedTensor.OnARingedSite`. The derived category
is the standard model throughout, as it is for
`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.leftUnitIso`.

**Auxiliary declarations outside the file's own namespace.** Several statements the
construction needs are about objects that have nothing to do with abelian sheaves, and are
stated where they belong rather than being inlined:
`CategoryTheory.Limits.preservesColimitsOfShape_discrete_of_essSurj_comp`,
`HomologicalComplex.mapBifunctorMap_id_left`,
`DCAG.SheafOfModules.preservesColimitsCountable_sheafTensorObj` and the three declarations in
`DCAG.SheafOfModules.Tensor` about the total tensor complex.

**No tag.** Neither the equivalence nor the derived tensor product on abelian sheaves is
assigned a tag by the source at this point: Stacks 06YU is the ringed-site statement, which is
already registered in
`Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite`, and the
specialisation to the constant sheaf `ℤ` is infrastructure.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 05NB](https://stacks.math.columbia.edu/tag/05NB)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.SheafOfModules.Tensor

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The tensor product bifunctor `⊗_O` on sheaves of modules is additive. -/
local instance sheafTensorAdditiveLocal : (sheafTensor.{u, u, u, u, u} R).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_additive.{u, u, u, u, u} R

/-- Tensoring on the left with a fixed sheaf of modules `X` is an additive functor. -/
local instance sheafTensorObjAdditiveLocal (X : SheafOfModules.{u} (ringSheaf R)) :
    ((sheafTensor.{u, u, u, u, u} R).obj X).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u, u, u} R X

end DCAG.SheafOfModules.Tensor

end
