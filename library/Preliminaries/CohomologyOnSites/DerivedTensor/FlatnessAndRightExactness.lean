/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/FlatnessAndRightExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPreservesColimits
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.TensorSymmetry
public import Preliminaries.ModulesOnSites.Flat
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Limits.ExactFunctor
import Preliminaries.Tags.StacksAttribute

/-! # Flatness and right exactness of the tensor product of modules on a ringed site

The tensor product `DCAG.SheafOfModules.Tensor.sheafTensor` of sheaves of modules preserves colimits
in each variable, and `- ⊗ X` is exact if and only if `X` is flat. By the symmetry of the tensor
product both statements hold in either order of the factors.

## Main results

* `DCAG.SheafOfModules.exactFunctor_sheafTensorFlip_of_isFlat` and its converse
  `isFlat_of_exactFunctor_sheafTensorFlip`: flatness read off the flipped `sheafTensor`.
* `DCAG.SheafOfModules.preservesColimits_sheafTensorObj` and `preservesColimits_sheafTensorFlipObj`:
  the tensor product preserves colimits in each variable; `preservesFiniteColimits_sheafTensorObj`
  and `preservesFiniteColimits_sheafTensorFlipObj`: it is right exact.
* `DCAG.SheafOfModules.exact_sheafTensorObj_of_isFlat`: tensoring on the left with a flat
  sheaf of modules is exact.

## References

* [Stacks Project, Tag 03ER](https://stacks.math.columbia.edu/tag/03ER)
* [Stacks Project, Tag 05NB](https://stacks.math.columbia.edu/tag/05NB)
* [Stacks Project, Tag 06Y9](https://stacks.math.columbia.edu/tag/06Y9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w})
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

-- The sections universe `w` is independent of the site universes, so Mathlib's
-- size-restricted instances do not supply the sheaf-condition composition used by `IsFlat`.
attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

/-- Tensoring on the left with a fixed sheaf of modules preserves all colimits ([Stacks, Tag 05NB]).
-/
lemma preservesColimits_sheafTensorObj
    (X : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    PreservesColimitsOfSize.{w, w} ((Tensor.sheafTensor.{u, v, w, w, w} R).obj X) :=
  TensorColimits.tensorLeft_preservesColimits J R X

/-- Tensoring on the right with a fixed sheaf of modules preserves all colimits, by the
symmetry of the tensor product. -/
@[ega "0 4.1.5" "partial, tensor product"]
lemma preservesColimits_sheafTensorFlipObj
    (X : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    PreservesColimitsOfSize.{w, w}
      ((Tensor.sheafTensor.{u, v, w, w, w} R).flip.obj X) := by
  have := preservesColimits_sheafTensorObj R X
  exact preservesColimits_of_natIso ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding R).app X)

/-- Tensoring on the left with a fixed sheaf of modules is right exact, since it preserves all
colimits. -/
lemma preservesFiniteColimits_sheafTensorObj
    (X : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    PreservesFiniteColimits ((Tensor.sheafTensor.{u, v, w, w, w} R).obj X) :=
  let := preservesColimits_sheafTensorObj R X
  PreservesColimitsOfSize.preservesFiniteColimits _

/-- Tensoring on the right with a fixed sheaf of modules is right exact, since it preserves all
colimits. -/
@[ega "0 4.1.5" "partial"]
lemma preservesFiniteColimits_sheafTensorFlipObj
    (X : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    PreservesFiniteColimits ((Tensor.sheafTensor.{u, v, w, w, w} R).flip.obj X) :=
  let := preservesColimits_sheafTensorFlipObj R X
  PreservesColimitsOfSize.preservesFiniteColimits _

section Bridge

attribute [local implicit_reducible] DCAG.SheafOfModules.Tensor.sheafTensor
  PresheafOfModules.tensorBifunctor
    AlgebraicGeometry.SheafOfModules.PresheafOfModules.tensorObj
  AlgebraicGeometry.SheafOfModules.PresheafOfModules.tensorMap

/-- If a sheaf of modules `M` is flat, then the functor `- ⊗ M`, given by the tensor bifunctor
`DCAG.SheafOfModules.Tensor.sheafTensor`, is exact. -/
lemma exactFunctor_sheafTensorFlip_of_isFlat
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R))
    (h : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := R) M) :
    exactFunctor _ _ ((Tensor.sheafTensor.{u, v, w, w, w} R).flip.obj M) := h

/-- The converse reading of `exactFunctor_sheafTensorFlip_of_isFlat`. -/
lemma isFlat_of_exactFunctor_sheafTensorFlip
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R))
    (h : exactFunctor _ _ ((Tensor.sheafTensor.{u, v, w, w, w} R).flip.obj M)) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := R) M := h

end Bridge

/-- Tensoring on the left with a flat sheaf of modules is an exact functor: flatness is
exactness of tensoring on the right, and the two orders agree. -/
lemma exact_sheafTensorObj_of_isFlat
    {M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)}
    (hM : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := R) M) :
    exactFunctor _ _ ((Tensor.sheafTensor.{u, v, w, w, w} R).obj M) :=
  (exactFunctor _ _).prop_of_iso ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding R).app M).symm
    (exactFunctor_sheafTensorFlip_of_isFlat R M hM)

end DCAG.SheafOfModules

end
