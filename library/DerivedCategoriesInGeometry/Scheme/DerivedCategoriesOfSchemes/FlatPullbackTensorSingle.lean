/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/FlatPullbackTensorSingle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PullbackPushforwardTensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedTensor
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensorDegrees

/-!
# Derived pullback and derived tensor product of single modules

Let `f : X ⟶ S` be a morphism of schemes along which inverse image of modules is exact (that
is, `f` is flat), let `H` be an `𝒪_S`-module and let `L` be a flat `𝒪_X`-module. Then

`Lf^*(H[0]) ⊗ᴸ_{𝒪_X} L[n] ≅ (f^*H ⊗_{𝒪_X} L)[n]`

in `D(𝒪_X)` (for `f` flat the exactness hypothesis is
`AlgebraicGeometry.preservesFiniteLimits_modulesPullback_of_flat f`). A flat module placed in a
single degree is K-flat ([Stacks, Tag 06YQ]), so the derived tensor product with it is computed by
the total tensor complex ([Stacks, Tag 06YU]).

## Main results

* `DCAG.Duality.derivedTensorSingleSingleIsoOfFlat`: `M[0] ⊗ᴸ L[n] ≅ (M ⊗ L)[n]` for `L` flat.

## References

* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

/-- **The total tensor complex of two single complexes is a single complex**:
`Tot(M[0] ⊗_O L[n]) ≅ (M ⊗_O L)[n]` on a ringed site. -/
def tensorComplexSingleSingleIso {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{u}) {_ : HasWeakSheafify J AddCommGrpCat.{u}}
    {_ : J.WEqualsLocallyBijective AddCommGrpCat.{u}}
    {_ : (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).Additive}
    {_ : ∀ X, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).obj X).Additive}
    {_ : ∀ (K₁ K₂ : HomologicalComplex (SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf R))
        (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ (DCAG.SheafOfModules.Tensor.sheafTensor R) (ComplexShape.up ℤ)}
    (M L : SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf R)) (n : ℤ) :
    ((DCAG.SheafOfModules.Tensor.tensorComplex R).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj L) ≅
      (HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).obj M).obj L) :=
  HomologicalComplex.mapBifunctorSingleSingleIso
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R) M L 0 n ≪≫
    eqToIso (by rw [zero_add])

/-- **A module in degree zero tensored with a flat module in degree `n`**:
`M[0] ⊗ᴸ_{𝒪_X} L[n] ≅ (M ⊗_{𝒪_X} L)[n]` for a flat `𝒪_X`-module `L`. -/
def derivedTensorSingleSingleIsoOfFlat {X : Scheme.{u}} (M L : X.Modules)
    (hL : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.toRingedSpace.sheaf) L)
    (n : ℤ) :
    ((derivedTensor X).obj ((DerivedCategory.singleFunctor X.Modules 0).obj M)).obj
        ((DerivedCategory.singleFunctor X.Modules n).obj L) ≅
      (DerivedCategory.singleFunctor X.Modules n).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.toRingedSpace.sheaf).obj
          M).obj L) :=
  ((derivedTensor X).mapIso ((DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app M)).app _ ≪≫
    ((derivedTensor X).obj _).mapIso ((DerivedCategory.singleFunctorIsoCompQ X.Modules n).app L) ≪≫
    (DCAG.Cohomology.TorAmplitude.derTensor X.toRingedSpace).comparisonRight _ _
      (DCAG.SheafOfModules.KFlatResolution.kFlat_single_of_isFlat _ L hL n) ≪≫
    DerivedCategory.Q.mapIso (tensorComplexSingleSingleIso _ M L n) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ X.Modules n).app _).symm

end DCAG.Duality

end
