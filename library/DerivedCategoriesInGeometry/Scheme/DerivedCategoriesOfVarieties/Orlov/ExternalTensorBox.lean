/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/ExternalTensorBox.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.SingleKernel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.BoxTransform
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorSingleSecondFactor
public import SchemeTheory.ChowHomologyAndChernClasses.BivariantLemmas.VirtualNormalBundleBaseChange
public import SchemeTheory.ChowHomologyAndChernClasses.ChernClassDerived.TwistByInvertible
public import SchemeTheory.MorphismsOfSchemes.Differentials.ExternalTensorProduct
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeDescent.FlatFinitePresentation

/-!
# The external tensor product of modules is the derived external product

Let `X` and `Y` be schemes over `S` with flat projections `X ×_S Y ⟶ X` and `X ×_S Y ⟶ Y`, let
`ℰ` be an `𝒪_X`-module and `𝒢` a finite locally free `𝒪_Y`-module. Then the derived external
product of `ℰ[0]` and `𝒢[0]` is the external tensor product placed in degree zero:

`L pr_1^*ℰ[0] ⊗^𝐋 L pr_2^*𝒢[0] ≅ (pr_1^*ℰ ⊗ pr_2^*𝒢)[0] = (ℰ ⊠ 𝒢)[0]`.

The derived pullbacks are the termwise ones because the projections are flat, and the derived
tensor product with the flat module `pr_2^*𝒢` placed in degree zero is the termwise one because
`pr_2^*𝒢[0]` is K-flat. This identifies the terms `ℰᵢ ⊠ 𝒢ᵢ` of the resolution of the diagonal of
[Stacks, Section 0G07] with the objects `AlgebraicGeometry.derivedBox` that the computation of
the integral transform (`AlgebraicGeometry.boxTransformMap`) is stated for.

## Main definitions

* `AlgebraicGeometry.dpullSingleIsoOfIsFlat`: `L p^*(ℱ[0]) ≅ (p^*ℱ)[0]` for flat `p`.
* `AlgebraicGeometry.dtenSingleIsoOfIsFlat`: `A[0] ⊗^𝐋 L[0] ≅ (A ⊗ L)[0]` for flat `L`.

## References

* [Stacks Project, Section 0G07](https://stacks.math.columbia.edu/tag/0G07)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.DerivedTensor.RingedSite RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

/-- **The derived pullback along a flat morphism of a module in degree zero is the pullback in
degree zero**: `L p^*(ℱ[0]) ≅ (p^*ℱ)[0]`, naturally in `ℱ`. -/
def dpullSingleIsoOfIsFlat {V W : Scheme.{u}} (p : V ⟶ W)
    (hp : AlgebraicGeometry.IsFlat p.toLRSHom.toShHom) :
    DerivedCategory.singleFunctor W.Modules 0 ⋙ dpull p ≅
      Scheme.Modules.pullback p ⋙ DerivedCategory.singleFunctor V.Modules 0 :=
  Functor.isoWhiskerRight (DerivedCategory.singleFunctorIsoCompQh _ 0) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (HomotopyCategory.singleFunctor _ 0)
      (DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackComparisonIsoOfIsFlat _ hp) ≪≫
    DCAG.DerivedFunctor.mapSingleQhIso (modulePullback p.toLRSHom.toShHom) 0

/-- **The twist of a complex by a flat module is computed termwise**: `Q(P) ⊗^𝐋 L[0] ≅ Q(P ⊗ L)`
for a flat `L`, since `L[0]` is K-flat ([Stacks, Tag 06YQ]). This is `DCAG.Chow.derivedTwistQIso`
with the invertibility of `L` weakened to flatness, which is all its proof uses. -/
def derivedTwistQIsoOfIsFlat {W : Scheme.{u}} (P : CochainComplex W.Modules ℤ) (L : W.Modules)
    (hL : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := W.sheaf) L) :
    DCAG.Chow.derivedTwist (DerivedCategory.Q.obj P) L ≅
      DerivedCategory.Q.obj (DCAG.Chow.twistComplex P L) :=
  (canonicalDerivedTensorProduct W.sheaf).comparisonRight P (DCAG.Chow.singleZero L)
      (DCAG.SheafOfModules.KFlatResolution.kFlat_single_of_isFlat W.sheaf L hL 0) ≪≫
    DerivedCategory.Q.mapIso (CochainComplex.KFlatBifunctor.totalSingleIso
      (DCAG.SheafOfModules.Tensor.sheafTensor W.toRingedSpace.sheaf) P L)

/-- **The derived tensor product with a flat module in degree zero is the tensor product in
degree zero**: `A[0] ⊗^𝐋 L[0] ≅ (A ⊗ L)[0]` for a flat `L`. -/
def dtenSingleIsoOfIsFlat {W : Scheme.{u}} (A L : W.Modules)
    (hL : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := W.sheaf) L) :
    ((derivedTensorProductFunctor W.sheaf).obj
        ((DerivedCategory.singleFunctor W.Modules 0).obj A)).obj
        ((DerivedCategory.singleFunctor W.Modules 0).obj L) ≅
      (DerivedCategory.singleFunctor W.Modules 0).obj ((DCAG.Chow.twistFunctor L).obj A) :=
  ((derivedTensorProductFunctor W.sheaf).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ W.Modules 0).app A)).app _ ≪≫
    ((derivedTensorProductFunctor W.sheaf).obj _).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ W.Modules 0).app L) ≪≫
    derivedTwistQIsoOfIsFlat _ L hL ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
        (DCAG.Chow.twistFunctor L) (ComplexShape.up ℤ) 0).app A) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ W.Modules 0).app _).symm

end AlgebraicGeometry

end
