/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedHigherDirectImageComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCounit
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleLocalBijectivity
public import SchemeTheory.Descent.AssociatedModule.SmallEtalePushforwardRestriction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Quot.PolarizedFamiliesForget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartSchemeModuleComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAffinePushforwardQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedZariskiDirectImageAcyclicity
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedHigherDirectImageQuasicoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.SheafOfDifferentialsQuasicoherent
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicPreservesHomology
public import Preliminaries.DerivedCategories.DerivedFunctorOfAnAcyclicComplex
public import Preliminaries.MoreOnAlgebra.CompositeCollapse

/-!
# Higher direct images along a morphism of represented algebraic spaces

Let `g : T' ⟶ T` be a morphism of the big fppf site over `S` whose underlying morphism of schemes
`φ` is quasi-compact and separated, and let `𝓕` be a quasi-coherent `𝒪_{T'}`-module. Write `h_g`
for the morphism of algebraic spaces `yoneda.map g` and `𝓕^a` for the module on the small étale
site of `h_{T'}` associated with `𝓕`. This file proves

`R ᵏ (h_g)_* (𝓕^a) ≅ (R ᵏ φ_* 𝓕)^a`

for every `k`: Stacks 071N, read in the spaces formalism, for a separated morphism.

## The proof

Let `ε_* : Mod(𝒪_{h_T}) ⥤ Mod(𝒪_T)` be the direct image to the Zariski site
(`AlgebraicGeometry.Space.representedZariskiDirectImageSchemeModules`); it is right adjoint to
`(-)^a`, which is exact, so it preserves injectives. The two composites round the square

```
Mod(h_{T'}) --(h_g)_*--> Mod(h_T)
    | ε'_*                  | ε_*
Mod(T')     ----φ_*---->  Mod(T)
```

agree (`AlgebraicGeometry.Space.representedZariskiDirectImagePushforwardIso`). Their right derived
functors at `𝓕^a` are computed twice:

* along the bottom-left route, `𝓕^a` is `ε'_*`-acyclic (it is quasi-coherent) and `ε'_*` keeps
  injectives, so `R ᵏ (φ_* ∘ ε'_*)(𝓕^a) = R ᵏ φ_* (ε'_* 𝓕^a) = R ᵏ φ_* 𝓕`
  (`DCAG.RightDerivedComp.objIso`);
* along the top-right route, the direct image of an injective is `ε_*`-acyclic (Stacks 072Z) and
  so is every `R ᵠ (h_g)_* (𝓕^a)`, which is quasi-coherent by the separated case of Stacks 0720;
  so `R ᵏ (ε_* ∘ (h_g)_*)(𝓕^a) = ε_* R ᵏ (h_g)_* (𝓕^a)`
  (`DCAG.RightDerivedComp.objIsoOfAcyclicHigherImages`).

Hence `ε_* R ᵏ (h_g)_* (𝓕^a) ≅ R ᵏ φ_* 𝓕`, and a quasi-coherent module on `h_T` is the associated
module of its direct image to the Zariski site (Stacks 03DX).

## Implementation notes

**No `@[stacks 071N]` attribute.** The source's statement is for a quasi-compact and
quasi-separated `φ`; the quasi-coherence of `R ᵠ (h_g)_* (𝓕^a)` used above is proved in this
development only for a separated morphism (Stacks 0720 in that case), so this is the separated
case of the tag.

## References

* [Stacks Project, Tag 071N](https://stacks.math.columbia.edu/tag/071N)
* [Stacks Project, Tag 0720](https://stacks.math.columbia.edu/tag/0720)
* [Stacks Project, Tag 072Z](https://stacks.math.columbia.edu/tag/072Z)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- `(-)^a ⊣ ε_*` for a represented algebraic space: the associated module of Stacks 03DU (4),
transported to the small étale site of `h_U`, is left adjoint to the direct image to the Zariski
site of the scheme underlying `U`. -/
def representedAssociatedModuleZariskiAdjunction (U : BigFppfOver B S hS) :
    representedAssociatedModule B S hS U (isAlgebraicSpace_yoneda B S hS U) ⊣
      representedZariskiDirectImageSchemeModules B S hS U :=
  (_root_.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj U) U.left.property).comp
    (representedModuleEquivalence.{u, u} B S hS U).toAdjunction

/-- A quasi-coherent module on a represented algebraic space is the associated module of a
quasi-coherent module on the scheme (Stacks 03DX). -/
theorem exists_isQuasicoherent_iso_representedAssociatedModule_of_isQuasicoherentOnSite
    (U : BigFppfOver B S hS)
    (M : Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U))
    (hM : M.IsQuasicoherentOnSite) :
    ∃ G : ((BigFppfOver.toScheme B S hS).obj U).Modules, G.IsQuasicoherent ∧
      Nonempty ((representedAssociatedModule B S hS U (isAlgebraicSpace_yoneda B S hS U)).obj G ≅
        M) := by
  let Q := representedQuasicoherentSchemeEquivalence B S hS U
  let X : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (representedStructureRingSheaf B S hS U)).FullSubcategory := ⟨M, hM⟩
  exact ⟨(Q.inverse.obj X).obj, (Q.inverse.obj X).property,
    ⟨(ObjectProperty.ι _).mapIso (Q.counitIso.app X)⟩⟩

end AlgebraicGeometry.Space

end
