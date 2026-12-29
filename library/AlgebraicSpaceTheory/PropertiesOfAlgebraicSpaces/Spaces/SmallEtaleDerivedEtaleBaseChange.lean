/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedEtaleBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialSurjectivity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleEtaleBaseChangeHFace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardCompIsoSheafTransfer
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompUnit
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Sites.Sheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSetBaseChangeMate
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleBaseChangeComparison
public import Mathlib.CategoryTheory.Equivalence
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates

/-!
# Étale base change for the derived direct image on algebraic spaces

For a cartesian square of algebraic spaces
```
X' --g'--> X
|f'        |f
v          v
Y' --g---> Y
```
with `g` étale and representable (for instance the inclusion of an étale chart), the base change
map `g^* f_* ⟶ f'_* (g')^*` of modules, built from the étale adjunctions of Stacks 03LU, is
invertible: on underlying sheaves of sets it is the base change map of sheaves of sets, which is
Stacks 03LR, part (1).  Consequently the canonical base change map
`Lg^* Rf_* K ⟶ Rf'_* L(g')^* K` of the derived categories of the small étale ringed topoi is
invertible for every `K`, with no hypothesis on `f`.

## Main results

* `AlgebraicGeometry.Space.isIso_moduleBaseChangeMap_of_isEtale`
* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isEtale`
-/

@[expose] public noncomputable section

open CategoryTheory
open DCAG.Cohomology.DerivedPushforward (derivedPushforward)

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)

/-- **Étale base change for the derived direct image**: for a cartesian square of algebraic
spaces whose bottom arrow `g` is étale and representable, the canonical base change map
`Lg^* Rf_* K ⟶ Rf'_* L(g')^* K` is an isomorphism for every object `K` of `D(𝒪_X)`. -/
theorem isIso_smallEtaleDerivedBaseChangeMap_of_isEtale (sq : IsPullback g' f' f g)
    (hg : IsEtale B S hS g.hom) (_hrep : yoneda.relativelyRepresentable g.hom)
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w K) :=
  isIso_smallEtaleDerivedBaseChangeMap_of_isIso_underived B S hS f g f' g' sq.w hg
    (isEtale_of_isPullback B S hS f' g' g f sq.flip hg)
    (isIso_smallEtaleUnderivedBaseChangeMap_of_isIso B S hS f g f' g' sq.w
      (isIso_smallEtaleModuleBaseChangeMap_of_isIso_moduleBaseChangeMap B S hS f g f' g' sq.w
        (isIso_moduleBaseChangeMap_of_isEtale B S hS g' f' f g sq hg))) K

end AlgebraicGeometry.Space

end
