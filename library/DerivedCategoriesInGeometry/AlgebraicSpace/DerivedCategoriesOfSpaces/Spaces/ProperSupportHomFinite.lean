/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProperSupportHomFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ProperExtFiniteOverAffineObject
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSchemeTheoreticSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ModuleSupportProperDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardBaseScalars
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentModulePullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardCoherentProperSupport
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.ModulesOnSites.GlobalSmulFunctoriality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact

/-!
# Morphisms into a coherent module with proper support form a finite module

Let `V` be an object of the big fppf site of `S` whose scheme is affine and locally Noetherian,
let `f : X ⟶ V` be a morphism of algebraic spaces locally of finite type, and let `M`, `N` be
coherent `𝒪_X`-modules, the support of `N` being proper over `V` (Stacks 0CZD). Then
`Hom_{𝒪_X}(M, N)` is a finite `Γ(V, 𝒪_V)`-module, the functions on `V` acting through `f`.

This is the finiteness used for axiom [3] in Stacks 0CZW, where the source cites Stacks 08AR
(finiteness of the cohomology of coherent sheaves on proper algebraic spaces over a field). The
proof reduces to the proper case along the scheme-theoretic support. Let `i : Z ⟶ X` be the
scheme-theoretic support of `N` (Stacks 07U0) and `G` the coherent `𝒪_Z`-module with
`i_*G ≅ N` (Stacks 07UG). Then `Z` is proper over `V` (Stacks 0CZI), `i^*M` is coherent, and
`Hom_X(M, N) = Hom_X(M, i_*G) = Hom_Z(i^*M, G)`, which embeds into
`Hom_{D(𝒪_Z)}(i^*M, G)`. That group is finite by Stacks 0D0T over the affine object `V`
(`AlgebraicGeometry.Space.moduleFinite_hom_shift_of_isProper_toAffineObject`). Each
identification is `Γ(V, 𝒪_V)`-linear because `i_*` and hence its left adjoint `i^*` commute with
multiplication by the functions pulled back from `V`.

## Main results

* `AlgebraicGeometry.Space.modulePullback_map_globalSmul_pullbackToGlobalFunctions`: the inverse
  image of modules commutes with multiplication by pulled-back functions.

## References

* [Stacks Project, Tag 08AR](https://stacks.math.columbia.edu/tag/08AR)
* [Stacks Project, Tag 0D0T](https://stacks.math.columbia.edu/tag/0D0T)
* [Stacks Project, Tag 07U0](https://stacks.math.columbia.edu/tag/07U0)
* [Stacks Project, Tag 07UG](https://stacks.math.columbia.edu/tag/07UG)
* [Stacks Project, Tag 0CZI](https://stacks.math.columbia.edu/tag/0CZI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite DCAG.Cohomology.SiteModules

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **The inverse image of modules commutes with multiplication by pulled-back functions.** For
`f : X ⟶ Y`, `h : Y ⟶ T` with `T` an object of the site, an `𝒪_Y`-module `M` and a function `x`
on `T`, the inverse image of multiplication by `h^♯ x` on `M` is multiplication by
`(f ≫ h)^♯ x` on `f^*M`. This is the left adjoint form of
`AlgebraicGeometry.Space.modulePushforward_map_globalSmul_pullbackToGlobalFunctions`. -/
theorem modulePullback_map_globalSmul_pullbackToGlobalFunctions {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) {T : BigFppfOver B S hS} (h : Y ⟶ schemeSpace T)
    (M : Modules.{u, u} B S hS Y.1 Y.2) (x : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) :
    (modulePullback B S hS f).map
        (globalSmul
            ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
          (pullbackToGlobalFunctions B S hS Y T h x) M) =
      globalSmul ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
        (pullbackToGlobalFunctions B S hS X T (f ≫ h) x) ((modulePullback B S hS f).obj M) :=
  DCAG.SheafOfModules.map_globalSmul_of_adjunction (modulePullbackAdjunction B S hS f) _ _
    (fun N => modulePushforward_map_globalSmul_pullbackToGlobalFunctions B S hS f h N x) M

end AlgebraicGeometry.Space

end
