/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentIntersectionPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSubquotientNoetherian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InjectiveQuasicoherentPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import Preliminaries.ModulesOnSites.Spaces.SmallEtaleFlatTopos

/-!
# The intersection of a quasi-coherent module with the direct image of a coherent submodule

Let `f : Y ⟶ X` be a morphism of algebraic spaces over a scheme `S`, let `F` be a
quasi-coherent `𝒪_X`-module, let `G` be a quasi-coherent `𝒪_Y`-module and let
`φ : G ⟶ f^*F` be a map of `𝒪_Y`-modules.  The module `F ∩ f_*G` is the fibre product of

```
                F ⟶ f_*f^*F ⟵ f_*G
```

whose left arrow is the unit of the adjunction `f^* ⊣ f_*` and whose right arrow is the direct
image of `φ`.  **Stacks 0GPR** asserts that `F ∩ f_*G` is a coherent `𝒪_X`-module when `φ` is
injective, `f` is quasi-compact, quasi-separated, flat and surjective, `X` and `Y` are locally
Noetherian, and `G` is coherent.

The module is constructed here, its inclusion into `F` is a monomorphism — so `F ∩ f_*G`
really is a submodule of `F` — and, for `f` flat and `φ` injective, its inverse image
`f^*(F ∩ f_*G)` is a submodule of `G`.  Stacks 0GPR itself is
`AlgebraicGeometry.Space.isCoherent_intersectionPushforward`, in
`StacksFrontier/AlgebraicGeometry/Spaces/CoherentIntersectionPushforwardCoherence.lean`.

## Main definitions

* `AlgebraicGeometry.Space.pullbackPushforwardUnit` is the unit `F ⟶ f_*f^*F` of the adjunction
  of Stacks 03LU at a module `F`, the left arrow of the diagram above.
* `AlgebraicGeometry.Space.intersectionPushforward` is `F ∩ f_*G`, the fibre product of that
  diagram, with `AlgebraicGeometry.Space.intersectionPushforwardι` its projection to `F` and
  `AlgebraicGeometry.Space.intersectionPushforwardπ` its projection to `f_*G`.
* `AlgebraicGeometry.Space.intersectionPushforwardAdj` is the morphism `f^*(F ∩ f_*G) ⟶ G`
  adjoint to the projection to `f_*G`.

## Main results

* `AlgebraicGeometry.Space.mono_modulePushforward_map`: the direct image of a monomorphism of
  `𝒪_Y`-modules is a monomorphism, the direct image being a right adjoint.

## Implementation notes

### The quasi-coherence step

A fibre product in an abelian category is the kernel of the map `F ⊞ f_*G ⟶ f_*f^*F` induced by
the two arrows of the diagram with one of them negated, which is Mathlib's
`CategoryTheory.Abelian.PullbackToBiproductIsKernel.isLimitPullbackToBiproduct`.  Being
cartesian on affine charts is stable under kernels
(`AlgebraicGeometry.Space.isCartesianOnAffineCharts_of_isLimit`) and quasi-coherence is stable
under binary biproducts (`SheafOfModules.isQuasicoherentOnSite_biprod`), so quasi-coherence of
the three corners gives quasi-coherence of the fibre product through Descent,
Proposition 03DX(2) in both directions.

### `f^*(F ∩ f_*G)` inside `G`

The source shows that `f^*F ∩ f^*f_*G` lies in the image of `G` by flat base change to
`Y ×_X Y` and a section of the first projection.  The same conclusion is formal here: the
morphism `ψ : f^*(F ∩ f_*G) ⟶ G` adjoint to the projection `F ∩ f_*G ⟶ f_*G` satisfies
`ψ ≫ φ = f^*ι`, because both sides are adjoint to the common composite `F ∩ f_*G ⟶ f_*f^*F` of
the defining square, and `f^*ι` is injective for `f` flat.

### Universes

The module universe is the universe `u` of the schemes throughout.  That is forced twice over:
the direct image and the inverse image of `𝒪`-modules along a morphism of algebraic spaces exist
only at that universe, and it is the universe in which the category of `𝒪_X`-modules is abelian,
hence has the fibre product.

## References

* [Stacks Project, Tag 0GPR](https://stacks.math.columbia.edu/tag/0GPR)
* [Stacks Project, Tag 07UA](https://stacks.math.columbia.edu/tag/07UA)
* [Stacks Project, Tag 07UB](https://stacks.math.columbia.edu/tag/07UB)
* [Stacks Project, Tag 07UD](https://stacks.math.columbia.edu/tag/07UD)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 060U](https://stacks.math.columbia.edu/tag/060U)
* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The direct image of a monomorphism of `𝒪_Y`-modules along a morphism of algebraic spaces is
a monomorphism: the direct image is a right adjoint, by the adjunction of Stacks 03LU, and a
right adjoint preserves monomorphisms. -/
theorem mono_modulePushforward_map (f : Y ⟶ X) {G G' : Modules.{u, u} B S hS Y.1 Y.2}
    (φ : G ⟶ G') (hφ : Mono φ) : Mono ((modulePushforward B S hS f).map φ) :=
  have := hφ
  have : (modulePushforward B S hS f).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_adjunction (modulePullbackAdjunction B S hS f)
  inferInstance

end AlgebraicGeometry.Space

end
