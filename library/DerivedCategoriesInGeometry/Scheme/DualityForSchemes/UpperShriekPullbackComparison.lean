/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekPullbackComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.PullbackComparisonStructureSheaf
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Basic

/-!
# The comparison map from the derived pullback to the upper shriek functor

Let `S` be a scheme and let `f : X ⟶ Y` be a morphism of `AlgebraicGeometry.FTS S`, the category
of schemes separated and of finite type over `S` of [Stacks, Tag 0F42]. Let `j` be a
compactification of `X` over `Y`, with ambient scheme `X̄ = j.space`, open immersion
`j.immersion : X ⟶ X̄` and proper structure morphism `f̄ = j.toBase : X̄ ⟶ Y`, and let
`ā = DCAG.Duality.twistedInverseImage` be the right adjoint of `Rf̄_*`, so that
`f^! = j^* ∘ ā` is `DCAG.Duality.schemeShriek`. [Stacks, Tag 0B6T] (Lemma 48.16.5) constructs
maps

  `μ_{f,K} : Lf^*K ⊗ᴸ_{𝒪_X} f^!𝒪_Y ⟶ f^!K`,

functorial in `K`, by restricting to `X` the comparison map of Equation 48.8.0.1,

  `Lf̄^*K ⊗ᴸ_{𝒪_X̄} ā(𝒪_Y) ⟶ ā(K)`,

of [Stacks, Tag 0A9S]. This file performs that construction: `μ_{f,K}` is `Lj^*` applied to
Equation 48.8.0.1, read on the source through `Lf^* ≅ Lf̄^* ⋙ Lj^*` and the monoidality of `Lj^*`.

## Main definitions

All in the namespace `DCAG.Duality`.

* `upperShriekCompareWithPullback` — **[Stacks, Tag 0B6T]**, the map `μ_{f,K}`.

## Main results

* `upperShriek_map` — `f^!` acts on morphisms as `Lj^*` of `ā`, by definition of the composite.

## Implementation notes

*What the construction is.* The three factors of `μ_{f,K}` are the three steps of the source's
one-line construction. Tensoring the inverse of
`quasiCoherentDerivedPullbackCompactificationIso` with the identity of `f^!𝒪_Y` rewrites the
source `Lf^*K ⊗ᴸ f^!𝒪_Y` as `Lj^*(Lf̄^*K) ⊗ᴸ Lj^*(ā𝒪_Y)`; the inverse of the monoidality
isomorphism of `Lj^*` turns that into `Lj^*(Lf̄^*K ⊗ᴸ ā𝒪_Y)`; and `Lj^*` applied to Equation
48.8.0.1 for `f̄` lands in `Lj^*(āK)`, which is `f^!K` by definition of
`DCAG.Duality.schemeShriek`. Nothing is chosen from an existence statement: every factor is a
named morphism of this repository.

*The parameters.* Besides the compactification `j`, whose existence is [Stacks, Tag 0F41], they
are the parameters of `DCAG.Duality.twistedInverseImageCompareWithPullback`
([Stacks, Tag 0A9S]): the comparison `αBar` of [Stacks, Tag 079U] for `f̄` and the invertibility
`hproj` of the projection formula of [Stacks, Tag 0B53], which is what Equation 48.8.0.1 is built
from, and the right unitor `ρ` of the derived tensor product, which this repository's derived
tensor product does not carry. The quasi-coherence inputs of [Stacks, Tag 08D5] and
[Stacks, Tag 08DW] for the four functors `Rf̄_*`, `Lj^*`, `Lf̄^*`, `Lf^*` and the right adjoint of
[Stacks, Tag 0A9E] are theorems and are not carried.

*Why `αImm` is an isomorphism and `αBar` a morphism.* Both are the comparison of
[Stacks, Tag 079U], for `j.immersion` and for `f̄`. Tag 079U asserts that it is an isomorphism,
and the construction of `μ_{f,K}` uses it in the direction `Lj^*A ⊗ᴸ Lj^*B ⟶ Lj^*(A ⊗ᴸ B)`, so
for `j.immersion` it enters as the isomorphism the tag provides. Equation 48.8.0.1 uses it only in
the forward direction, so for `f̄` the morphism form of
`DCAG.Duality.compareWithPullbackTensor` is what is needed. The library proves Tag 079U at
`CategoryTheory.HasDerivedCategory.standard`
(`DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso`), while `f^!` lives at the
locally small model `AlgebraicGeometry.Scheme.Modules.hasDerivedCategory`, and
`HasDerivedCategory` carries the localization as data, so the two statements do not transport.

*What is not here.* The source's lemma has a second half: for a second morphism `g : Y ⟶ Z` a
pentagon relating `μ_f`, `μ_g` and `μ_{g ∘ f}` commutes. It is stated through the isomorphism
`(g ∘ f)^! ≅ f^! ∘ g^!` of [Stacks, Tag 0ATX], which this repository does not have, so the
pentagon cannot be written down here. Likewise the source's verification that `μ_{f,K}` does not
depend on the compactification is a statement about the canonical isomorphisms of
[Stacks, Tag 0AA0], also absent; as with `DCAG.Duality.schemeShriek` itself, the compactification
is an argument and the source's independence argument is what would let one suppress it.

## References

* [Stacks Project, Tag 0B6T](https://stacks.math.columbia.edu/tag/0B6T)
* [Stacks Project, Tag 0A9S](https://stacks.math.columbia.edu/tag/0A9S)
* [Stacks Project, Tag 0A9Y](https://stacks.math.columbia.edu/tag/0A9Y)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
* [Stacks Project, Tag 0F41](https://stacks.math.columbia.edu/tag/0F41)
* [Stacks Project, Tag 0F42](https://stacks.math.columbia.edu/tag/0F42)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Duality.DerivedPushforward

universe u

namespace DCAG.Duality

/-! ### The comparison map of Equation 48.8.0.1 restricted to `X` -/

variable {S : Scheme.{u}} {X Y : AlgebraicGeometry.FTS S} (f : X ⟶ Y)
  (j : AlgebraicGeometry.CompactificationOf (Over.mk f.left))

variable [CompactSpace S] [QuasiSeparatedSpace S]
  (αBar : quasiCoherentDerivedTensorSwap Y.left ⋙
      quasiCoherentDerivedPullback' j.toBase ⟶
    (quasiCoherentDerivedPullback' j.toBase).prod
        (quasiCoherentDerivedPullback' j.toBase) ⋙
      quasiCoherentDerivedTensorSwap j.space)
  (αImm : quasiCoherentDerivedTensorSwap j.space ⋙
      quasiCoherentDerivedPullback' j.immersion ≅
    (quasiCoherentDerivedPullback' j.immersion).prod
        (quasiCoherentDerivedPullback' j.immersion) ⋙
      quasiCoherentDerivedTensorSwap X.left)
  [hproj : ∀ (E : quasiCoherentDerivedCategory j.space)
      (K : quasiCoherentDerivedCategory Y.left),
    IsIso (projectionFormulaMap j.toBase
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j.toBase) αBar E K)]
  (ρ : (quasiCoherentDerivedTensor Y.left).flip.obj (derivedStructureSheaf Y.left) ≅ 𝟭 _)

include hproj

omit hproj in
/-- `f^!` acts on a morphism as `Lj^*` applied to the action of `ā`, by definition of the
composite `f^! = j^* ∘ ā`. -/
public theorem upperShriek_map {K K' : quasiCoherentDerivedCategory Y.left} (h : K ⟶ K') :
    (schemeShriek f j).map h =
      (quasiCoherentDerivedPullback' j.immersion).map
        ((twistedInverseImage j.toBase
          (isQuasicoherent_homology_derivedPushforward_of_qcqs j.toBase)).map h) :=
  rfl

end DCAG.Duality

end
