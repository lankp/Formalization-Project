/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/BaseChangeOfToposHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Preliminaries.CohomologyOnSites.DerivedPullback.CompositionOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPushforward.DerivedAdjunctionOfToposHom
public import Preliminaries.Tags.StacksAttribute

/-!
# The derived base change map of a commutative square of morphisms of ringed topoi

Let

```
                g'
  (Sh(C'), 𝒪_{C'}) --→ (Sh(C), 𝒪_C)
        |  f'                |  f
        v                    v
  (Sh(D'), 𝒪_{D'}) --→ (Sh(D), 𝒪_D)
                g
```

be a commutative diagram of ringed topoi and let `K` be an object of the unbounded derived
category `D(𝒪_C)`. There is a canonical base change map

`Lg^* Rf_* K ⟶ Rf'_* L(g')^* K`

in `D(𝒪_{D'})`. It is adjoint, under the derived adjunction `L(f')^* ⊣ Rf'_*`, to a map
`L(f')^* Lg^* Rf_* K ⟶ L(g')^* K`, and since `L(f')^* ∘ Lg^* = L(g')^* ∘ Lf^*` — both being the
derived pullback along the common composite of the square — that is the same as a map
`L(g')^* Lf^* Rf_* K ⟶ L(g')^* K`, which is taken to be `L(g')^*` of the derived counit
`Lf^* Rf_* K ⟶ K`.

The four arrows of the square are morphisms of ringed topoi in the two-field sense of Stacks
01D3, part (2) — a morphism of the underlying *topoi* together with a map of structure sheaves,
with no continuous functor between the underlying sites — and there is no hypothesis on them
beyond those which make the four categories of modules and their derived categories exist. The
twelve universes of the four ringed topoi are free and unrelated.

## Main definitions

* `derivedBaseChangeMap` is its component at an object of `D(𝒪_C)`, the derived base change
  map.

## References

* [Stacks Project, Tag 07A7](https://stacks.math.columbia.edu/tag/07A7)
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 07A5](https://stacks.math.columbia.edu/tag/07A5)
* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPushforward
open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom

namespace DCAG.Cohomology.DerivedBaseChangeOfToposHom

universe vC' uC' wC' vC uC wC vD' uD' wD' vD uD wD

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance]
  DCAG.Cohomology.DerivedPullbackOfToposHom.hasLeftDerivedFunctor_pullbackOnHomotopy

noncomputable section

section Congr

variable {X' : RingedTopos.{vC', uC', wC'}} {Y : RingedTopos.{vD, uD, wD}}
  [X'.J.HasSheafCompose (forget RingCat.{wC'})] [Y.J.HasSheafCompose (forget RingCat.{wD})]
  [X'.J.HasSheafCompose (forget₂ CommRingCat.{wC'} RingCat.{wC'})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{wD} RingCat.{wD})]
  [X'.J.HasSheafCompose (forget AddCommGrpCat.{wC'})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{wD})]
  [HasSheafify X'.J AddCommGrpCat.{wC'}] [X'.J.WEqualsLocallyBijective AddCommGrpCat.{wC'}]
  [HasSheafify Y.J AddCommGrpCat.{wD}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{wD}]
  [HasSheafify X'.J (Type wC')] [HasSheafify Y.J (Type wD)]

/-- Equal morphisms of ringed topoi have isomorphic derived pullbacks. -/
def derivedPullbackCongr {m₁ m₂ : RingedToposHom X' Y} (h : m₁ = m₂) :
    derivedPullback m₁ ≅ derivedPullback m₂ := by
  subst h
  exact Iso.refl _

end Congr

end

end DCAG.Cohomology.DerivedBaseChangeOfToposHom

end
