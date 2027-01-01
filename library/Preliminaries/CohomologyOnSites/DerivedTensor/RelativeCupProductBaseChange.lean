/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/RelativeCupProductBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.ProjectionFormula
public import Preliminaries.CohomologyOnSites.DerivedTensor.RelativeCupProductCoherence
import Preliminaries.Tags.StacksAttribute

/-!
# Compatibility of the relative cup product with a base change square

Consider a commutative square of ringed topoi

```
                g'
  (Sh(C'), 𝒪_{C'}) --→ (Sh(C), 𝒪_C)
        |  f'                |  f
        v                    v
  (Sh(D'), 𝒪_{D'}) --→ (Sh(D), 𝒪_D)
                g
```

and objects `K`, `L` of `D(𝒪_C)`. The relative cup product `Rf_*K ⊗^L Rf_*L ⟶ Rf_*(K ⊗^L L)` is
compatible with the square: the diagram

```
Lg^*(Rf_*K ⊗^L Rf_*L) --------------→ Lg^*(Rf_*(K ⊗^L L))
            |                                 |
            v                                 v
Lg^*Rf_*K ⊗^L Lg^*Rf_*L               R(f')_*L(g')^*(K ⊗^L L)
            |                                 |
            v                                 v
R(f')_*L(g')^*K ⊗^L R(f')_*L(g')^*L --→ R(f')_*(L(g')^*K ⊗^L L(g')^*L)
```

commutes. Its vertical maps are the comparisons of a derived pullback with the derived tensor
product and the base change maps `Lg^*Rf_* ⟶ R(f')_*L(g')^*`. This file proves the statement for a
square of adjoint functors with bifunctors at its corners.

## Main results

* `adjunctionCupProduct_baseChange_square`: the statement.

## Implementation notes

The composites `L(f')^* ∘ Lg^*` and `L(g')^* ∘ Lf^*` are isomorphic, not equal. The hypothesis
`DCAG.AffineProjectionFormula.TensorComparisonCompatible` says that the four comparisons with the
tensor products are compatible with this isomorphism.

## References

* [Stacks Project, Tag 0H9A](https://stacks.math.columbia.edu/tag/0H9A)
* [Stacks Project, Tag 0B6C](https://stacks.math.columbia.edu/tag/0B6C)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 07A7](https://stacks.math.columbia.edu/tag/07A7)
* [Stacks Project, Tag 0E48](https://stacks.math.columbia.edu/tag/0E48)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AffineProjectionFormula
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction
open DCAG.DerivedTensor.RingedSite
open DCAG.Sheaves.DerivedPullback
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.RelativeCupProductOnRingedTopoi

universe u

/-! ### Compatibility with base change, over abstract adjunctions -/

section AbstractSquare

variable {S : Type*} {T : Type*} {S' : Type*} {T' : Type*}
  [Category S] [Category T] [Category S'] [Category T']
  {Lf : S ⥤ T} {Rf : T ⥤ S} {Lf' : S' ⥤ T'} {Rf' : T' ⥤ S'}
  {Lg : S ⥤ S'} {Lg' : T ⥤ T'} {Lc : S ⥤ T'}
  (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)
  (A : S × S ⥤ S) (A' : S' × S' ⥤ S') (B : T × T ⥤ T) (B' : T' × T' ⥤ T')
  (αf : A ⋙ Lf ⟶ Lf.prod Lf ⋙ B) (αf' : A' ⋙ Lf' ⟶ Lf'.prod Lf' ⋙ B')
  (αg : A ⋙ Lg ⟶ Lg.prod Lg ⋙ A') (αg' : B ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ B')

/-- **The relative cup product is compatible with base change, for adjoint functors**
([Stacks, Tag 0H9A]). For a square of categories in which the two horizontal functors `Lf`, `Lf'`
have right adjoints and the two composites around the square are identified with one functor, and
for a bifunctor at each of the four corners with a comparison along each of the four functors, the
cup product `adjunctionCupProduct` of the two adjunctions is compatible with the base change map
`DCAG.CategoryTheory.BaseChange.map`: the square

```
Lg(A(Rf G, Rf H)) --------Lg(cup for f)-------→ Lg(Rf(B(G, H)))
        | αg                                           | base change
        v                                              v
A'(Lg Rf G, Lg Rf H)                          Rf'(Lg'(B(G, H)))
        | base change in both factors                  | Rf'(αg')
        v                                              v
A'(Rf' Lg' G, Rf' Lg' H) --cup for f'--→ Rf'(B'(Lg' G, Lg' H))
```

commutes: the two composites `Lg(A(Rf G, Rf H)) ⟶ Rf'(B'(Lg' G, Lg' H))` are equal.

The only input is `TensorComparisonCompatible`, the compatibility of the four comparisons with
the identification of the two composites around the square; everything else is the adjunction
calculus.  Concretely: both sides land in `Rf'`-of-something, so it is enough to compare their
adjuncts under `Lf' ⊣ Rf'`, which `adjunctionCupProduct_transpose` and
`DCAG.AffineProjectionFormula.map_baseChangeMap_comp_counit` compute; the left one is then the
comparison along `Lg` followed by the one along `Lf'`, with the counit of `Lf ⊣ Rf` in both
factors, and the right one is the comparison along `Lf` followed by the one along `Lg'`, with the
same counit in the same two factors.  The compatibility identifies them. -/
@[stacks 0H9A "for adjoint functors"]
theorem adjunctionCupProduct_baseChange_square (G H : T)
    (hsq : TensorComparisonCompatible eg ef A A' B B' αf αf' αg αg' (Rf.obj G) (Rf.obj H)) :
    αg.app (Rf.obj G, Rf.obj H) ≫
        A'.map (DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef G ×ₘ
            DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef H) ≫
          adjunctionCupProduct adjf' A' B' αf' (Lg'.obj G) (Lg'.obj H) =
      Lg.map (adjunctionCupProduct adjf A B αf G H) ≫
        DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef (B.obj (G, H)) ≫
          Rf'.map (αg'.app (G, H)) := by
  rw [TensorComparisonCompatible] at hsq
  have h1 : Lf'.map (A'.map (DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef G ×ₘ
          DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef H)) ≫
        αf'.app (Rf'.obj (Lg'.obj G), Rf'.obj (Lg'.obj H)) =
      αf'.app (Lg.obj (Rf.obj G), Lg.obj (Rf.obj H)) ≫
        B'.map (Lf'.map (DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef G) ×ₘ
          Lf'.map (DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef H)) :=
    bifunctor_comparison_naturality A' B' αf' _ _
  have h2 : Lf'.map (Lg.map (adjunctionCupProduct adjf A B αf G H)) ≫
      (squareCompositeIso eg ef).hom.app (Rf.obj (B.obj (G, H))) =
      (squareCompositeIso eg ef).hom.app (A.obj (Rf.obj G, Rf.obj H)) ≫
        Lg'.map (Lf.map (adjunctionCupProduct adjf A B αf G H)) := by
    have h := (squareCompositeIso eg ef).hom.naturality (adjunctionCupProduct adjf A B αf G H)
    simpa using h
  have h3 : Lg'.map (B.map (adjf.counit.app G ×ₘ adjf.counit.app H)) ≫ αg'.app (G, H) =
      αg'.app (Lf.obj (Rf.obj G), Lf.obj (Rf.obj H)) ≫
        B'.map (Lg'.map (adjf.counit.app G) ×ₘ Lg'.map (adjf.counit.app H)) :=
    bifunctor_comparison_naturality B B' αg' _ _
  refine (adjf'.homEquiv _ _).symm.injective ?_
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  conv_lhs => rw [adjunctionCupProduct_transpose, reassoc_of% h1,
    ← bifunctor_map_comp_both, map_baseChangeMap_comp_counit, map_baseChangeMap_comp_counit,
    bifunctor_map_comp_both, reassoc_of% hsq]
  conv_rhs => rw [Adjunction.counit_naturality, map_baseChangeMap_comp_counit_assoc,
    reassoc_of% h2, ← Functor.map_comp_assoc, adjunctionCupProduct_transpose,
    Functor.map_comp, Category.assoc, h3]

end AbstractSquare

end DCAG.Cohomology.RelativeCupProductOnRingedTopoi

end
