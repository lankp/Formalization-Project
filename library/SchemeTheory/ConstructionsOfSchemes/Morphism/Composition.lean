/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphism/Composition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Morphism.Glue
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Composition of the morphisms of relative Proj

Let `φ : A ⟶ B` and `ψ : B ⟶ C` be homomorphisms of quasi-coherent graded `𝒪_S`-algebras, and
write `X`, `Y`, `Z` for the relative projective spectra of `A`, `B` and `C`. Tag 07ZG attaches to
each homomorphism an open of the relative Proj of its target and a morphism out of that open; this
file compares the data of the composite with the data of the two factors.

The open `U(ψ ∘ φ) ⊆ Z` is the inverse image of `U(φ) ⊆ Y` under `r_ψ : U(ψ) ⟶ Y`, and the
morphism `r_{ψ ∘ φ}` is the restriction of `r_ψ` followed by `r_φ`.

## A correction to the source, stated explicitly

**Tag 07ZH's first assertion is type-incorrect as printed, and this file proves the intended
reading rather than the printed one.** The source prints

`U(ψ ∘ φ) = r_φ^{-1}(U(ψ))`,

which does not parse: `r_φ : U(φ) ⟶ X` is defined on the open `U(φ) ⊆ Y = Proj_S(B)`, so its
inverse image accepts an open of `X = Proj_S(A)`, whereas `U(ψ) ⊆ Z = Proj_S(C)`. The two names
are interchanged. The intended — and provable — statement is

`U(ψ ∘ φ) = r_ψ^{-1}(U(φ))`,

an equality of opens of `Z`: `r_ψ : U(ψ) ⟶ Y` does accept the open `U(φ) ⊆ Y`. That is what
`DCAG.AlgebraicGeometry.RelativeProjMapComp.relativeMapDomain_comp` states and proves, with the
inverse image carried over to an open of `Z` by the inclusion of `U(ψ)`; its `stacks` clause
string records the same correction. Nothing is weakened by the substitution — the printed form has
no content to weaken — but it is a deviation from the source and is disclosed here rather than
absorbed silently, so that a reader comparing the two can see which statement was formalized.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom.comp`: the composite of
  two homomorphisms of graded `𝒪_S`-algebras.

## The route

Both assertions are affine-local over the base, where they are the corresponding assertions of
Tag 01MZ for the induced homomorphisms of graded rings of sections. The one obstacle is that the
homomorphism a composite induces on sections over an open is only *propositionally* equal to the
composite of the two induced homomorphisms, so the absolute statements have to be transported
along that equality — and a rewrite is impossible, because the domain of definition occurs inside
the proof that an open subscheme inclusion is an inclusion. Each absolute input is therefore
restated for a homomorphism which is a variable, equal to a composite by hypothesis
(`mapDomain_comp_le_of_eq`, `mapHom_preimage_mapDomain_of_eq`, `mapHom_comp_of_eq`), so that the
transport is a substitution.

The first assertion is proved at a point, by reading the point through the chart over an affine
open of the base containing its image: there the morphism of Tag 07ZG is the absolute morphism of
Tag 01MY, by `DCAG.AlgebraicGeometry.RelativeProjMap.chart_comp_relativeMapHom`.

The second is proved from the affine-local uniqueness
`DCAG.AlgebraicGeometry.RelativeProjMap.relativeMapHom_unique`: on the chart over an affine open
of the base, the composite being tested factors as the absolute composite by the factorized form
of Tag 01MZ, and the remaining identity is an equality of morphisms between open subschemes of `Z`
which is checked after composing with the inclusion into `Z`.

## Implementation notes

The third assertion of Tag 07ZH, the compatibility `θ_ψ ∘ r_ψ^*θ_φ = θ_{ψ ∘ φ}` of the maps on
twists, is proved in `StacksFrontier/AlgebraicGeometry/Morphism/TwistComp.lean` as
`DCAG.AlgebraicGeometry.RelativeProjMapTwist.relativeTwistMap_comp'` and, at the canonical
morphisms,
`relativeTwistMap_comp`. It needs, besides the maps on twists themselves, the twist assertion of
Tag 01MZ for a composable pair read at legs out of one scheme
(`DCAG.AlgebraicGeometry.RelativeProjMapTwist.twistMapAt_comp`), applied over the piece of `U(ψ ∘
φ)`
over an affine open of the base at the three legs the assertions above supply; the two assertions
of this file are what identify those legs.

## References

* [Stacks Project, Tag 07ZH](https://stacks.math.columbia.edu/tag/07ZH)
* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.AlgebraicGeometry.ProjShared
open DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjTwistGlue
open DCAG.AlgebraicGeometry.RelativeProjMapDomain
open DCAG.AlgebraicGeometry.RelativeProjMap

universe u w w' w''

namespace DCAG.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom

variable {S : Scheme.{u}} {A B C : SheafGradedAlgebra S}

/-- The composite of two homomorphisms of graded `𝒪_S`-algebras: the composite of the morphisms
of sheaves of modules in each degree. -/
public def comp (ψ : SheafGradedAlgebraHom B C) (φ : SheafGradedAlgebraHom A B) :
    SheafGradedAlgebraHom A C where
  app n := φ.app n ≫ ψ.app n
  app_mul i j U a b := by
    change (ψ.app (i + j)).app U ((φ.app (i + j)).app U ((A.mul i j).app U a b)) =
      (C.mul i j).app U ((ψ.app i).app U ((φ.app i).app U a))
        ((ψ.app j).app U ((φ.app j).app U b))
    rw [φ.app_mul i j U a b, ψ.app_mul i j U ((φ.app i).app U a) ((φ.app j).app U b)]
  app_one U := by
    change (ψ.app 0).app U ((φ.app 0).app U (A.one U)) = C.one U
    rw [φ.app_one U, ψ.app_one U]

end DCAG.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom

end
