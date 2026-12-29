/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectionFormula/BaseChangeSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.FlatBaseChangeComparison
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.Quasicoherent
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorAlongAComposite
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaBaseChange

/-!
# The projection-formula map is compatible with a commutative square

Let
```
X' --g'--> X
|f'        |f
S' --g-->  S
```
be a commutative square of schemes, `G` an `𝒪_X`-module and `H` an `𝒪_S`-module.  The
projection-formula map of [Stacks, Tag 0FZE] and the base-change morphism of
[Stacks, Tag 02KG] fit into a hexagon

```
                             g^*(p for f)
  g^*(f_*G ⊗_{𝒪_S} H) ------------------------→ g^*f_*(G ⊗_{𝒪_X} f^*H)
         | t for g                                        | b
         v                                                v
  g^*f_*G ⊗_{𝒪_{S'}} g^*H                       f'_*(g')^*(G ⊗_{𝒪_X} f^*H)
         | b ⊗ 1                                          | f'_*(t for g')
         v                                                v
  f'_*(g')^*G ⊗_{𝒪_{S'}} g^*H                   f'_*((g')^*G ⊗_{𝒪_{X'}} (g')^*f^*H)
         | p for f'                                       | f'_*(1 ⊗ c)
         v                                                v
  f'_*((g')^*G ⊗_{𝒪_{X'}} (f')^*g^*H) ========= f'_*((g')^*G ⊗_{𝒪_{X'}} (f')^*g^*H)
```

which this file proves to commute.  The arrows marked `p` are the projection-formula map, those
marked `t` the comparison of [Stacks, Tag 01CD] of an inverse image with a tensor product, those
marked `b` the base-change morphism, and `c` is the identification
`DCAG.Modules.pullbackSquareIso` of the two composite inverse images around the square.

This is the underived form of [Stacks, Tag 0E48], for sheaves of modules on schemes.  There is no
hypothesis beyond commutativity of the square: the square need not be cartesian, neither `f` nor
`g` carries any condition, and `G` and `H` are arbitrary.

## Implementation notes

*The diagram chase.*  It is
`DCAG.AffineProjectionFormula.adjunctionTensorMap_baseChange_square`, carried out over
arbitrary categories, adjunctions and bifunctors for `CategoryTheory.adjunctionTensorMap` and
`DCAG.CategoryTheory.BaseChange.map`; the projection-formula map
`DCAG.AffineProjectionFormula.projectionFormulaMap` is by definition the first of those at the
pullback--pushforward adjunction and the comparison of [Stacks, Tag 01CD], and
`map_eq_baseChangeNatTrans` below identifies the second with the base-change morphism.  What this
file supplies is the chase's single hypothesis.

*Why the coherence is available here and not for ringed topoi.*  The hypothesis is
`DCAG.AffineProjectionFormula.TensorComparisonCompatible`: the comparison along a composite is
the composite of the comparisons, for the two ways around the square.  For sheaves of modules on
ringed spaces the composition law is a theorem,
`DCAG.PullbackTensorComposition.comparison_comp`, so the generic assembly
`DCAG.Cohomology.DerivedRelativeCupProduct.comparisonCompatibleWithSquare_of_composition_laws`
applies with no hypothesis left over.  The same assembly is what
`DCAG.Cohomology.DerivedRelativeCupProduct.derivedPullbackTensorIso_comparison_square` performs
for the derived comparison of [Stacks, Tag 079U]; the ringed-topos statement of [Stacks, Tag 0E48]
carries the coherence as a hypothesis, there being no composition law for [Stacks, Tag 07A4].

*The two descriptions of the base-change morphism.*
`DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans` is the mate of the direct-image
square isomorphism along the *horizontal* adjunctions, whereas
`DCAG.CategoryTheory.BaseChange.map` is the mate of the inverse-image square isomorphism along
the *vertical* ones.  `DCAG.Modules.eq_baseChangeNatTrans_app` says the base-change morphism is
the unique morphism with the latter's adjoint transpose, and
`DCAG.CategoryTheory.BaseChange.homEquiv_symm_map` computes that transpose, so the two agree.
By `DCAG.Modules.pullbackSquareIso_eq`, `DCAG.Modules.pullbackSquareIso` is the
`DCAG.AffineProjectionFormula.squareCompositeIso` of `DCAG.Modules.pullbackCompIsoLeft` and
`Scheme.Modules.pullbackComp g' f`.

*No `@[stacks]` attribute.*  [Stacks, Tag 0E48] is Remark 21.19.6 for ringed topoi and the
derived projection-formula map; what is proved here is its underived form for sheaves of modules
on schemes, which is not a separate assertion of the source.  [Stacks, Tag 0FZE] is the
invertibility of the projection-formula map, proved for affine morphisms and quasi-coherent
modules as `DCAG.AlgebraicGeometry.ProjectionFormula.isIso_projectionFormulaMap`.

## References

* [Stacks Project, Tag 0E48](https://stacks.math.columbia.edu/tag/0E48)
* [Stacks Project, Tag 0B6B](https://stacks.math.columbia.edu/tag/0B6B)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Prod
open RingedSpaceModuleAdjunction

universe u

/-! ### The hexagon for schemes -/

namespace DCAG.Modules

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-- A commutative square of schemes is a commutative square of the underlying morphisms of
ringed spaces. -/
theorem toShHom_comm (w : g' ≫ f = f' ≫ g) :
    g'.toLRSHom.toShHom ≫ f.toLRSHom.toShHom =
      f'.toLRSHom.toShHom ≫ g.toLRSHom.toShHom :=
  congrArg (fun h : X' ⟶ S => h.toLRSHom.toShHom) w

end DCAG.Modules

end
