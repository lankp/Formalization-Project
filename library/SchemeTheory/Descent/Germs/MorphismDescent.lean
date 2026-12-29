/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germs/MorphismDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-!
# Morphisms of schemes satisfy fpqc descent

Let `X` and `Y` be schemes over a scheme `S`. The functor sending an `S`-scheme `T` to the set of
`T`-morphisms `X_T ⟶ Y_T` is a sheaf for the fpqc topology. In particular, for `f : T ⟶ S`
surjective, flat and quasi-compact, a morphism `ψ₀ : X_T ⟶ Y_T` over `T` which is compatible with
the canonical descent data is the base change of a *unique* morphism `ψ : X ⟶ Y` over `S`; this
case is also proved directly, in components.

## Main results

* `AlgebraicGeometry.isSheaf_relativeHom_fpqc`: for schemes `X` and `Y` over `S`, the relative
  morphism functor `Mor_S(X, Y) : (Sch/S)ᵒᵖ ⥤ Set`, which sends an `S`-scheme `T` to the set of
  `T`-morphisms `X_T ⟶ Y_T`, satisfies the sheaf condition for the fpqc topology on the schemes
  over `S`.
* `AlgebraicGeometry.eq_of_comp_eq_of_surjective_of_flat`: a surjective flat morphism of schemes
  is an epimorphism.
* `AlgebraicGeometry.faithful_overPullback`: base change along a surjective flat morphism is a
  faithful functor on slice categories.
* `AlgebraicGeometry.eq_of_pullbackFst_comp_eq`: two morphisms `X ⟶ Y` with the same base change
  along a surjective flat `f : T ⟶ S` are equal.
* `AlgebraicGeometry.exists_desc_of_surjective_flat_quasiCompact'`: a morphism out of the source
  of a surjective flat quasi-compact morphism `p : X' ⟶ X` whose two restrictions to `X' ×_X X'`
  agree factors through `p`.
* `AlgebraicGeometry.overPullback_map_eq_iff`: a morphism of slices has base change `ψ₀` exactly
  when the two agree after projecting to `Y`.

## Implementation notes

**The sheaf condition.** The functor `T ↦ Mor_T(X_T, Y_T)` is
`AlgebraicGeometry.relativeHom X Y`, the Yoneda functor of `Y` precomposed with `X ⨯ -` on the
schemes over `S`, whose value at `T` is the set of morphisms `X ×_S T ⟶ Y` over `S`;
`AlgebraicGeometry.relativeHomObjEquivOverBase` identifies that set with the morphisms
`X ×_S T ⟶ Y ×_S T` over `T`. Representable presheaves are fpqc sheaves (Stacks 023Q, the
`Subcanonical` instance of `AlgebraicGeometry.Scheme.fpqcTopology`, carried over to the schemes
over `S` by `CategoryTheory.GrothendieckTopology.subcanonical_over`), and `X ⨯ -` is continuous:
on the schemes over `S` it is `Over.star X ⋙ Over.forget X`, and both factors are continuous for
the induced topologies, by the stability of fpqc coverings under base change.

**"Compatible with the canonical descent data", in components.** For a single covering morphism
`f : T ⟶ S` the canonical descent datum on `X_T = X ×_S T` is the canonical isomorphism
`X_T ×_S T ≅ T ×_S X_T` over `T ×_S T`, and `ψ₀ : X_T ⟶ Y_T` is a morphism of descent data when
the square built from it and the two canonical isomorphisms commutes. Both `X_T ×_S T` and
`T ×_S X_T` are canonically `(T ×_S T) ×_S X`, which is also `X_T ×_X X_T`; under those
identifications the canonical isomorphism is the identity, the two vertical maps of the square
become `ψ₀` applied in the first and in the second `T`-coordinate, and the square says exactly
that `X_T ×_X X_T ⟶ X_T ⟶ Y_T ⟶ Y` does not depend on which projection is taken. That
invariance is the hypothesis `hcan` below.

**Pullback orientation.** `CategoryTheory.Over.pullback f` sends an `S`-scheme `a : X ⟶ S` to
`pullback.snd a f : pullback a f ⟶ T`, so throughout this file `X_T` is `pullback a f` with `X`
in the first and `T` in the second slot, and the projection to `X` is `pullback.fst a f`.

## References

* [Stacks Project, Tag 040L](https://stacks.math.columbia.edu/tag/040L)
* [Stacks Project, Tag 0BL2](https://stacks.math.columbia.edu/tag/0BL2)
* [Stacks Project, Tag 023Q](https://stacks.math.columbia.edu/tag/023Q)
* [Stacks Project, Tag 02VW](https://stacks.math.columbia.edu/tag/02VW)
* [Stacks Project, Tag 02VX](https://stacks.math.columbia.edu/tag/02VX)
* [Stacks Project, Tag 02W0](https://stacks.math.columbia.edu/tag/02W0)
* [Stacks Project, Tag 0AP4](https://stacks.math.columbia.edu/tag/0AP4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {S T : Scheme.{u}}

/-- A surjective flat morphism of schemes is an epimorphism: two morphisms out of its target
which agree after precomposition with it are equal. -/
theorem eq_of_comp_eq_of_surjective_of_flat {X Y Z : Scheme.{u}} (p : X ⟶ Y)
    [Flat p] [Surjective p] {ψ ψ' : Y ⟶ Z} (h : p ≫ ψ = p ≫ ψ') : ψ = ψ' :=
  have : Epi p := Flat.epi_of_flat_of_surjective p
  (cancel_epi p).1 h

/-- If `p : X' ⟶ X` is surjective, flat and quasi-compact and `g : X' ⟶ Z` has equal
restrictions along the two projections of `X' ×_X X'`, then `g` factors through `p`. -/
theorem exists_desc_of_surjective_flat_quasiCompact' {X' X Z : Scheme.{u}} (p : X' ⟶ X)
    [Flat p] [Surjective p] [QuasiCompact p] (g : X' ⟶ Z)
    (hg : pullback.fst p p ≫ g = pullback.snd p p ≫ g) :
    ∃ ψ : X ⟶ Z, p ≫ ψ = g :=
  have : IsRegularEpi p := (isRegularEpi_iff_effectiveEpi p).mpr inferInstance
  IsRegularEpi.exists_of_isKernelPair p (IsKernelPair.of_hasPullback p) g hg

end AlgebraicGeometry

end
