/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/SchemeStratification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.BoundedPointFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EmptyOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import Preliminaries.Tags.StacksAttribute

/-!
# Stratifying an algebraic space by schemes

A stratification of an algebraic space `X` over a scheme `S` is a descending chain of open
subspaces `X = U₀ ⊇ U₁ ⊇ U₂ ⊇ …` whose reduced strata `Tₚ`, supported on the difference of the
point sets of `Uₚ` and `Uₚ₊₁`, each receive an isomorphism from the part of a separated scheme `Vₚ`
lying over them, with `Vₚ → Uₚ` surjective and étale. Both the chain and the strata are indexed
from zero. Each stratum is a scheme; for a reasonable `X` such a chain reaches the empty subspace
after finitely many steps; and a terminating chain with quasi-compact charts is a finite filtration
of `X` whose strata have quasi-compact separated schemes as surjective étale neighbourhoods.

## Main definitions

* `AlgebraicGeometry.Space.SchemeStratification`: the stratification data of `X`.

## References

* [Stacks Project, Tag 0BBN](https://stacks.math.columbia.edu/tag/0BBN)
* [Stacks Project, Tag 07S9](https://stacks.math.columbia.edu/tag/07S9)
* [Stacks Project, Tag 07SA](https://stacks.math.columbia.edu/tag/07SA)
* [Stacks Project, Tag 07ST](https://stacks.math.columbia.edu/tag/07ST)
* [Stacks Project, Tag 03JL](https://stacks.math.columbia.edu/tag/03JL)
* [Stacks Project, Tag 03I8](https://stacks.math.columbia.edu/tag/03I8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The stratification data -/

/-- Stratification data of `X`: a descending chain of open subspaces of `X` beginning at `X`
itself, together with, for each `p`, a reduced closed subspace `stratum p` of `openPart p`
supported on the points of `openPart p` which are not points of `openPart (p + 1)`, a separated
scheme `chart p`, and a surjective étale morphism from it to `openPart p` whose restriction over
`stratum p` is an isomorphism. -/
structure SchemeStratification (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) where
  /-- The descending chain of open subspaces. -/
  openPart : ℕ → Subfunctor X
  /-- The reduced closed stratum inside the `p`-th open subspace. -/
  stratum : ∀ p, Subfunctor (openPart p).toFunctor
  /-- The separated scheme étale over the `p`-th open subspace. -/
  chart : ℕ → BigFppfOver B S hS
  /-- The surjective étale morphism from the `p`-th chart. -/
  chartHom : ∀ p, yoneda.obj (chart p) ⟶ (openPart p).toFunctor
  /-- The chain starts at the whole space. -/
  openPart_zero : openPart 0 = ⊤
  /-- The chain is descending. -/
  openPart_succ_le : ∀ p, openPart (p + 1) ≤ openPart p
  /-- Each member of the chain is an open subspace. -/
  isOpenSubspace_openPart : ∀ p, IsOpenSubspace B S hS (openPart p)
  /-- Each stratum is a closed subspace of its open subspace. -/
  isClosedSubspace_stratum : ∀ p, IsClosedSubspace B S hS (stratum p)
  /-- Each stratum is reduced, étale locally. -/
  isReduced_stratum : ∀ p, HasEtaleLocalProperty B S hS (stratum p).toFunctor
    (fun Y : Scheme.{u} => IsReduced Y)
  /-- The `p`-th stratum is supported on the points of the `p`-th member of the chain which are not
  points of the next one. -/
  range_stratum : ∀ p, Set.range (pointsMap B S hS (stratum p).toFunctor
      ((stratum p).ι ≫ (openPart p).ι)) =
    Set.range (pointsMap B S hS (openPart p).toFunctor (openPart p).ι) \
      Set.range (pointsMap B S hS (openPart (p + 1)).toFunctor (openPart (p + 1)).ι)
  /-- Each chart is a separated scheme. -/
  isSeparated_chart : ∀ p, Scheme.IsSeparated ((BigFppfOver.toScheme B S hS).obj (chart p))
  /-- Each chart morphism is surjective. -/
  surjective_chartHom : ∀ p, (MorphismProperty.inverseImage
    (@Surjective.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf (chartHom p)
  /-- Each chart morphism is étale. -/
  isEtale_chartHom : ∀ p, IsEtale B S hS (chartHom p)
  /-- The part of the `p`-th chart lying over the `p`-th stratum maps isomorphically to it. -/
  isIso_pullback_stratum : ∀ p, IsIso (pullback.fst (stratum p).ι (chartHom p))

end AlgebraicGeometry.Space

end
