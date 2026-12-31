/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/SchemeStratification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology

/-!
# Stratifications of an algebraic space by schemes

A stratification of an algebraic space `X` over a scheme `S` is a chain of open subspaces
`X = U₀ ⊇ U₁ ⊇ U₂ ⊇ …` with separated schemes `Vₚ` and surjective étale morphisms `Vₚ ⟶ Uₚ` that are
isomorphisms over the reduced closed subspace `Tₚ` of `Uₚ` with the points `|Uₚ| \ |Uₚ₊₁|`. In
particular every `Tₚ` is a scheme.

## Main definitions

* `AlgebraicGeometry.Space.SchemeStratification`: a stratification of `X` by schemes

## References

* [Stacks Project, Tag 07S9](https://stacks.math.columbia.edu/tag/07S9)
* [Stacks Project, Tag 07ST](https://stacks.math.columbia.edu/tag/07ST)
* [Stacks Project, Tag 0BBN](https://stacks.math.columbia.edu/tag/0BBN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A stratification of `X` by schemes: a chain of open subspaces `X = U₀ ⊇ U₁ ⊇ …` and, for every
`p`, a surjective étale morphism `Vₚ ⟶ Uₚ` from a separated scheme that is an isomorphism over the
reduced closed subspace of `Uₚ` with the points `|Uₚ| \ |Uₚ₊₁|`. -/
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
