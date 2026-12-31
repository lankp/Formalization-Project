/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/PureModules/Impurities.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated

/-!
# Impurities of a module along a fibre

Let `ℱ` be a quasi-coherent module of finite type on a scheme `X` of finite type over `S`,
and `s` a point of `S`.  An impurity of `ℱ` above `s` is a point `ξ` of a base change `X_T` in the
relative assassin of `ℱ_T`, over the generic point of a specialization `t' ⤳ t` with `t` over `s`,
whose closure does not meet the fibre over `t`.

## Main definitions

* `AlgebraicGeometry.PrePureSituation`: the data `X ⟶ S`, `ℱ` and `s`.
* `AlgebraicGeometry.ImpurityDiagram`: the data `T ⟶ S`, `t' ⤳ t` and `ξ`.
* `AlgebraicGeometry.IsImpurity`: such data are an impurity.

## References

* [Stacks Project, Tag 05FW](https://stacks.math.columbia.edu/tag/05FW)
* [Stacks Project, Tag 05IX](https://stacks.math.columbia.edu/tag/05IX)
* [Stacks Project, Tag 05IY](https://stacks.math.columbia.edu/tag/05IY)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- A morphism `X ⟶ S` of finite type, a quasi-coherent module of finite type on `X` and a point of
`S`. -/
@[stacks 05FW] structure PrePureSituation where
  /-- The base scheme. -/
  S : Scheme.{u}
  /-- The source scheme. -/
  X : Scheme.{u}
  /-- The finite type morphism. -/
  f : X ⟶ S
  /-- The morphism is locally of finite type. -/
  [locallyOfFiniteType : LocallyOfFiniteType f]
  /-- The morphism is quasi-compact. -/
  [quasiCompact : QuasiCompact f]
  /-- The finite type quasi-coherent module on `X`. -/
  F : X.Modules
  /-- The module is of finite type. -/
  [isFiniteType : F.IsFiniteType]
  /-- The module is quasi-coherent. -/
  [isQuasicoherent : F.IsQuasicoherent]
  /-- The chosen point of the base. -/
  s : S

attribute [instance] PrePureSituation.locallyOfFiniteType PrePureSituation.quasiCompact
  PrePureSituation.isFiniteType PrePureSituation.isQuasicoherent

/-- A base change `X_T` of `X ⟶ S`, a specialization `t' ⤳ t` in `T` with `t` over the chosen point
of `S`, and a point of `X_T` over `t'`. -/
@[stacks 05IX] structure ImpurityDiagram (P : PrePureSituation.{u}) where
  /-- The scheme used to change the base. -/
  T : Scheme.{u}
  /-- The base-change morphism. -/
  g : T ⟶ P.S
  /-- The point specializing to `t`. -/
  t' : T
  /-- The point above the distinguished point `P.s`. -/
  t : T
  /-- The specified specialization `t' ⤳ t`. -/
  specializes : t' ⤳ t
  /-- The point `t` maps to the distinguished point of the base. -/
  mapsToChosenPoint : g.base t = P.s
  /-- The base change of `P.X` along `g`. -/
  X_T : Scheme.{u}
  /-- The projection of the base change to `P.X`. -/
  toX : X_T ⟶ P.X
  /-- The projection of the base change to `T`. -/
  toT : X_T ⟶ T
  /-- The displayed square is cartesian. -/
  isPullback : IsPullback toX toT P.f g
  /-- The chosen point of the base change. -/
  xi : X_T
  /-- The chosen point lies above `t'`. -/
  xi_liesOver : toT.base xi = t'

/-- The inverse image `ℱ_T` of the module `ℱ` on `X_T`. -/
noncomputable abbrev ImpurityDiagram.pulledBack (P : PrePureSituation.{u})
    (D : ImpurityDiagram P) : D.X_T.Modules := (Scheme.Modules.pullback D.toX).obj P.F

/-- The chosen point of `X_T` belongs to the relative assassin of `ℱ_T`, and its closure does not
meet the fibre over `t`. -/
@[stacks 05IY] abbrev IsImpurity (P : PrePureSituation.{u}) (D : ImpurityDiagram P) : Prop :=
  D.xi ∈ DCAG.Divisors.relativeAssassin D.toT (D.pulledBack P) ∧
    closure {D.xi} ∩ Set.range (D.toT.fiberι D.t) = ∅

end AlgebraicGeometry
