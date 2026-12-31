/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.Devissage.OneStep

/-!
# Complete dévissage of a module

A complete dévissage of `F/X/S` over a point `s` of `S` is a finite chain of one-step dévissages.
Each has a map from a finite free module on its smooth scheme `Y` to the direct image of its module
that is an isomorphism at the generic point of `Y_s`; the next one-step dévissage is one of the
cokernel, and the last cokernel is zero.

## Main definitions

* `AlgebraicGeometry.DevissageStage`: a one-step dévissage with its map from a free module
* `AlgebraicGeometry.DevissageChain`: a finite nonempty chain of stages
* `AlgebraicGeometry.NonemptyCompleteDevissage`: a complete dévissage of `F/X/S` over `s`
* `AlgebraicGeometry.PointedDevissageStage`, `AlgebraicGeometry.PointedDevissageChain`: a stage and
  a chain with distinguished points
* `AlgebraicGeometry.NonemptyCompleteDevissageAt`: a complete dévissage of `F/X/S` at `x`
* `AlgebraicGeometry.CompleteDevissageAt`: the same, with the empty chain for the zero module

## References

* [Stacks Project, Tag 05HH](https://stacks.math.columbia.edu/tag/05HH)
* [Stacks Project, Tag 05HI](https://stacks.math.columbia.edu/tag/05HI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A one-step dévissage with a free-module map which is an isomorphism on the generic
fibre. -/
structure DevissageStage {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (s : S)
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType] where
  /-- The underlying one-step dévissage. -/
  oneStep : OneStepDevissage f F s
  /-- The rank of the free module. -/
  rank : ℕ
  /-- The map from the free module to the finite pushforward. -/
  alpha : SheafOfModules.free (R := oneStep.Y.ringCatSheaf) (ULift.{u} (Fin rank)) ⟶
    (Scheme.Modules.pushforward oneStep.π).obj oneStep.G
  /-- The generic point of the distinguished fibre. -/
  genericPoint : oneStep.g.fiber s
  genericPoint_spec : IsGenericPoint genericPoint Set.univ
  /-- The free-module map induces an isomorphism over the residue field of the generic
  point. -/
  genericFiber_isIso : IsIso ((Scheme.Modules.pullback
    (oneStep.Y.fromSpecResidueField (oneStep.g.fiberι s genericPoint))).map alpha)

/-- The cokernel of the map from the free module of a stage, a module on the smooth scheme of the
stage. It is reducible, so that it is the cokernel in the indices of `DevissageChain`. -/
abbrev DevissageStage.coker {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {s : S}
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
    (stage : DevissageStage f F s) : stage.oneStep.Y.Modules := cokernel stage.alpha

/-- A finite nonempty chain of stages, each of the cokernel of the one before, with zero as the last
cokernel. -/
inductive DevissageChain {S : Scheme.{u}} (s : S) :
    (X : Scheme.{u}) → (f : X ⟶ S) → (F : X.Modules) → LocallyOfFiniteType f →
      F.IsQuasicoherent → F.IsFiniteType → Type (u + 1) where
  /-- The last stage: its free-module map has zero cokernel. -/
  | last {X : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {hl : LocallyOfFiniteType f}
      {hq : F.IsQuasicoherent} {ht : F.IsFiniteType}
      (stage : @DevissageStage X S f F s hl hq ht)
      (finalCokernel : IsZero stage.coker) : DevissageChain s X f F hl hq ht
  /-- A nonfinal stage followed by a complete dévissage of its cokernel. -/
  | more {X : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {hl : LocallyOfFiniteType f}
      {hq : F.IsQuasicoherent} {ht : F.IsFiniteType}
      (stage : @DevissageStage X S f F s hl hq ht)
      (cokernel_quasicoherent : stage.coker.IsQuasicoherent)
      (cokernel_finiteType : stage.coker.IsFiniteType)
      (base_locallyFiniteType : LocallyOfFiniteType stage.oneStep.g)
      (tail : DevissageChain s stage.oneStep.Y stage.oneStep.g stage.coker
        base_locallyFiniteType cokernel_quasicoherent cokernel_finiteType) :
      DevissageChain s X f F hl hq ht

/-- A complete dévissage of `F/X/S` over `s`: a finite chain of stages
`(Z_k, Y_k, i_k, π_k, G_k, α_k)_{k = 1, …, n}`, with `n ≥ 1`, whose first stage is a one-step
dévissage of `F/X/S` over `s`, whose `k`-th stage for `k ≥ 2` is a one-step dévissage of
`Coker(α_{k-1})/Y_{k-1}/S` over `s`, each `α_k` inducing an isomorphism over the residue field
of the generic point of `(Y_k)_s`, and with `Coker(α_n) = 0`. -/
@[stacks 05HH]
structure NonemptyCompleteDevissage {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (s : S)
    [hl : LocallyOfFiniteType f] [hq : F.IsQuasicoherent] [ht : F.IsFiniteType] where
  /-- The chain of stages. -/
  chain : DevissageChain s X f F hl hq ht

/-- A stage of a complete dévissage, equipped with the one-step dévissage at the current
distinguished point. -/
structure PointedDevissageStage {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (s : S) (x : X)
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
    (stage : DevissageStage f F s) where
  /-- The one-step dévissage at the current point. -/
  atPoint : OneStepDevissageAt f F x
  /-- It is the one-step dévissage underlying this stage. -/
  sameOneStep : HEq atPoint.toOneStepDevissage stage.oneStep
  /-- The target point, regarded as a point of this stage's target scheme. -/
  y : stage.oneStep.Y
  /-- This is the target point supplied by the pointed one-step dévissage. -/
  sameY : HEq atPoint.y y

/-- The compatible distinguished points in a nonempty complete dévissage. -/
inductive PointedDevissageChain {S : Scheme.{u}} (s : S) :
    (X : Scheme.{u}) → (f : X ⟶ S) → (F : X.Modules) → (hl : LocallyOfFiniteType f) →
      (hq : F.IsQuasicoherent) → (ht : F.IsFiniteType) → (x : X) →
      DevissageChain s X f F hl hq ht → Type (u + 1) where
  /-- The final stage is pointed at the current point. -/
  | last {X : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {hl : LocallyOfFiniteType f}
      {hq : F.IsQuasicoherent} {ht : F.IsFiniteType} (x : X)
      (stage : @DevissageStage X S f F s hl hq ht)
      (finalCokernel : IsZero stage.coker)
      (pointed : @PointedDevissageStage X S f F s x hl hq ht stage) :
      PointedDevissageChain s X f F hl hq ht x (.last stage finalCokernel)
  /-- A pointed nonfinal stage is followed by a pointed dévissage at its distinguished target
  point. -/
  | more {X : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {hl : LocallyOfFiniteType f}
      {hq : F.IsQuasicoherent} {ht : F.IsFiniteType} (x : X)
      (stage : @DevissageStage X S f F s hl hq ht)
      (cokernel_quasicoherent : stage.coker.IsQuasicoherent)
      (cokernel_finiteType : stage.coker.IsFiniteType)
      (base_locallyFiniteType : LocallyOfFiniteType stage.oneStep.g)
      (chain : DevissageChain s stage.oneStep.Y stage.oneStep.g stage.coker
        base_locallyFiniteType cokernel_quasicoherent cokernel_finiteType)
      (pointed : @PointedDevissageStage X S f F s x hl hq ht stage)
      (tail : PointedDevissageChain s stage.oneStep.Y stage.oneStep.g stage.coker
        base_locallyFiniteType cokernel_quasicoherent cokernel_finiteType pointed.y chain) :
      PointedDevissageChain s X f F hl hq ht x
        (.more stage cokernel_quasicoherent cokernel_finiteType base_locallyFiniteType chain)

/-- A complete dévissage of `F/X/S` at `x`: a complete dévissage over the image of `x` whose first
stage is a one-step dévissage at `x` and whose later stages are one-step dévissages at the
distinguished point of the smooth scheme before. The module is not zero. -/
@[stacks 05HI]
structure NonemptyCompleteDevissageAt {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X)
    [hl : LocallyOfFiniteType f] [hq : F.IsQuasicoherent] [ht : F.IsFiniteType] where
  /-- The underlying nonempty complete dévissage over the image of `x`. -/
  toNonemptyCompleteDevissage : NonemptyCompleteDevissage f F (f x)
  /-- The sequence of compatible distinguished points. -/
  pointed : PointedDevissageChain (f x) X f F hl hq ht x toNonemptyCompleteDevissage.chain

/-- A complete dévissage of `F/X/S` at `x`, or the empty dévissage if the module is zero. For a
module different from zero this is `AlgebraicGeometry.NonemptyCompleteDevissageAt`. -/
inductive CompleteDevissageAt {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X)
    [hl : LocallyOfFiniteType f] [hq : F.IsQuasicoherent] [ht : F.IsFiniteType] where
  /-- The empty dévissage of the zero module. -/
  | empty (isZero : IsZero F)
  /-- A nonempty chain of stages with compatible distinguished points. -/
  | nonempty (data : NonemptyCompleteDevissageAt f F x)

end AlgebraicGeometry

end
