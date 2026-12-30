/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/Representability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: split in two; reduced to the declarations that this library needs; names of
modules.
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import SchemeTheory.AlgebraicCurves.PrescribedLowCohomologyBaseChange

/-!
# Twisting an invertible module to a normalized one
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.PicardFunctor

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  [IsCurve k (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]

variable (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)

/-- **The conclusion of [Stacks, Tag 0B9Y]** for the curve `X`: every invertible module on a base
change `X_K` to a field extension is twisted, by an invertible module on `X`, to one with
`dim H⁰ = 1` and `H¹ = 0`. -/
def TwistToNormalized : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] {X' : Scheme.{u}} (f' : X' ⟶ Spec (.of K))
    (p : X' ⟶ X), IsPullback p f' (B.inclusion.map f)
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) →
    ∀ (L : X'.Modules), DCAG.Ample.IsInvertibleModule X' L →
      ∃ L₀ : X.Modules, DCAG.Ample.IsInvertibleModule X L₀ ∧
        Module.finrank K (cohomologyOverField K f' (baseChangeTwist p L L₀) 0) = 1 ∧
        Module.finrank K (cohomologyOverField K f' (baseChangeTwist p L L₀) 1) = 0

end DCAG.PicardFunctor
