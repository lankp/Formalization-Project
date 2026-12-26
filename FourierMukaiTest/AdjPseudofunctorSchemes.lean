/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CategoricalPreliminaries.Mates.AdjPseudofunctor
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Non-vacuity: the adjoint pair of pseudofunctors of sheaves of modules on schemes

Mathlib's pseudofunctor `AlgebraicGeometry.Scheme.Modules.pseudofunctor` from `Schemeᵒᵖ` to
`Adj Cat`, which sends a scheme `X` to the category of sheaves of `𝒪_X`-modules and a morphism
`f` to the adjunction `f^* ⊣ f_*`, gives by `PullPushData.ofPseudofunctor` an adjoint pair of
pseudofunctors `(^*, _*)` on the category of schemes in the sense of [GL26, Remark 7.23 (1)]:
the notion and its comparison with Mathlib's have an instance in which the functors are not
identities.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

public section

open AlgebraicGeometry CategoryTheory FourierMukai.CategoricalPreliminaries

universe u

/-- The adjoint pair `(^*, _*)` of sheaves of modules on schemes. -/
noncomputable example : PullPushData.{u, u + 1, u, u + 1} Scheme.{u} :=
  PullPushData.ofPseudofunctor Scheme.Modules.pseudofunctor

/-- The pullback functors of the adjoint pair `(^*, _*)` of sheaves of modules on schemes are
Mathlib's pullbacks of sheaves of modules. -/
example {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (PullPushData.ofPseudofunctor Scheme.Modules.pseudofunctor).pull f =
      Scheme.Modules.pullback f :=
  rfl

/-- The pushforward functors of the adjoint pair `(^*, _*)` of sheaves of modules on schemes are
Mathlib's pushforwards of sheaves of modules. -/
example {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (PullPushData.ofPseudofunctor Scheme.Modules.pseudofunctor).push f =
      Scheme.Modules.pushforward f :=
  rfl

/-- The pseudofunctor into `Adj Cat` of the adjoint pair `(^*, _*)` of sheaves of modules on
schemes is Mathlib's `Scheme.Modules.pseudofunctor`. -/
example :
    (PullPushData.ofPseudofunctor Scheme.Modules.pseudofunctor.{u}).toPseudofunctor =
      Scheme.Modules.pseudofunctor :=
  PullPushData.toPseudofunctor_ofPseudofunctor _
