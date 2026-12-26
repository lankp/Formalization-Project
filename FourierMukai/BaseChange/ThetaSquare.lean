/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.BaseChange.Cube
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModuleAdjunction

/-!
# `θ_□` on `D(𝒪)` is AxiomMath's base change map of Stacks 07A7

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §7.2
(`sec:base_change_morphisms`), **Lemma-Definition 7.13** (`def:upper_star_lower_star_bc`): the
`^*`-`_*` base change map `θ_□ : Lg^* Rf_* ⟶ Rf'_* L(g')^*` of a commutative square
`g' ≫ f = f' ≫ g` of algebraic spaces.  Here `θ_□` is `PullPushData.theta`
(`FourierMukai/CategoricalPreliminaries/Mates/BaseChange.lean`) of the pullback pseudofunctor of
algebraic spaces (`pullPseudofunctor B S hS`, `FourierMukai/BaseChange/PullComp.lean`).

`FourierMukai/BaseChange/Cube.lean` (`theta_app_eq_baseChangeMap`) states the same for
`tensorPullPushData`.

## Main results

This file identifies it with AxiomMath's base change map (Stacks 07A7), **named by AxiomMath's own
declarations**, on all of `D(𝒪_X)`:

* `theta_eq_smallEtaleDerivedBaseChangeSquare`: as natural transformations,
  `θ_□ = smallEtaleDerivedBaseChangeSquare B S hS f g f' g' w`.
* `theta_app_eq_smallEtaleDerivedModuleBaseChangeMap`: componentwise,
  `θ_□(E) = smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w E`.

## Implementation notes

### Why the statements are spelled this way

The kernel compares two applications of a structure projection (`NatTrans.app`, `Functor.obj`,
`≫`, `⟶`) whose arguments are not syntactically equal by reducing the structures to weak head
normal form; for functors and natural transformations of AxiomMath's derived categories this does
not terminate in practice.  So the identification is proved as an equality of natural
transformations (closed terms, compared by unfolding definitions lazily), and the componentwise
statement is its image under `fun t ↦ t.app E`.  The left-hand sides are spelled
`(pullPseudofunctor B S hS).toPullPushData.theta sq`, which is syntactically what an instance of
a lemma about an abstract `PullPseudofunctor` (e.g. `PullPseudofunctor.Restriction.theta_app_hom`)
produces.

The proofs use AxiomMath's `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_eq`: the
two spellings of the composition isomorphism of Stacks 0D6D agree.

## References

* [GL26] Lemma-Definition 7.13.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07A7, 0D6D.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- **`θ_□` is AxiomMath's base change square** (GL26 Lemma-Definition 7.13,
`def:upper_star_lower_star_bc`; Stacks 07A7): for a commutative square `g' ≫ f = f' ≫ g` of
algebraic spaces (Mathlib's `CommSq f' g' g f`), the base change map
`θ_□ : Rf_* ⋙ Lg^* ⟶ L(g')^* ⋙ Rf'_*` of the pullback pseudofunctor of algebraic spaces is
AxiomMath's `smallEtaleDerivedBaseChangeSquare`, as natural transformations of functors
`D(𝒪_X) ⥤ D(𝒪_{Y'})`.  The proof uses the agreement of AxiomMath's two spellings of Stacks 0D6D. -/
theorem theta_eq_smallEtaleDerivedBaseChangeSquare
    (sq : CommSq f' g' g f) (w : g' ≫ f = f' ≫ g) :
    (pullPseudofunctor B S hS).toPullPushData.theta sq =
      smallEtaleDerivedBaseChangeSquare B S hS f g f' g' w :=
  (theta_eq_mate sq).trans ((mate_lam_eq sq w).trans (twoSquare_eq_mate w).symm)

/-- `θ_□(E)` of `pullPushData` is AxiomMath's base change map (Stacks 07A7). -/
theorem theta_pullPushData_app_eq_baseChangeMap (sq : CommSq f' g' g f) (w : g' ≫ f = f' ≫ g)
    (E : D B S hS X) :
    ((pullPushData B S hS).theta sq).app E =
      smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w E :=
  have h : (pullPushData B S hS).theta sq = (pullPseudofunctor B S hS).toPullPushData.theta sq :=
    rfl
  congrArg (fun t ↦ NatTrans.app t E)
    (h.trans (theta_eq_smallEtaleDerivedBaseChangeSquare sq w))

/-- **`θ_□(E)` is AxiomMath's base change map** (GL26 Lemma-Definition 7.13,
`def:upper_star_lower_star_bc`; Stacks 07A7): the component at `E ∈ D(𝒪_X)` of the base change map
of the pullback pseudofunctor of algebraic spaces is `smallEtaleDerivedModuleBaseChangeMap B S hS f
g f' g' w E : Lg^* Rf_* E ⟶ Rf'_* L(g')^* E`.  The proof uses the agreement of AxiomMath's two
spellings of Stacks 0D6D. -/
theorem theta_app_eq_smallEtaleDerivedModuleBaseChangeMap
    (sq : CommSq f' g' g f) (w : g' ≫ f = f' ≫ g) (E : D B S hS X) :
    ((pullPseudofunctor B S hS).toPullPushData.theta sq).app E =
      smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w E :=
  congrArg (fun t ↦ NatTrans.app t E) (theta_eq_smallEtaleDerivedBaseChangeSquare sq w)

end FourierMukai.BaseChange
