/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CohomologyBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback

/-!
# The base-change diagram for cohomology of algebraic spaces

A cartesian square of algebraic spaces over `S`

```
X' --g'--> X
|          |
f'         f
|          |
Y' --g-->  Y
```

with a quasi-coherent `𝒪_X`-module `𝓕` and its pullback `𝓕' = (g')^*𝓕` is the setting for the
comparison of the cohomology of `𝓕` and `𝓕'`.

## Main definitions

* `BaseChangeDiagram`: the square with the module `𝓕`.
* `BaseChangeDiagram.pulledBack`: the module `𝓕'` on `X'`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 02KF, 03LU, 073J
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

/-! ### Modules on an algebraic space -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The `𝒪_X`-modules of an algebraic space have enough injectives. -/
instance modules_enoughInjectives (X : AlgebraicSpaces B S hS) :
    EnoughInjectives (Modules.{u, u} B S hS X.1 X.2) :=
  enoughInjectives_modules B S hS X.1 X.2

/-- The sheaves of modules over the structure sheaf of the small étale ringed topos of an algebraic
space have enough injectives. -/
instance toposModules_enoughInjectives (X : AlgebraicSpaces B S hS) :
    EnoughInjectives (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS X).O)) :=
  enoughInjectives_modules B S hS X.1 X.2

variable {B S hS}

/-! ### The base-change diagram -/

variable (B S hS)

/-- A cartesian square of algebraic spaces over `S` with a quasi-coherent module `𝓕` on the source
`X` of the morphism `f` that is base changed. -/
@[stacks 073J "the cartesian square and its coefficient"]
structure BaseChangeDiagram where
  /-- The base change `X' = Y' ×_Y X` of `X`. -/
  X' : AlgebraicSpaces B S hS
  /-- The source of the morphism being base changed. -/
  X : AlgebraicSpaces B S hS
  /-- The base `Y'` over which `X` is being base changed. -/
  Y' : AlgebraicSpaces B S hS
  /-- The target of the morphism being base changed. -/
  Y : AlgebraicSpaces B S hS
  /-- The projection `g' : X' ⟶ X`. -/
  g' : X' ⟶ X
  /-- The base change `f' : X' ⟶ Y'` of `f`. -/
  f' : X' ⟶ Y'
  /-- The morphism `f : X ⟶ Y` being base changed. -/
  f : X ⟶ Y
  /-- The morphism `g : Y' ⟶ Y` along which `f` is being base changed. -/
  g : Y' ⟶ Y
  /-- The square is cartesian, so `X'` is the base change `Y' ×_Y X`. -/
  isPullback : IsPullback g' f' f g
  /-- The module `𝓕` on `X`. -/
  F : Modules.{u, u} B S hS X.1 X.2
  [isQuasicoherent : F.IsQuasicoherentOnSite]

namespace BaseChangeDiagram

attribute [instance] isQuasicoherent

variable {B S hS} (D : BaseChangeDiagram B S hS)

/-- The module `𝓕' = (g')^*𝓕` on `X'`. -/
@[stacks 073J "the pulled-back coefficient"]
abbrev pulledBack : Modules.{u, u} B S hS D.X'.1 D.X'.2 :=
  (modulePullback B S hS D.g').obj D.F

end BaseChangeDiagram

end AlgebraicGeometry.Space

end
