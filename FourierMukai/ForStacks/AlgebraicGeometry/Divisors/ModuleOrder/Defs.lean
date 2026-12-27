/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Modules.StalkSpecialization.Defs

/-!
# The order of a rational section of a module along a prime divisor

Let `W` be a normal scheme, `x` a point of codimension one and `F` a module whose stalk at `x` is
free of rank one.  An element `s ≠ 0` of the stalk of `F` at the generic point is `π ^ n g` for a
uniformizer `π` of the local ring at `x`, a generator `g` of the stalk at `x` and an integer `n`,
its order at `x`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.IsOrderAt`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (1).
-/

@[expose] public section

open Stacks.ModuleSkyscraper

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {W : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W]

/-- `s = π ^ n g`: the element `s` of the stalk of `F` at the generic point of the component of `x`
is the product of a function of order `n` at `x` and of a generator `g` of the stalk at `x`. -/
def IsOrderAt (F : W.Modules) (x : W)
    (s : (modulesStalkFunctor W (W.componentGenericPoint x).1).obj F) (n : ℤ) : Prop :=
  ∃ (g : (modulesStalkFunctor W x).obj F) (f : W.GenericFunctions),
    Submodule.span (W.presheaf.stalk x) {g} = ⊤ ∧ f (W.componentGenericPoint x) ≠ 0 ∧
      s = f (W.componentGenericPoint x) •
        specializationMap F (W.componentGenericPoint_specializes x) g ∧
      W.orderAt f x = n

end AlgebraicGeometry.Scheme.Modules
