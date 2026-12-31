/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeDifferentialStalk/PullbackMono.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Composing a pullback square with a monomorphism

A square

```
P --fst--> X
|          |
snd        f
|          |
v          v
Y --g----> Z
```

is a pullback if and only if it is one after composing `f` and `g` with a monomorphism `m : Z ⟶ W`.

## Main results

* `CategoryTheory.IsPullback.of_comp`: If the square with sides `fst`, `snd`, `f`, `g` commutes and
  the square with sides `fst`, `snd`, `f ≫ m`, `g ≫ m` is a pullback for a morphism `m`, then the
  square with sides `fst`, `snd`, `f`, `g` is a pullback.
* `CategoryTheory.IsPullback.of_comp_mono'`: If `m` is a monomorphism and the square with sides
  `fst`, `snd`, `f ≫ m`, `g ≫ m` is a pullback, then the square with sides `fst`, `snd`, `f`, `g` is
  a pullback.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

/-- If the square with sides `fst`, `snd`, `f`, `g` commutes and the square with sides `fst`, `snd`,
`f ≫ m`, `g ≫ m` is a pullback, then the square with sides `fst`, `snd`, `f`, `g` is a pullback. -/
theorem IsPullback.of_comp {P X Y Z W : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} {m : Z ⟶ W} (w : fst ≫ f = snd ≫ g)
    (h : IsPullback fst snd (f ≫ m) (g ≫ m)) : IsPullback fst snd f g where
  w := w
  isLimit' :=
    ⟨PullbackCone.IsLimit.mk w
      (fun s ↦ h.lift s.fst s.snd (by
        rw [← Category.assoc, ← Category.assoc, s.condition]))
      (fun s ↦ h.lift_fst _ _ _) (fun s ↦ h.lift_snd _ _ _)
      (fun s u hu₁ hu₂ ↦
        h.hom_ext (hu₁.trans (h.lift_fst _ _ _).symm) (hu₂.trans (h.lift_snd _ _ _).symm))⟩

/-- If `m` is a monomorphism and the square with sides `fst`, `snd`, `f ≫ m`, `g ≫ m` is a
pullback, then the square with sides `fst`, `snd`, `f`, `g` is a pullback. -/
theorem IsPullback.of_comp_mono' {P X Y Z W : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (m : Z ⟶ W) [Mono m] (h : IsPullback fst snd (f ≫ m) (g ≫ m)) :
    IsPullback fst snd f g :=
  IsPullback.of_comp ((cancel_mono m).mp (by simpa only [Category.assoc] using h.w)) h

end CategoryTheory
