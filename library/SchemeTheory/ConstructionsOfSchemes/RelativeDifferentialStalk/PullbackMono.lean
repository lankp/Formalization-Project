/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeDifferentialStalk/PullbackMono.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-!
# Composing a pullback square with a monomorphism

A commutative square

```
P --fst--> X
|          |
snd        f
|          |
v          v
Y --g----> Z
```

which is a pullback remains one after composing both of its bottom-right arrows with a single
monomorphism `m : Z ⟶ W`, and conversely.

## Main results

* `CategoryTheory.IsPullback.of_comp_mono`: the converse — if the enlarged square is a pullback
  then so is the original one, the commutativity of the original one being taken as a
  hypothesis.
* `CategoryTheory.IsPullback.of_comp_mono'`: the same converse with no commutativity hypothesis
  at all.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

/-- If the square with sides `fst`, `snd`, `f`, `g` commutes, `m` is a monomorphism and the square
with sides `fst`, `snd`, `f ≫ m`, `g ≫ m` is a pullback, then the square with sides `fst`, `snd`,
`f`, `g` is a pullback. -/
public theorem IsPullback.of_comp_mono {P X Y Z W : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} {m : Z ⟶ W} [Mono m] (w : fst ≫ f = snd ≫ g)
    (h : IsPullback fst snd (f ≫ m) (g ≫ m)) : IsPullback fst snd f g where
  w := w
  isLimit' :=
    ⟨PullbackCone.IsLimit.mk w
      (fun s => h.lift s.fst s.snd (by
        rw [← Category.assoc, ← Category.assoc, s.condition]))
      (fun s => h.lift_fst _ _ _) (fun s => h.lift_snd _ _ _)
      (fun s u hu₁ hu₂ =>
        h.hom_ext (hu₁.trans (h.lift_fst _ _ _).symm) (hu₂.trans (h.lift_snd _ _ _).symm))⟩

/-- If `m` is a monomorphism and the square with sides `fst`, `snd`, `f ≫ m`, `g ≫ m` is a
pullback, then the square with sides `fst`, `snd`, `f`, `g` is a pullback. -/
public theorem IsPullback.of_comp_mono' {P X Y Z W : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (m : Z ⟶ W) [Mono m] (h : IsPullback fst snd (f ≫ m) (g ≫ m)) :
    IsPullback fst snd f g :=
  IsPullback.of_comp_mono ((cancel_mono m).mp (by simpa only [Category.assoc] using h.w)) h

end CategoryTheory

end
