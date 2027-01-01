/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.Mates.BaseChange
public import TriangulatedCategories.Mates.TensorPullPush

/-!
# Example: constant pullbacks, pushforwards and tensor products

A monoidal category attached to every space is an example of the data of pullbacks, pushforwards and
tensor products (`TensorPullPushData`) from which the integral transforms of a cube of fibre
products (`FMCube`) and their base change morphisms are formed.

## Main definitions

* `DCAG.Examples.constTensorPullPushData`: a monoidal category as constant data.

## References

* [GL26] Setup 2.20.
-/

@[expose] public section

universe v u v₁ u₁

namespace DCAG.Examples

open CategoryTheory DCAG.BaseChange.FMCube DCAG.CategoricalPreliminaries

/-- A monoidal category `C` attached to every object of a category `S`, with the identity functors
as pullbacks and pushforwards and with the tensor product of `C`. -/
def constTensorPullPushData (S : Type u) [Category.{v} S] (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] : TensorPullPushData.{v, u, v₁, u₁} S where
  toPullPushData := constPullPushData S C
  tensor _ := MonoidalCategory.curriedTensor C
  pullTensor _ := Iso.refl _

end DCAG.Examples
