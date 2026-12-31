/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small

/-!
# Slices of an essentially small category

## Main results

* `CategoryTheory.essentiallySmall_over`: the slices of an essentially small category are
  essentially small.
-/

public section

universe w v u

namespace CategoryTheory

/-- The slices of an essentially small category are essentially small. -/
instance essentiallySmall_over {I : Type v} [Category.{w} I] [EssentiallySmall.{u} I] (i : I) :
    EssentiallySmall.{u} (Over i) :=
  inferInstanceAs (EssentiallySmall.{u} (CostructuredArrow (𝟭 I) i))

end CategoryTheory

end
