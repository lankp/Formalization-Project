/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Tags.Attribute
public import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Dense subcategories and functors with dense image: the definitions

A full subcategory of a category is dense if every object is a direct summand of one of its objects.
A functor has dense image if its essential image is dense.  The characterizations are in
`FourierMukai/ForMathlib/CategoryTheory/ObjectProperty/RetractDense.lean`.

## Main definitions

* `CategoryTheory.ObjectProperty.IsRetractDense`: dense full subcategories.
* `CategoryTheory.Functor.HasRetractDenseImage`: functors with dense image.

## References

* [Lan26m] P. Lank, Definition 3.2.

## Tags

dense subcategory, direct summand, essential image
-/

@[expose] public section

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D]

/-- **Definition 3.2** (`def:dense`), subcategories: the full subcategory of the objects with
property `P` is dense if every object of the category is a direct summand of an object with
property `P`.

Source statement: "A full subcategory $\mathcal{E}$ of a triangulated category $\mathcal{B}$ is
\textbf{dense} if every object of $\mathcal{B}$ is a direct summand of an object of $\mathcal{E}$."
It is defined in every category, with retracts as the direct summands: the closure of `P` under
retracts is everything.  In a triangulated category these are the same
(`isRetractDense_iff_exists_biprod_iso`). -/
@[paper Lan26m "def:dense"]
def ObjectProperty.IsRetractDense (P : ObjectProperty C) : Prop :=
  P.retractClosure = ⊤

/-- **Definition 3.2** (`def:dense`), functors: the essential image of the functor is dense. An
exact functor is fully faithful with dense image if it is full, faithful and has this property.

Source statement: "An exact functor is \textbf{fully faithful with dense image} if it is fully
faithful and its essential image is dense." -/
@[paper Lan26m "def:dense" "(functors)"]
def Functor.HasRetractDenseImage (F : C ⥤ D) : Prop :=
  F.essImage.IsRetractDense

end CategoryTheory
