/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/Abelian/SerreClass/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Preliminaries.Tags.StacksAttribute

/-!
# Serre subcategories

## Main results

* A property of the objects of an abelian category that is closed under extensions and
  isomorphisms is closed under binary products, and under finite products if it holds for a zero
  object.

## References

* [Stacks Project, Tag 02MO](https://stacks.math.columbia.edu/tag/02MO)
* [Stacks Project, Tag 02MQ](https://stacks.math.columbia.edu/tag/02MQ)
-/

@[expose] public section

universe v u

namespace CategoryTheory.ObjectProperty

open Limits ZeroObject

variable {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C)

add_to_stacks 02MO "part 1, by `isSerreClass_iff_prop_X₂_of_exact`"
  CategoryTheory.ObjectProperty.IsSerreClass

add_to_stacks 02MQ "for the Serre class of zero objects"
  instIsSerreClassInverseImageOfPreservesFiniteLimitsOfPreservesFiniteColimits

instance [P.IsClosedUnderExtensions] [P.IsClosedUnderIsomorphisms] :
    P.IsClosedUnderBinaryProducts :=
  IsClosedUnderLimitsOfShape.mk' (fun _ ⟨F, hF⟩ ↦ P.prop_of_iso
    ((biprod.isoProd _ _).trans (HasLimit.isoOfNatIso (diagramIsoPair F)).symm)
    (prop_biprod P (hF ⟨.left⟩) (hF ⟨.right⟩)))

instance [P.ContainsZero] [P.IsClosedUnderExtensions] [P.IsClosedUnderIsomorphisms] :
    P.IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'

end CategoryTheory.ObjectProperty
