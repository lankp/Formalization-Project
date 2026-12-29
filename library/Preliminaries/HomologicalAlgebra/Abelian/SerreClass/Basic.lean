/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/Abelian/SerreClass/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Preadditive.LeftExact
import Preliminaries.Tags.StacksAttribute

/-! # Serre subcategories and weak Serre subcategories

Stacks tag 02MO defines, for an abelian category `A`:

1. a *Serre subcategory* of `A` is a nonempty full subcategory `C` such that for every exact
   sequence `A → B → C` with `A` and `C` in `C`, also `B` is in `C`;
2. a *weak Serre subcategory* of `A` is a nonempty full subcategory `C` such that for every
   exact sequence `A₀ → A₁ → A₂ → A₃ → A₄` with `A₀, A₁, A₃, A₄` in `C`, also `A₂` is in `C`.

Full subcategories closed under isomorphism are `CategoryTheory.ObjectProperty`. Part 1 is
already in Mathlib as `CategoryTheory.ObjectProperty.IsSerreClass`, packaged as closure under
subobjects, quotients and extensions rather than as the single exactness condition above;
`CategoryTheory.ObjectProperty.isSerreClass_iff_prop_X₂_of_exact` proves the two agree, which is
tag 02MP and is what makes the `add_to_stacks` claim below auditable. The *moreover* clause of
02MP — a Serre subcategory is abelian and the inclusion is exact — is not formalized here.

Part 2 has no counterpart in Mathlib; `CategoryTheory.ObjectProperty.IsWeakSerreClass` is defined
in `Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak`.
-/

@[expose] public section

universe v u

namespace CategoryTheory.ObjectProperty

open Limits ZeroObject

variable {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C)

add_to_stacks 02MO "part 1, packaged as closure under subobjects, quotients and extensions;
`isSerreClass_iff_prop_X₂_of_exact` identifies this with the definition in the Stacks project."
  CategoryTheory.ObjectProperty.IsSerreClass

add_to_stacks 02MQ "the objects killed by an exact functor are `Functor.kernel F`, which is by
definition the inverse image along `F` of the Serre class of zero objects. So the tag is the
composition of this instance with `instIsSerreClassIsZero`, and needs no proof of its own:
`inferInstance` closes it. As for 02MO, `isSerreClass_iff_prop_X₂_of_exact` is what makes
`IsSerreClass` the Stacks notion here."
  instIsSerreClassInverseImageOfPreservesFiniteLimitsOfPreservesFiniteColimits

/-- A binary product is an extension: `0 → X → X ⊞ Y → Y → 0` is split short exact. Stated for
closure under extensions rather than for `IsSerreClass`, so that it serves weak Serre classes
(which are not closed under subobjects) as well. -/
instance [P.IsClosedUnderExtensions] [P.IsClosedUnderIsomorphisms] :
    P.IsClosedUnderBinaryProducts :=
  IsClosedUnderLimitsOfShape.mk' (fun _ ⟨F, hF⟩ ↦ P.prop_of_iso
    ((biprod.isoProd _ _).trans (HasLimit.isoOfNatIso (diagramIsoPair F)).symm)
    (prop_biprod P (hF ⟨.left⟩) (hF ⟨.right⟩)))

instance [P.ContainsZero] [P.IsClosedUnderExtensions] [P.IsClosedUnderIsomorphisms] :
    P.IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'

end CategoryTheory.ObjectProperty
