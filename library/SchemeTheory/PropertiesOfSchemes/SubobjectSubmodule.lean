/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/SubobjectSubmodule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Subobject
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultiple

/-!
# Subobjects of a sheaf of modules are its submodules

Let `M` be a sheaf of modules. Mathlib has two notions of "subobject of `M`": the categorical
`CategoryTheory.Subobject M`, an isomorphism class of monomorphisms into `M`, and
`SheafOfModules.Submodule M`, a family of submodules of the modules of sections which is stable
under restriction and whose membership condition is local. This file identifies the two, and
specialises the identification to a sheaf of modules on a scheme and to the restriction of such
a sheaf to an open subscheme.

## Implementation notes

`AlgebraicGeometry.Scheme.Modules` is a non-reducible `def` wrapping `SheafOfModules`, and
instance search runs at reducible transparency only, so it does not cross it: `Mono`, and every
instance whose implicit sheaf of modules has to be unified with an `X.Modules`, has to be
re-stated for the `SheafOfModules` reading. `AlgebraicGeometry.Scheme.Modules.mono_sheafOfModules`
and `AlgebraicGeometry.Scheme.Modules.mono_of_mono_sheafOfModules` exchange the two readings of
`Mono`, `SheafOfModules.Submodule.mono_ι` restates Mathlib's instance as a lemma, and the whole
subobject correspondence is proved for `SheafOfModules` and then *applied* to `X.Modules`:
terms unify at default transparency even though instance search and `rw` do not.

For the same reason `AlgebraicGeometry.Scheme.Modules.isIso_map_of_inv_comp` is stated over
abstract variables; rewriting the composite `e.inv ≫ j` underneath
`AlgebraicGeometry.Scheme.Modules.restrictFunctor` does not fire.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u

namespace SheafOfModules.Submodule

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {M K K' : SheafOfModules.{u} R}

/-- The inclusion of a submodule into the ambient sheaf of modules is a monomorphism. -/
lemma mono_ι (N : M.Submodule) : Mono N.ι := inferInstance

end SheafOfModules.Submodule

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {F K K' : X.Modules}

/-- A monomorphism of sheaves of modules over the structure sheaf of `X` is a monomorphism of
`𝒪ₓ`-modules. -/
lemma mono_of_mono_sheafOfModules (j : K ⟶ F)
    (h : @Mono (SheafOfModules.{u} X.ringCatSheaf) inferInstance K F j) :
    @Mono X.Modules inferInstance K F j :=
  ⟨fun g k hcomp => h.right_cancellation g k hcomp⟩

/-- The inclusion of a subsheaf of `F` is a monomorphism of `𝒪ₓ`-modules. -/
instance mono_submodule_ι (N : F.Submodule) :
    @Mono X.Modules inferInstance N.toSheafOfModules F N.ι :=
  mono_of_mono_sheafOfModules N.ι (SheafOfModules.Submodule.mono_ι N)

/-- The inclusion of a subsheaf of `F` is a monomorphism in the category of sheaves of modules
over the structure sheaf. -/
instance mono_submodule_ι' (N : F.Submodule) :
    @Mono (SheafOfModules.{u} X.ringCatSheaf) inferInstance N.toSheafOfModules F N.ι :=
  SheafOfModules.Submodule.mono_ι N

end AlgebraicGeometry.Scheme.Modules
