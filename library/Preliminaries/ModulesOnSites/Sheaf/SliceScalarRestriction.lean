/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SliceScalarRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RelationsKernel

/-!
# A sheaf of modules on a slice site, with its scalars spelled in the base

Fix a site `(C, J)`, a sheaf of rings `R` and an object `U`. The structure sheaf of the slice
site has two spellings: `(R.over U).obj`, which is what `SheafOfModules.free`, `kernel` and the
whole Mathlib slice API produce, and `(Over.forget U).op ⋙ R.obj`, whose value at `V` is
`R(V.left)` — the spelling in which Stacks states every sectionwise condition on the slice site,
and the one `DCAG.SheafOfModules.relationsPresheaf` uses.

The two are definitionally equal. They are nevertheless *not* interchangeable, and the failure is
sharper than a failed `rw`: for `a : R(V.left)` and `e` a section over `V` of a sheaf of modules
on the slice site, `a • e` **has no `HSMul` instance at all**, because instance synthesis runs at
`instances` transparency and will not unfold `(R.over U).obj.obj (op V)` to `R.obj.obj
(op V.left)`. So elements respell freely — `DCAG.SheafOfModules.ofCoordsOver` and `coordsOver`
of `Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover` do exactly that — while
the
module structure does not.

This file supplies the missing module structure, as a restriction of scalars along the identity.
`DCAG.SheafOfModules.overScalarsHom` is the identity morphism of presheaves of rings between
the two spellings, and `DCAG.SheafOfModules.overBase N` is
`PresheafOfModules.restrictScalars` of that morphism applied to `N`: the same presheaf of
modules, with the base spelling of the scalars. Its sections are the sections of `N`, retyped by
the pair of definitions `toOverBase` / `ofOverBase`, and the one lemma that makes the whole thing
work is `DCAG.SheafOfModules.ofOverBase_smul`, which is `rfl`.

The payoff is the isomorphism of presheaves of modules
`DCAG.SheafOfModules.relationsPresheafIso` and, through it,
`DCAG.SheafOfModules.isFiniteTypeSections_relationsPresheaf`.

## Main definitions

* `DCAG.SheafOfModules.overScalarsHom` : the identity morphism of presheaves of rings
  `(Over.forget U).op ⋙ R.obj ⟶ (R.over U).obj`.

## Main results

* `DCAG.SheafOfModules.coordsOver_smul` : taking coordinates in the base is linear.

## Implementation notes

**Why a `def` and not an `abbrev`, and why not an instance.** `overBase` must be a `def`: an
`abbrev` is reducible, so instance synthesis unfolds it and recovers the slice-spelled `Module`
instance, which is the structure one is trying to get away from. An `HSMul` or `Module` instance
for the base spelling directly on `ToType (N.val.obj (op V))` is *not* the right answer either:
at `V = Over.mk (𝟙 U)` and `N = M.over U` the carrier is `ToType (M.val.obj (op U))`, which
already carries `ModuleCat.isModule` over `R.obj.obj (op U)`, so such an instance would be a
second `Module R(U)`-structure on the same type — definitionally equal to the first and not
syntactically equal to it, i.e. a diamond. Restriction of scalars avoids this because it changes
the carrier's *spelling*: `ToType ((overBase N).obj (op V))` is a syntactically distinct type
expression, and only one `Module` instance is ever found for it.

**One spelling per statement.** Every statement here is written in a single spelling and the
boundary is crossed only in the `rfl`-lemmas `ofOverBase_toOverBase`, `toOverBase_ofOverBase`,
`ofOverBase_add`, `ofOverBase_zero`, `ofOverBase_smul`, `ofOverBase_map` and
`overScalarsHom_app_apply`, and in the three places where a term is handed across by `exact`. In
particular `coordsOver_smul` writes its scalar as `(overScalarsHom R U).app (op V) a` rather
than mixing `a : R(V.left)` with a slice-spelled product: the mixed form fails to synthesize
`HMul (ToType ((R.over U).obj.obj (op V))) (ToType (R.obj.obj (op V.left))) ?m`.

**Universes.** The bridge section leaves the module universe `w` free, independent of the ring
universe `u` and of the two site universes: nothing in it computes a target universe from the
module universe. The coordinate and relations sections are at `SheafOfModules.{u} R` with the
index type in `Type u`, which is what `SheafOfModules.free` forces and what
`Preliminaries.ModulesOnSites.Sheaf.RelationsKernel` uses. Nothing is narrowed.

**Which sheafification hypotheses.** Only slice ones, and only for the single object `U` at
hand, exactly as in `RelationsKernel`: `HasWeakSheafify (J.over U)` for the coordinates and
`HasSheafify (J.over U)` where a kernel is taken. `isFiniteTypeSections_relationsPresheaf`
additionally assumes the hypotheses of `isFiniteTypeSections_of_isFiniteType` *for the site*
`Over U`, i.e. for every object `X` of `Over U` rather than of `C`, since that is the site its
conclusion is about.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 01B4](https://stacks.math.columbia.edu/tag/01B4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules

universe u w v u'

namespace DCAG.SheafOfModules

/-! ### The identity restriction of scalars across the slice/base boundary -/

section Bridge

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- The identity morphism of presheaves of rings between the two spellings of the structure
sheaf of the slice site at `U`. -/
noncomputable def overScalarsHom (R : Sheaf J RingCat.{u}) (U : C) :
    (Over.forget U).op ⋙ R.obj ⟶ (R.over U).obj := 𝟙 _

/-- The component of `overScalarsHom R U` at `V` is the identity on `R(V.left)`. -/
@[simp]
lemma overScalarsHom_app_apply {U : C} (V : (Over U)ᵒᵖ)
    (a : ToType (R.obj.obj (op V.unop.left))) : (overScalarsHom R U).app V a = a := rfl

end Bridge

/-! ### Coordinates on a finite free sheaf of modules, over the base scalars -/

section Coords

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {U : C} [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}] {ι : Type u} [DecidableEq ι]

/-- **Taking coordinates in the base is linear**, for the base scalars acting through
`DCAG.SheafOfModules.overScalarsHom`. -/
lemma coordsOver_smul (V : Over U) (a : ToType (R.obj.obj (op V.left)))
    (e : ToType ((free (R := R.over U) ι).val.obj (op V))) (i : ι) :
    coordsOver V ((overScalarsHom R U).app (op V) a • e) i = a * coordsOver V e i :=
  ((freeProj (S := R.over U) i).val.app (op V)).hom.map_smul _ _

end Coords

end DCAG.SheafOfModules

end
