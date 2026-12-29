/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedSections/FreeYonedaSectionsUnivLE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedSections.FreeYonedaSections

/-!
# The free abelian sheaf on a representable, in a coefficient universe of its own

Let `C` be a site with `C : Type u` and `Category.{v} C`. The free abelian sheaf on the
representable presheaf at `U : C`, and with it sheaf cohomology `H^p(U, -)`, are available in
Mathlib and in `DerivedSections/FreeYonedaSections.lean` only with the **coefficient universe
pinned to the universe of the homs of the site**: `Sheaf.cohomologyPresheafFunctor` is built from
`yoneda ⋙ (whiskeringRight _ _ _).obj AddCommGrpCat.free`, and `yoneda : C ⥤ Cᵒᵖ ⥤ Type v` forces
`AddCommGrpCat.free : Type v ⥤ AddCommGrpCat.{v}`, hence coefficients `AddCommGrpCat.{v}`.

That pinning is not avoidable by instance search, and it is the obstruction encountered in the
derived clause of [Stacks, Tag 0DCU]: there the site is `Opens X` for `X : TopCat.{u}`, so
`v = u`, while the coefficients the clause quantifies over are `AddCommGrpCat.{max (u + 1) v}`.
Writing one of those sheaves where the pinned theory wants its sheaf is a universe error, not a
reducibility failure:

```
Application type mismatch: J has type
  Sheaf.{u, max (u+1) v, u, max (u+2) (v+1)} (Opens.grothendieckTopology X.obj) AddCommGrpCat
but is expected to have type
  Sheaf.{u, u, u, u+1} (Opens.grothendieckTopology X.obj) AddCommGrpCat
```

This file removes the pinning, by replacing `yoneda` with Mathlib's
`CategoryTheory.uliftYoneda.{t} : C ⥤ Cᵒᵖ ⥤ Type (max t v)` throughout. The coefficient universe
becomes `max v t` with `t` free, so any coefficient universe dominating the homs of the site is
reachable; no `UnivLE` instance is involved, and at `t := v` the constructions are isomorphic to
the pinned ones by `freeYonedaIso` below, so nothing is weakened.

## Main definitions

All in the namespace `DCAG.Cohomology.FreeYonedaUnivLE`.

* `freeYoneda`: the free abelian sheaf on a representable, as a functor
  `C ⥤ Sheaf J AddCommGrpCat.{max v t}`.
* `sectionsEquiv`, `sectionsAddEquiv`: morphisms out of it are the sections, as a bijection and
  as an isomorphism of abelian groups.
* `cohomologyPresheafFunctor`, `cohomologyPresheaf`: the cohomology presheaf of an abelian sheaf
  with coefficients in `max v t` and `Ext`-groups in a third universe `w'`, i.e.
  `Sheaf.cohomologyPresheafFunctor` with the coefficient universe freed.
* `freeYonedaIso`: at `t := v` this theory agrees, up to isomorphism, with the pinned one of
  `DerivedSections/FreeYonedaSections.lean`.

## Main results

* `sectionsEquiv_naturality`, `sectionsEquiv_naturality_left`, `sectionsEquiv_eq_app_gen` and
  their `Ext` counterparts: naturality of these identifications in the sheaf and in the
  representable.

## Implementation notes

The names repeat those of `DerivedSections/FreeYonedaSections.lean` in a namespace of their own
rather than shadowing them, because the two theories are both in scope in the files that compare
them; a file wanting the general one opens `DCAG.Cohomology.FreeYonedaUnivLE`.

`cohomologyPresheafIsoSections` is stated in a section specialising the `Ext` universe `w'` to the
coefficient universe `max v t`. It has to be: it is an isomorphism of `AddCommGrpCat.{w'}`-valued
presheaves with an `AddCommGrpCat.{max v t}`-valued one, so the two universes cannot differ there.
Everything above it is stated with `w'` free.

## References

* [Stacks Project, Tag 09V3](https://stacks.math.columbia.edu/tag/09V3)
* [Stacks Project, Tag 0DCU](https://stacks.math.columbia.edu/tag/0DCU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Abelian

namespace DCAG.Cohomology.FreeYonedaUnivLE

universe w' t v u

noncomputable section

variable {C : Type u} [Category.{v} C]

section

variable (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{max v t}]

/-- **The free abelian sheaf on a representable presheaf of sets, in any coefficient universe
dominating the homs of the site.** This is `DCAG.Cohomology.FreeYoneda.freeYoneda` with
`yoneda` replaced by `uliftYoneda.{t}`, which is what frees the coefficients from
`AddCommGrpCat.{v}`. -/
abbrev freeYoneda : C ⥤ Sheaf J AddCommGrpCat.{max v t} :=
  uliftYoneda.{t} ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙ presheafToSheaf J _

end

variable {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{max v t}]

/-- Morphisms out of the free abelian sheaf on `U` are the sections over `U`. -/
def sectionsEquiv (U : C) (F : Sheaf J AddCommGrpCat.{max v t}) :
    ((freeYoneda.{t} J).obj U ⟶ F) ≃ ToType (F.obj.obj (op U)) :=
  ((sheafificationAdjunction J AddCommGrpCat.{max v t}).homEquiv _ _).trans
    (((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv _ _).trans uliftYonedaEquiv.{t})

/-- `sectionsEquiv` as an isomorphism of abelian groups. -/
def sectionsAddEquiv (U : C) (F : Sheaf J AddCommGrpCat.{max v t}) :
    ((freeYoneda.{t} J).obj U ⟶ F) ≃+ ToType (F.obj.obj (op U)) where
  toEquiv := sectionsEquiv U F
  map_add' f g := by
    let q : ((((Functor.whiskeringRight Cᵒᵖ (Type max v t) AddCommGrpCat.{max v t}).obj
          AddCommGrpCat.free).obj (uliftYoneda.{t}.obj U)) ⟶
        (sheafToPresheaf J AddCommGrpCat.{max v t}).obj F) → ToType (F.obj.obj (op U)) := fun k ↦
      uliftYonedaEquiv.{t} ((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv _ _ k)
    exact congrArg q ((sheafificationAdjunction J AddCommGrpCat.{max v t}).homAddEquiv_add _ _ f g)

/-- `sectionsEquiv` is natural in the sheaf: composing with `β : F ⟶ G` corresponds to applying
`β` to sections over `U`. -/
theorem sectionsEquiv_naturality (U : C) {F G : Sheaf J AddCommGrpCat.{max v t}}
    (α : (freeYoneda.{t} J).obj U ⟶ F) (β : F ⟶ G) :
    sectionsEquiv U G (α ≫ β) = β.hom.app (op U) (sectionsEquiv U F α) := by
  dsimp only [sectionsEquiv, Equiv.trans_apply]
  rw [(sheafificationAdjunction J AddCommGrpCat.{max v t}).homEquiv_naturality_right]
  rfl

section Ext

variable [HasExt.{w'} (Sheaf J AddCommGrpCat.{max v t})]

variable (J) in
/-- **The cohomology-presheaf bifunctor with the coefficient universe freed.** This is
`CategoryTheory.Sheaf.cohomologyPresheafFunctor` built on `freeYoneda` rather than on
`yoneda ⋙ AddCommGrpCat.free`, so that its coefficients are `AddCommGrpCat.{max v t}` instead of
`AddCommGrpCat.{v}`. -/
def cohomologyPresheafFunctor (n : ℕ) :
    Sheaf J AddCommGrpCat.{max v t} ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{w'} :=
  Functor.flip (Functor.op (freeYoneda.{t} J) ⋙ extFunctor n)

/-- The presheaf `U ↦ H^n(U, F)`, with the coefficient universe freed. -/
abbrev cohomologyPresheaf (F : Sheaf J AddCommGrpCat.{max v t}) (n : ℕ) :
    Cᵒᵖ ⥤ AddCommGrpCat.{w'} :=
  (cohomologyPresheafFunctor.{w', t} J n).obj F

end Ext

section Pinned

/-- **At `t := v` this theory is the pinned one.** The free abelian sheaf built on
`uliftYoneda.{v}` is isomorphic to the one built on `yoneda`, so no statement proved with the
freed coefficient universe is weaker than its pinned counterpart in
`DerivedSections/FreeYonedaSections.lean`. -/
def freeYonedaIso (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v}] :
    freeYoneda.{v} J ≅ DCAG.Cohomology.FreeYoneda.freeYoneda J :=
  Functor.isoWhiskerRight uliftYonedaIsoYoneda.{v} _

end Pinned

end

end DCAG.Cohomology.FreeYonedaUnivLE

end
