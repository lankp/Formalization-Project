/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleChartCorrespondenceComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback

/-!
# Composition of linear maps of sections along a morphism of algebraic spaces

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of algebraic spaces over a scheme `S` contained in
a big fppf site `B`.  `AlgebraicGeometry.Space.ModuleFMap`
(`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleModuleImageData.lean`)
is a linear map of
sections along a morphism, and `AlgebraicGeometry.Space.modulePushforwardHomEquiv`
(`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ModuleChartCorrespondence.lean`)
is the module-level
chart correspondence of Stacks 03G4 identifying them with morphisms of modules into the direct
image.  This file composes them, and reduces the two composition fields of
`AlgebraicGeometry.Space.ModuleImageData` to a single owed declaration; see the implementation
notes for exactly what is still owed and why.

**Why the set-level composition does not suffice.**
`AlgebraicGeometry.Space.FMap.comp`
(`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ChartCorrespondenceComp.lean`)
composes `f`-maps of
sheaves of *sets*, and its chart formula `AlgebraicGeometry.Space.FMap.comp_app` holds only on
the chart diagrams over `f ≫ g` that factor through an étale scheme chart of `Y`.  A
`AlgebraicGeometry.Space.ModuleFMap` demands additivity and semilinearity at *every* chart
diagram, so a composite of linear maps of sections cannot be assembled from the set-level
composite together with the chart formula.  The composite is built instead by *module-level
transport*: carry both linear maps across the module chart correspondence, compose the two
morphisms of modules, transport the result along the composition comparison
`AlgebraicGeometry.Space.modulePushforwardCompIso'` of the direct images, and carry it back.
Every field of the resulting `AlgebraicGeometry.Space.ModuleFMap` is then supplied by the chart
correspondence, at every chart diagram, with no factorization hypothesis anywhere.

## Main definitions

* `AlgebraicGeometry.Space.modulePushforwardComp` is the composition comparison
  `AlgebraicGeometry.Space.modulePushforwardCompIso'` of Stacks 03LU, restated for
  `AlgebraicGeometry.Space.modulePushforward` — the functor that carries the Stacks 03LU
  direct-image tag — rather than for the direct image of modules of the morphism of ringed
  topoi.  The two functors are equal by
  `AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward`, so this is a
  transport along that equality and not a second comparison.
* `AlgebraicGeometry.Space.moduleFMapHomComp` is the morphism of modules into the direct image
  along `f ≫ g` attached to a linear map of sections along `g` and one along `f`: the two
  morphisms of modules the chart correspondence attaches to them, composed, followed by the
  composition comparison.
* `AlgebraicGeometry.Space.counitCompIso` is the isomorphism of the direct image along `g` of a
  functor satisfying the chartwise universal property of the direct image along `f` with the
  direct image along `f ≫ g`, and
  `AlgebraicGeometry.Space.modulePushforwardCounitCompEquiv` the bijection of linear maps of
  sections it induces, which by
  `AlgebraicGeometry.Space.modulePushforwardCounitCompEquiv_apply` is composition with the
  counit.
* `AlgebraicGeometry.Space.presentationOfEquiv` builds a
  `AlgebraicGeometry.Space.ModulePushforwardPresentation` out of the universal correspondence
  alone, taking the counit to be its value at the identity.  It exists because assembling the
  composite presentation from the counit directly does not pass the kernel; see the
  implementation notes.
* `AlgebraicGeometry.Space.ModulePushforwardPresentation.natIso` upgrades
  `AlgebraicGeometry.Space.ModulePushforwardPresentation.objIso` to an isomorphism of functors.

## Implementation notes

The whole file rests on two naturality properties of the module chart correspondence, both
immediate from its description: `AlgebraicGeometry.Space.modulePushforwardHomFMap_precomp`
says that precomposing a morphism of modules into the direct image precomposes the linear map of
sections, which is definitional, and
`AlgebraicGeometry.Space.modulePushforwardHomFMap_comp_map` says that postcomposing with the
direct image of a morphism of modules postcomposes it, which is
`AlgebraicGeometry.Space.modulePushforwardCounitApp_map`, naturality of the counit.  Everything
else is those two transported across the bijection and the composition comparison.

The three functoriality lemmas for `AlgebraicGeometry.Space.ModuleFMap.comp` carry their
hypothesis as an equation on components rather than taking a `precomp`/`postcomp` operation on
`AlgebraicGeometry.Space.ModuleFMap` as input.  That is deliberate: the fields of
`AlgebraicGeometry.Space.ModulePushforwardPresentation` are stated on components, so the
component form is what the consumers have in hand, and no further operation on linear maps of
sections has to be defined.

`AlgebraicGeometry.Space.modulePushforwardCounitCompEquiv` is stated for an arbitrary functor
`P` satisfying the universal property of the direct image along `f`, not only for
`AlgebraicGeometry.Space.modulePushforward` itself; that generality is what lets the composite
presentation apply to a value of `AlgebraicGeometry.Space.ModuleImageData` whose `pushforward`
field is some other model of the direct image.  The passage from `P` to
`AlgebraicGeometry.Space.modulePushforward` is
`AlgebraicGeometry.Space.ModulePushforwardPresentation.objIso` against
`AlgebraicGeometry.Space.modulePushforwardPresentation`, so no choice is made.

**What is still owed, and why.**  One declaration, whose statement and whose four inputs are all
here:

```
noncomputable def ModulePushforwardPresentation.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    {P : Modules.{u, u} B S hS X.1 X.2 ⥤ Modules.{u, u} B S hS Y.1 Y.2}
    {Pg : Modules.{u, u} B S hS Y.1 Y.2 ⥤ Modules.{u, u} B S hS Z.1 Z.2}
    (hP : ModulePushforwardPresentation B S hS f P)
    (hPg : ModulePushforwardPresentation B S hS g Pg) :
    ModulePushforwardPresentation B S hS (f ≫ g) (P ⋙ Pg) :=
  presentationOfEquiv B S hS (compHomEquiv B S hS f g hP hPg)
    (compHomEquiv_comp B S hS f g hP hPg)
    (fun a d s ↦ compHomEquiv_map B S hS f g hP hPg a d s)
```

This *elaborates* in 2.4 s — but the **kernel** then rejects it with
`(kernel) deterministic timeout` after about 45 s, against a 2.3 s positive control.  Assembling
the presentation field by field from the four components above fails the same way, at 45 s.
Seven further formulations — wrapping the counit in a structure literal, naming
every component, giving the composite functor and morphism explicitly — each leave it
unchanged.

**The obstruction is structural and not a budget; a raise does not remove it.**  At ten
times the default budget the kernel still reports `(kernel) deterministic timeout`, after 473 s,
and with the budget unbounded there is no verdict after 1000 s.  Raising the budget converts a
timeout into non-termination, so nothing is bought by raising it.

**What the kernel is doing.**  The claim that every argument has as its type exactly
the parameter type *syntactically* is false, and that is the whole story.  The first structural
difference between an argument's inferred type and the parameter type it is checked against is a
**proof term**: the algebraic-space witness `X.2`, spelt
`CategoryTheory.ObjectProperty.FullSubcategory.property` in the argument's type and as a lifted
auxiliary theorem `<the declaration>._proof_1` in the parameter type.  Lean lifts proofs nested
in the *value* of a `def` into auxiliary theorems (`Lean.Meta.abstractNestedProofs`), and
`AlgebraicGeometry.Space.Modules` takes that witness as an argument, so the implicit functor
argument `P ⋙ Pg` of the application carries the lifted copy while each argument's own type
carries `X.2`.  The two are equal but not syntactically equal, so the kernel's structural
shortcut fails and the comparison becomes a full `isDefEq`, which reaches
`AlgebraicGeometry.Space.modulePushforwardCompIso'` and the comparison equivalence of Stacks 03G1,
whose inverse is `CategoryTheory.Functor.objPreimage`, a `Classical.choose`, and diverges there.
That divergence is the one the implementation notes of
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleModuleCompIso.lean`
record from the other side:
it is the symptom, and the lifted proof is the cause.

The bisection that localizes it, each figure against the same 2.3 s control: all three
arguments free, 2.4 s; the morphism and the functor instantiated to `f ≫ g` and `P ⋙ Pg` with the
correspondence still a free variable, 2.4 s; the correspondence alone instantiated to
`AlgebraicGeometry.Space.compHomEquiv`, with *both* proof arguments free, timeout at 47 s; the
same with that correspondence eta-expanded, timeout at 45 s; the eta-reduced partial application
on its own, with no `AlgebraicGeometry.Space.presentationOfEquiv`, 2.3 s.  Consistently with the
diagnosis, `AlgebraicGeometry.Space.presentationOfEquiv` applied to
`AlgebraicGeometry.Space.modulePushforwardHomEquiv` — where the functor argument is a constant
applied to variables, so no proof is lifted — reproduces
`AlgebraicGeometry.Space.modulePushforwardPresentation` in 2.5 s.

**The route that follows, with no `set_option` and no change upstream.**  The proof lift
runs on definitions and not on theorems, so stating the existence first costs nothing:

```
theorem exists_comp (hP : ModulePushforwardPresentation B S hS f P)
    (hPg : ModulePushforwardPresentation B S hS g Pg) :
    ∃ hc : ModulePushforwardPresentation B S hS (f ≫ g) (P ⋙ Pg),
      hc.homEquiv = compHomEquiv B S hS f g hP hPg :=
  ⟨presentationOfEquiv B S hS (compHomEquiv B S hS f g hP hPg)
    (compHomEquiv_comp B S hS f g hP hPg)
    (fun a d s ↦ compHomEquiv_map B S hS f g hP hPg a d s), rfl⟩
```

That, together with `(exists_comp …).choose` as the presentation and `(exists_comp …).choose_spec`
pinning its universal correspondence to `AlgebraicGeometry.Space.compHomEquiv` on the nose,
elaborates and passes the kernel in 2.4 s.  With it, `compositionPresentation` is the `.choose`
and `composition` is
`AlgebraicGeometry.Space.ModulePushforwardPresentation.compositionComparison` applied to it.
Not proved, only inferred: the `counit` field is
determined by `homEquiv` through `homEquiv_apply` at the identity, so the `.choose` is a choice
from a singleton.

**It is not formalized here, and the tag does not ask for it.**  Stacks 03LU is an `equation` in the
source — the display of the two functors `f^*` and `f_*`, whose covering set is
`AlgebraicGeometry.Space.modulePullback` and `AlgebraicGeometry.Space.modulePushforward`, both
tagged — so neither composition field of `AlgebraicGeometry.Space.ModuleImageData` is required by
it.  The route above would add three declarations, one of them a definition.

**Why there is no chart formula here, and where there is one.**  The chart formula for the
composite comes from identifying the underlying `AlgebraicGeometry.Space.FMap` of the composite
with `AlgebraicGeometry.Space.FMap.comp`, after which
`AlgebraicGeometry.Space.FMap.comp_app` applies verbatim.  By
`AlgebraicGeometry.Space.FMap.comp_unique` that identification is one equation of homomorphisms
of sheaves of sets, and by
`AlgebraicGeometry.Space.moduleFMapSetHom_modulePushforwardHomFMap` its left side is the
underlying map of `AlgebraicGeometry.Space.moduleFMapHomComp`.

**That programme has been carried out, in another file and for a composite whose comparison of
direct images is a parameter.**
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ModuleFMapCompChartFormula.lean`
defines
`AlgebraicGeometry.Space.ModuleFMap.compOfIso` — the same composite with the comparison `ι`
given as an argument rather than fixed — and proves `AlgebraicGeometry.Space.toFMap_compOfIso`,
the identification with
`AlgebraicGeometry.Space.FMap.comp`, and `AlgebraicGeometry.Space.ModuleFMap.compOfIso_app`, the
chart formula, from one hypothesis on `ι`: that `ι` is the geometric comparison of Stacks 03G2,
part (3), on underlying sheaves of sets.  For the comparison of Stacks 03LU in the form
`AlgebraicGeometry.Space.modulePushforwardCompIso` that hypothesis is
`AlgebraicGeometry.Space.moduleSheafFunctor_map_modulePushforwardCompIso_hom_app`
(`PropertiesOfAlgebraicSpaces/Spaces/ModulePushforwardCompIsoSheafTransfer.lean`), and from the
two of them `AlgebraicGeometry.Space.modulePullbackCompIso_hom_val_app_modulePullbackUnitSection`
(`StacksFrontier/AlgebraicGeometry/Spaces/ModulePullbackCompIsoChartSection.lean`) and
`AlgebraicGeometry.Space.moduleFMapEtaleSourceCompCorrespondence`
(`PropertiesOfAlgebraicSpaces/Spaces/EtaleSourceModuleFMapCompDischarge.lean`) follow.  The
reason the comparison is a parameter there and not a fixed construction is the proof-lifting
obstruction recorded above for the composite presentation.

Of the two lemmas the coherence needs, the second — the substantive half — is stated and proved, for
`modulePushforwardCompIso`; what is still owed *here* is only that this file's own comparison
`AlgebraicGeometry.Space.modulePushforwardComp` has that same property, or equivalently that it
agrees with `modulePushforwardCompIso`.  The two lemmas are:

* **Open.**  The sheaf of sets underlying the direct image of a *morphism* of modules is the
  direct image of the underlying map.
  `AlgebraicGeometry.Space.moduleSheaf_moduleDirectImage`
  (`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ModuleDirectImage.lean`) is the
  statement on objects and
  is `rfl`; the statement on morphisms is its companion, and no file states it.
* **Proved.**  The sheaf of sets underlying `AlgebraicGeometry.Space.modulePushforwardComp` is
  `AlgebraicGeometry.Space.smallToposMorphismTypeU_comp`, the cartesian comparison of
  Stacks 03G2, part (3).  This is the substantive half, and it is
  `AlgebraicGeometry.Space.moduleSheafFunctor_map_compIsoCongr_hom_app`
  (`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/SheafOfDifferentialsComp.lean`),
  at a general module and
  carrying the Stacks 03LU clause "the composition comparison for direct images is the geometric
  comparison".  `AlgebraicGeometry.Space.modulePushforwardCompIso_hom_app_val_app`
  (`StacksFrontier/AlgebraicGeometry/Spaces/ModulePullbackChartSectionCoherence.lean`) is the same
  clause read on a section, and
  `AlgebraicGeometry.Space.modulePushforwardCounitApp_smallToposMorphismTypeU_comp` there is the
  chart formula it gives for the chart components of the direct image.

A second, purely bookkeeping obstacle to stating that coherence *here*:
`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondenceComp` is **not** in this
file's import
closure, so `AlgebraicGeometry.Space.FMap.comp` does not resolve in this file at all — a bare
`FMap.comp` silently resolves to `Function.comp` instead.  Every reference to it above is prose.
Whoever adds the coherence must add that import.

Until those exist, `AlgebraicGeometry.Space.ModuleFMap.comp` is characterized by
`AlgebraicGeometry.Space.ModuleFMap.comp_unique` and by its three functoriality lemmas, and that
is all it is characterized by.  The composition fields of Stacks 03LU need no more than that.

Three further elaboration constraints, none needing a raised budget.  First,
`AlgebraicGeometry.Space.modulePushforwardCounitCompEquiv` is given as an explicit pair of
functions rather than as a composite of the module chart correspondence at `g`,
`CategoryTheory.Iso.homCongr` and the module chart correspondence at `f ≫ g`: in the composite
form, identifying its forward direction with `AlgebraicGeometry.Space.ModuleFMap.comp` needs
`CategoryTheory.Category.id_comp` and then a `rfl`, and the kernel exceeds its budget on the
resulting term.  Second, even in the explicit form that identification is not reachable by
`rfl`, although it holds by beta reduction alone: `rfl` diverges in `isDefEq` at five times the
default budget, for the same reason as above.  What works, and instantly, is `unfold` followed by
`rw [Equiv.coe_fn_mk]`: the projection is discharged by Mathlib's own lemma, stated at free
variables, so nothing is unfolded.  Third, and generally: **two occurrences of
`AlgebraicGeometry.Space.ModuleFMap.comp` must never be handed to the unifier unless they are
syntactically equal.**  Where a proof needs to change the argument of `(compCounit …).app d`, the
step must be `congrArg ((compCounit …).app d) (rfl : _ = _)` with the function *eta-reduced* —
`Eq.trans` of two `AlgebraicGeometry.Space.compHomEquiv_app`s, and `congrArg` with a lambda
instead of the eta-reduced projection, both diverge where this is instant.

The module universe is the universe `u` of the structure rings, not a free one, for the reason
recorded in the implementation notes of
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleModuleImageData.lean`:
`AlgebraicGeometry.Space.modulePushforward` is declared only as a functor
`Modules.{u, u} ⥤ Modules.{u, u}`, because the direct image of modules applies the direct image
of sheaves of *sets*, which on these sites exists only at `Type u`.

No declaration here carries a `@[stacks]` attribute, and none is owed one.  Stacks 03LU is a
displayed *equation* introducing the two functors `f^*` and `f_*`; its covering set is
`AlgebraicGeometry.Space.modulePullback`
(`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleModulePullback.lean`)
and
`AlgebraicGeometry.Space.modulePushforward`
(`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/StructureMapSharp.lean`), both of
which carry the tag with
a part-string.  The adjointness and the two composition identities of the same paragraph of the
source are carried by `AlgebraicGeometry.Space.modulePullbackAdjPushforward`
(`PropertiesOfAlgebraicSpaces/Spaces/PushforwardPresentationExact.lean`) and by
`AlgebraicGeometry.Space.modulePushforwardCompIso'` and
`AlgebraicGeometry.Space.modulePullbackCompIso`
(`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleModuleCompIso.lean`).
Nothing in this file is
part of that covering set: the two `AlgebraicGeometry.Space.ModuleImageData` composition fields
are a bundle of this development's own, beyond what the equation asserts, so a tag here would
overclaim.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03G4](https://stacks.math.columbia.edu/tag/03G4)
* [Stacks Project, Tag 03G3](https://stacks.math.columbia.edu/tag/03G3)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : AlgebraicSpaces B S hS}

/-! ### Naturality of the module chart correspondence -/

/-- The two directions of the module chart correspondence are mutually inverse, in the direction
that recovers a linear map of sections from its morphism of modules. -/
theorem modulePushforwardHomFMap_moduleFMapHom (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X.1 X.2) (G : Modules.{u, u} B S hS Y.1 Y.2)
    (ξ : ModuleFMap B S hS f F G) :
    modulePushforwardHomFMap B S hS f F G (moduleFMapHom B S hS f F G ξ) = ξ :=
  (modulePushforwardHomEquiv B S hS f F G).apply_symm_apply ξ

/-! ### The composite counit as a bijection -/

/-- The two directions of the module chart correspondence are mutually inverse, in the direction
that recovers a morphism of modules from its linear map of sections. -/
theorem moduleFMapHom_modulePushforwardHomFMap (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X.1 X.2) (G : Modules.{u, u} B S hS Y.1 Y.2)
    (c : G ⟶ (modulePushforward B S hS f).obj F) :
    moduleFMapHom B S hS f F G (modulePushforwardHomFMap B S hS f F G c) = c :=
  (modulePushforwardHomEquiv B S hS f F G).symm_apply_apply c

end AlgebraicGeometry.Space

end
