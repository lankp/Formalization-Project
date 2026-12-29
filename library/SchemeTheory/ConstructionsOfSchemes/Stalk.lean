/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/ModuleGlueing/Stalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.Hom

/-!
# The stalks of a glued sheaf of modules

Stacks 00AM glues a sheaf of modules on a scheme `S` from sheaves of modules on the members of a
family of charts `f i : Y i ⟶ S` of open immersions. This file identifies the stalks of the glued
sheaf with the stalks of the chart sheaves, and reads short exactness of a complex of glued
sheaves off short exactness of the complexes of chart sheaves.

Nothing about stalks is built here. Mathlib's
`AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso` already identifies the stalk at `y` of the
restriction of a sheaf of modules along an open immersion with the stalk at the image of `y`, as
an isomorphism *natural in the sheaf*; the glueing datum supplies the identification
`DCAG.SheafOfModules.ModulesGlueData.chartIso` of the restriction of the glued sheaf with the
chart sheaf. The only thing missing was that the latter identification carries a morphism of
glueing data to its chart morphisms, which is `ModulesGlueData.Hom.chartIso_glued` below, and
once it is in hand the two combine.

## Implementation notes

**Abelian groups, not stalk modules.** The stalk comparison is stated for the *abelian-group*
stalks. That is forced: the stalk of a sheaf of modules on `S` at `f i y` is a module over
`𝒪_{S, f i y}` and the stalk of the chart sheaf at `y` is a module over `𝒪_{Y i, y}`, two
different rings, so a comparison of stalk modules could only be semilinear over the comparison of
the stalk rings, and Mathlib's `restrictStalkNatIso` — the input — is itself stated in
`AddCommGrpCat`. Nothing is lost for the purpose at hand: injectivity, surjectivity and
exactness of a map of stalk modules are properties of the underlying map of abelian groups, and
`AlgebraicGeometry.SheafOfModules.mono_iff_injective_stalkMap`,
`AlgebraicGeometry.SheafOfModules.epi_iff_surjective_stalkMap` and
`AlgebraicGeometry.SheafOfModules.exact_iff_stalkShortComplex_exact` are exactly in that form.
(The semilinear comparison over a ringed space is
`library/Preliminaries/SheavesOfModules/StalkRestrictOpen.lean`; it is stated for
`restrictSheafOfModules` along an open embedding of topological spaces, not for
`AlgebraicGeometry.Scheme.Modules.restrictFunctor`, and bridging the two is not needed here.)

`DCAG.SheafOfModules.stalkAbFunctor X x` is `Scheme.Modules.toPresheaf X` followed by Mathlib's
abelian-group stalk functor. It is the same functor as
`AlgebraicGeometry.SheafOfModules.stalkAddCommGroupFunctor X.ringCatSheaf x` — they are equal by
`rfl`, recorded as `stalkAbFunctor_eq` — and exists only because this is the spelling in which
`restrictStalkNatIso` is stated, so that the two compose without transport.

`AlgebraicGeometry.Scheme.Modules.restrictFunctor` carries no `Functor.Additive` instance in
Mathlib, which `ShortComplex.map` needs; it is supplied here by transport along
`AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`.

The covering hypothesis is asked for pointwise, as `∀ x : S, ∃ i y, f i y = x`, rather than as an
inequality of opens: that is the form in which it is consumed — a point of `S` is pushed into a
chart and the stalk comparison is applied there — and it is what an inequality
`⊤ ≤ ⨆ i, (f i).opensRange` unpacks to.

## References

* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)

## Not done here

No Stacks tag is carried. Stacks 00AM is the glueing construction itself and says nothing about
stalks; Tag 01AG, that exactness of a complex of sheaves of modules is measured on stalks, is
already carried by `AlgebraicGeometry.SheafOfModules.exact_iff_stalkShortComplex_exact`, which is
used here rather than reproved.

Nothing here is about a relative projective spectrum.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]

/-- Restriction of sheaves of modules along an open immersion is additive, being isomorphic to
the inverse image. -/
instance instAdditiveRestrictFunctor : (restrictFunctor f).Additive :=
  Functor.additive_of_iso (restrictFunctorIsoPullback f).symm

end AlgebraicGeometry.Scheme.Modules

namespace DCAG.SheafOfModules

/-! ### Morphisms of glueing data on the charts -/

section Scheme

variable {S : Scheme.{u}} {ι : Type u} {Y : ι → Scheme.{u}} {f : ∀ i, Y i ⟶ S}
  [∀ i, IsOpenImmersion (f i)]

namespace ModulesGlueData

/-- The comparison isomorphism of the glued sheaf with the `i`-th chart sheaf, read on sections
over an open of the `i`-th chart: the identification of the sections of the glued sheaf over the
image open, followed by restriction along the identification of that image's preimage with the
open itself. -/
theorem chartIso_hom_app (D : ModulesGlueData S f) (i : ι) (V : (Y i).Opens)
    (x : ToType (D.glued.val.obj (op (f i ''ᵁ V)))) :
    ((D.chartIso i).hom.val.app (op V)).hom x =
      (D.mod i).val.presheaf.map (eqToHom ((f i).preimage_image_eq V).symm).op
        ((D.chartSectionsIso i ((f i).image_le_opensRange V)).hom x) := rfl

end ModulesGlueData

end Scheme

end DCAG.SheafOfModules

end
