/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionProduct/MonoidalUnitBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionProduct.BijStalk

/-!
# The two units of the modules on a scheme, compared

The sheaves of modules on a scheme carry two different objects that both deserve the name "unit",
and the gap between them is what blocks the last step of clause 2 of [Stacks, Tag 01CY]:

* `𝟙_ X.Modules`, the monoidal unit of `DCAG.SheafInternalHom.schemeMonoidalCategory`. That
  monoidal structure is obtained by localizing the sectionwise one on presheaves of modules, so
  its unit is the **sheafification of the presheaf unit**, and it is what
  `DCAG.TensorSectionNonvanishing.mulRight` takes a global section as a morphism out of.
* `SheafOfModules.unit X.ringCatSheaf`, Mathlib's free sheaf of modules of rank one, which is the
  **presheaf unit together with a proof that it is already a sheaf**. It is what
  `AlgebraicGeometry.SheafOfModules.unitHomEquiv` — hence
  `DCAG.SectionProduct.app_bijective_of_le_nonvanishingLocus` — produces a morphism out of.

These are not the same object and not definitionally equal: `monoidalUnit_eq_sheafify_unit` below
records that the first is the sheafification of the second, and sheafifying a sheaf returns an
isomorphic, not an equal, sheaf. An equality between the two is rejected with "`𝟙_ X.Modules` is
not definitionally equal to `SheafOfModules.unit X.ringCatSheaf`", and no transparency setting can
change that. What is needed is a genuine comparison isomorphism: the counit of the sheafification
adjunction, which is an isomorphism because sheaves of modules are a reflective subcategory of
presheaves of modules. That isomorphism already exists, as
`AlgebraicGeometry.SheafOfModules.unitIso`, and everything below is phrased with it.

## Main definitions

* `DCAG.SectionProduct.ofUnitHom` and `DCAG.SectionProduct.toUnitHom`: the two directions of
  the induced bijection on morphisms into a fixed `L`, packaged as
  `DCAG.SectionProduct.ofUnitHomEquiv`. `ofUnitHom` is the one a caller wants: it turns a term
  of type `SheafOfModules.unit X.ringCatSheaf ⟶ L` into one of type `𝟙_ X.Modules ⟶ L`.

## Main results

* `DCAG.SectionProduct.app_bijective_ofUnitHom`: re-seating does not disturb bijectivity on
  sections over an open, the comparison isomorphism being an isomorphism.
* `DCAG.SectionProduct.bijective_mapFun_mulRight_unitHomEquiv_symm` and
  `DCAG.SectionProduct.bijective_mapFun_mulRight_of_le_nonvanishingLocus`: **the payoff.**
  Clause 2 of [Stacks, Tag 01CY] in whiskered form, with its hypothesis discharged from
  nonvanishing rather than assumed. The first is stated for a section re-seated out of
  `SheafOfModules.unitHomEquiv`; the second is stated for an arbitrary morphism out of the
  monoidal unit, with the nonvanishing hypothesis read off its global section through
  `monoidalUnitHomEquiv`.

## Implementation notes

**Which direction the comparison points, and why.** `AlgebraicGeometry.SheafOfModules.unitIso`
goes *from* the monoidal unit *to* Mathlib's unit. That is the direction in which it is built — it
is a component of the counit of sheafification, whose source is a sheafification — and it is also
the direction a caller needs: `ofUnitHom g` is `unitIso.hom ≫ g`, so a morphism out of Mathlib's
unit is pre-composed and nothing has to be inverted at the point of use.

**Why every proof here is a term and not a rewrite.** A goal that mentions both units at once is
not type-correct at the *reducible* transparency at which `rw`, `simp only` and `conv` check their
motives, even though it is perfectly type-correct at default transparency. For instance,
`rw [Iso.hom_inv_id_assoc]` against the goal
`unitIso.hom ≫ unitIso.inv ≫ f = f` reports "Did not find an occurrence of
the pattern" against a pattern that is plainly there, with the explanation "the argument
`X.ringCatSheaf` has type `TopCat.Sheaf RingCat ↑X.toPresheafedSpace` but is expected to have type
`Sheaf (Opens.grothendieckTopology ↥X) RingCat`"; the same happens to
`MonoidalCategory.whiskerLeft_comp` and to `Functor.map_comp`. So each such step is discharged by
`exact`, which works at default transparency, applied to a declaration whose own type fixes the
spelling.

`app_bijective_of_hom_inv` and `app_bijective_of_eq_comp` are stated for plain
`PresheafOfModules` variables for the same reason: inside them no second spelling occurs, so the
ordinary rewriting tactics work, and the mixed-spelling unification is paid once, at their call
site in `app_bijective_ofUnitHom`.

**The isomorphism is not evaluated on a section anywhere.** As in the sibling file, the route to
the payoff only ever uses that the comparison is an isomorphism; no formula for its value on a
section is needed, and none is proved. Identifying `DCAG.TensorSectionNonvanishing.mulSec` with
an elementary tensor remains open, exactly as recorded in
`library/SchemeTheory/PropertiesOfSchemes/TensorSectionNonvanishing/Basic.lean`.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public noncomputable section

open CategoryTheory Category AlgebraicGeometry Opposite MonoidalCategory
  DCAG.SheafOfModules.TensorSheafification
open TopologicalSpace

universe u

namespace DCAG.SectionProduct

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {X : Scheme.{u}}

/-! ### Re-seating a morphism out of Mathlib's unit -/

/-- **A morphism out of Mathlib's unit, read as a morphism out of the monoidal unit.** This is the
declaration a caller holding `L.unitHomEquiv.symm s` reaches for: its result has the type
`DCAG.TensorSectionNonvanishing.mulRight` requires. -/
def ofUnitHom {L : X.Modules}
    (g : (_root_.SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ L) : 𝟙_ X.Modules ⟶ L :=
  (_root_.AlgebraicGeometry.SheafOfModules.unitIso X.presheaf (hStruct X)).hom ≫ g

/-! ### Transport of `mulRight` -/

open DCAG.TensorSectionNonvanishing

/-! ### Bijectivity on sections survives the re-seating -/

/-- A morphism of presheaves of modules with a two-sided inverse is bijective on sections over
every open. Stated with the inverse as data, and for plain `PresheafOfModules` variables, so that
only one spelling of the category occurs inside the proof. -/
theorem app_bijective_of_hom_inv
    {P Q : PresheafOfModules.{u} (structureSheaf X.presheaf (hStruct X)).obj}
    {φ : P ⟶ Q} {φ' : Q ⟶ P} (h1 : φ ≫ φ' = 𝟙 P) (h2 : φ' ≫ φ = 𝟙 Q) (U : X.Opens) :
    Function.Bijective (φ.app (op U)) := by
  have : IsIso φ := ⟨φ', h1, h2⟩
  exact ConcreteCategory.bijective_of_isIso ((PresheafOfModules.evaluation _ (op U)).map φ)

/-- A morphism of presheaves of modules that factors as a composite of two maps bijective on
sections over `U` is bijective on sections over `U`. -/
theorem app_bijective_of_eq_comp
    {P Q R : PresheafOfModules.{u} (structureSheaf X.presheaf (hStruct X)).obj}
    {φ : P ⟶ R} {α : P ⟶ Q} {β : Q ⟶ R} (hφ : φ = α ≫ β) (U : X.Opens)
    (hα : Function.Bijective (α.app (op U))) (hβ : Function.Bijective (β.app (op U))) :
    Function.Bijective (φ.app (op U)) := by
  subst hφ
  rw [PresheafOfModules.comp_app]
  exact hβ.comp hα

/-- **Re-seating does not disturb bijectivity on sections.** `ofUnitHom g` is `g` pre-composed
with an isomorphism, and the underlying presheaf functor carries that isomorphism to one that is
bijective on sections over every open. This is the only thing the payoff needs from
`AlgebraicGeometry.SheafOfModules.unitIso` beyond its existence. -/
theorem app_bijective_ofUnitHom {L : X.Modules}
    (g : (_root_.SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ L) (U : X.Opens)
    (h : Function.Bijective (((forgetFun X).map g).app (op U))) :
    Function.Bijective (((forgetFun X).map (ofUnitHom g)).app (op U)) := by
  have hmap : (forgetFun X).map (ofUnitHom g) = (forgetFun X).map
        (_root_.AlgebraicGeometry.SheafOfModules.unitIso X.presheaf (hStruct X)).hom ≫
      (forgetFun X).map g :=
    (forgetFun X).map_comp
      (_root_.AlgebraicGeometry.SheafOfModules.unitIso X.presheaf (hStruct X)).hom g
  exact app_bijective_of_eq_comp hmap U
    (app_bijective_of_hom_inv ((forgetFun X).mapIso
        (_root_.AlgebraicGeometry.SheafOfModules.unitIso X.presheaf (hStruct X))).hom_inv_id
      ((forgetFun X).mapIso
        (_root_.AlgebraicGeometry.SheafOfModules.unitIso X.presheaf (hStruct X))).inv_hom_id U) h

/-! ### The payoff: clause 2 of Tag 01CY with its hypothesis discharged -/

section Nonvanishing

open DCAG.SheafOfModules
open DCAG.SheafOfModules.TensorStalkRingedSpace

/-- **Multiplication by a nonvanishing global section is bijective on the stalk at every nearby
point.** `DCAG.SectionProduct.bijective_mapFun_mulRight_of_app_bijective` takes its hypothesis
`hf` as given; here it is discharged by
`DCAG.SectionProduct.app_bijective_of_le_nonvanishingLocus`, whose conclusion is about a
morphism out of Mathlib's unit and is carried across the comparison isomorphism by
`app_bijective_ofUnitHom`. -/
theorem bijective_mapFun_mulRight_unitHomEquiv_symm (F : X.Modules) (L N : X.Modules)
    (ψ : (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (L)).obj (N)) ≅
        _root_.SheafOfModules.unit _) (s : L.sections)
    {W : X.Opens} {x : X} (hx : x ∈ W)
    (hW : ∀ y ∈ W,
      y ∈ DCAG.SheafOfModules.nonvanishingLocus (X := X.toRingedSpace) L s) :
    Function.Bijective (DCAG.ModuleStalk.mapFun
      (mulRight F (ofUnitHom (L.unitHomEquiv.symm s))) x) :=
  bijective_mapFun_mulRight_of_app_bijective F (ofUnitHom (L.unitHomEquiv.symm s)) hx
    fun U hU => app_bijective_ofUnitHom _ U
      (app_bijective_of_le_nonvanishingLocus L N ψ s hW U hU)

end Nonvanishing

end DCAG.SectionProduct

end
