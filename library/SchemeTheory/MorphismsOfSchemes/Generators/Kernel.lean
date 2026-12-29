/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Generators/Kernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Generators.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.Factorization
public import SchemeTheory.MorphismsOfSchemes.DiagonalQuotientPresentation.Basic

/-!
# The affine kernel label of [Stacks, Tag 01R3], part (1)

This file closes the part (1) label "quotient by the ideal square" of
[Stacks, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3): on an affine open `V` of a
closed-immersion factorization `i' : Z ⟶ U` of an immersion `i : Z ⟶ X`, a section `x` of the
ideal sheaf of `i'` is killed by `DCAG.Conormal.conormalQuotientMap` exactly when its image in
the structure sheaf lies in the square of `i'.ker.ideal ⟨V, hV⟩`.

## Route

With the affine quotient formula of
`SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.Factorization` in hand this is three steps.

1. **A presentation exists.** `DCAG.DiagonalPresentation.exists_presentation`
   (`DCAG.AlgebraicGeometry.F3.DiagonalQuotientPresentation.Basic`) produces presentation
   data `(I, e, he)` over any affine open across which the morphism restricts to a closed
   immersion, from `AlgebraicGeometry.IsClosedImmersion.Spec_iff`. The tagged statement, however,
   names its ideal `i'.ker.ideal ⟨V, hV⟩`, and `Spec_iff` does not say which ideal it produced.
2. **The presentation's ideal is that one.** `DCAG.DiagonalPresentation.presentation_ideal_eq`
   pins it as `RingHom.ker` of the presented comorphism on global sections;
   `presentationIdeal_eq_ker_app` below strips the three isomorphisms off that comorphism,
   leaving `RingHom.ker (i'.app V).hom`, and Mathlib's `AlgebraicGeometry.Scheme.Hom.ker_apply`
   is exactly that for a quasi-compact morphism. The general form of this computation was
   missing: `DiagonalQuotientPresentation` carries it only at the diagonal, where an extra
   presheaf restriction map intervenes.
3. **The formula.** `DCAG.Conormal.pushforwardConormalIsoCotangent_apply` turns the quotient
   generator into `I.toCotangent` of the ambient section, `Ideal.toCotangent_eq_zero` turns
   vanishing there into membership of `I ^ 2`, and the identification is an isomorphism, hence
   injective.

## Main results

* `DCAG.Conormal.Generators.ΓSpecIso_inv_comp_appTop_eq'` and
  `presentationIdeal_eq_ker_app`: the presented comorphism is `i'.app V` up to three
  isomorphisms, so the presentation's ideal is `RingHom.ker (i'.app V).hom`. These are the
  general forms of `DCAG.DiagonalPresentation.ΓSpecIso_inv_comp_appTop_eq` and
  `presentationIdeal_eq_ker_diagAppLE`, which are stated only at the diagonal.

## Universe situation

A single universe `u`, as in the tagged statements.

## What is not done

* **No part (2) label.** See the "What is not done" section of
  `SchemeTheory.MorphismsOfSchemes.Generators.Basic`.
* **Nothing global about the ideal square.** The statement is affine-local, as the tag's is; no
  sheaf-level kernel object is constructed.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Conormal.Generators

open DCAG.Conormal.AffineCotangent

/-- **The comorphism presented by `AlgebraicGeometry.IsClosedImmersion.Spec_iff` over an affine
open, with its three isomorphisms exposed.** For any morphism of schemes `i : Z ⟶ X` and any
affine open `V` of `X`, the comorphism of `pullback.snd i V.ι ≫ hV.isoSpec.hom` on global
sections, read through `AlgebraicGeometry.Scheme.ΓSpecIso`, is `i.app V` followed by the
`topIso` of `i ⁻¹ᵁ V` and the comorphism of `AlgebraicGeometry.pullbackRestrictIsoRestrict`.

`AlgebraicGeometry.IsAffineOpen.isoSpec_hom_appTop` cancels the `ΓSpecIso` against the affine
identification, `AlgebraicGeometry.pullbackRestrictIsoRestrict_hom_morphismRestrict` replaces the
second projection by `i ∣_ V`, and `AlgebraicGeometry.Scheme.Hom.resLE_app_top` computes that
restriction's comorphism as an `appLE`, which is `i.app V` because the source open is the full
preimage.

This is the general form of `DCAG.DiagonalPresentation.ΓSpecIso_inv_comp_appTop_eq`, which is
stated only at the diagonal and over a chart; there the source open is not the full preimage, so
a presheaf restriction map survives that is absent here. -/
theorem ΓSpecIso_inv_comp_appTop_eq' {Z X : Scheme.{u}} (i : Z ⟶ X) (V : X.Opens)
    (hV : IsAffineOpen V) :
    (Scheme.ΓSpecIso Γ(X, V)).inv ≫
        (Limits.pullback.snd i V.ι ≫ hV.isoSpec.hom).appTop =
      i.app V ≫ ((i ⁻¹ᵁ V).topIso.inv ≫ (pullbackRestrictIsoRestrict i V).hom.appTop) := by
  rw [Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_hom_appTop, Category.assoc,
    Iso.inv_hom_id_assoc, ← pullbackRestrictIsoRestrict_hom_morphismRestrict i V,
    Scheme.Hom.comp_appTop, ← Category.assoc,
    ← Scheme.Hom.resLE_eq_morphismRestrict i (U := V), Scheme.Hom.appTop,
    Scheme.Hom.resLE_app_top, ← Category.assoc, ← Category.assoc, Iso.inv_hom_id,
    Category.id_comp, Scheme.Hom.appLE_eq_app, Category.assoc]

/-- **The ideal of any presentation over an affine open is the kernel of the morphism's map on
sections there.** `ΓSpecIso_inv_comp_appTop_eq'` exhibits the presented comorphism as `i.app V`
followed by two isomorphisms, so `RingHom.ker_comp_of_injective` leaves exactly
`RingHom.ker (i.app V).hom`.

Together with `DCAG.DiagonalPresentation.presentation_ideal_eq` this names the ideal of every
presentation, and with Mathlib's `AlgebraicGeometry.Scheme.Hom.ker_apply` it identifies it with
`i.ker.ideal ⟨V, hV⟩` whenever `i` is quasi-compact. -/
theorem presentationIdeal_eq_ker_app {Z X : Scheme.{u}} (i : Z ⟶ X) (V : X.Opens)
    (hV : IsAffineOpen V) :
    RingHom.ker ((Scheme.ΓSpecIso Γ(X, V)).inv ≫
        (Limits.pullback.snd i V.ι ≫ hV.isoSpec.hom).appTop).hom =
      RingHom.ker (i.app V).hom := by
  have hpb := DCAG.DiagonalPresentation.isIso_appTop_of_iso (pullbackRestrictIsoRestrict i V)
  rw [ΓSpecIso_inv_comp_appTop_eq' i V hV, CommRingCat.hom_comp,
    RingHom.ker_comp_of_injective _ (ConcreteCategory.bijective_of_isIso
      ((i ⁻¹ᵁ V).topIso.inv ≫ (pullbackRestrictIsoRestrict i V).hom.appTop)).1]

end DCAG.Conormal.Generators

end
