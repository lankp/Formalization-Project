/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Localization/RelocalizeRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Localization.Relocalize

/-!
# Relocalization turns restriction into base change along a representable morphism

Let `C` be a category, let `a : A ⟶ X` be a morphism of `C` and let `m : B ⟶ A` be a morphism
over `A`. Relocalization `Λ_a = CategoryTheory.OverShriek.relocalizePresheafFunctor a` carries a
presheaf `F` on `C/A` to a presheaf on `C/X` *over* the representable presheaf of `A ⟶ X`, the
structural morphism reading off the factorization through `A`
(`CategoryTheory.OverShriek.relocalizeToYoneda`).

This file proves that the square

```
  Λ_{m ≫ a} (F|_B) ⟶ Λ_a F
        |               |
        v               v
    h_{m ≫ a}    ⟶     h_a
```

is a pullback of presheaves on `C/X`: relocalizing the restriction of `F` to `C/B` is the base
change of `Λ_a F` along the representable morphism `h_{m ≫ a} ⟶ h_a`. Equivalently, an algebraic
space over `A` restricted to `B` is, after being viewed over `X`, the fibre product of the
original over `A` with `B`.

That is the step a locality argument needs: a property of morphisms local on the target is
tested on the base change of the structural morphism of `Λ_a F` to a covering of `h_a`, and when
the covering consists of representables its members are exactly the restrictions of `F`.

## Main definitions

* `CategoryTheory.OverShriek.relocalizeMk`: a section of `Λ_a F` over `W`, namely a
  factorization of the structure morphism of `W` through `A` together with a section of `F`.
* `CategoryTheory.OverShriek.relocalizeToYoneda`: the structural morphism
  `Λ_a F ⟶ h_{(A ⟶ X)}`, which reads off the factorization.

## Implementation notes

A section of `Λ_a F` over `W : C/X` is a pair `(ψ, s)` with `ψ : W.left ⟶ A` and
`s ∈ F(W.left →ψ A)`, subject to `ψ ≫ a = W.hom`; that description is definitional, which is
what `CategoryTheory.OverShriek.relocalizeMk` and
`CategoryTheory.OverShriek.relocalizeFactors` record, and it is why all three constructions here
are given by explicit formulas. The comparison sends `(ψ, s)` with `ψ : W.left ⟶ B` to
`(ψ ≫ m, s)`: a section of `F|_B` over `W.left →ψ B` *is* a section of `F` over
`W.left →ψ ≫ m A`.

The pullback property is proved pointwise with
`CategoryTheory.IsPullback.of_forall_isPullback_app` and then
`CategoryTheory.Limits.Types.isPullback_iff`, whose three clauses are, concretely: the square
commutes because both composites read off `ψ ≫ m`; it is jointly injective because the
factorization is determined by the lower-left corner and the section by the upper-right one; and
it is jointly surjective because a section `(ψ', s')` of `Λ_a F` whose factorization is
prescribed to be `h.left ≫ m` is the image of `(h.left, s')`.

Naturality of the comparison is the only computation with content, and it is
`CategoryTheory.OverShriek.sigmaMk_eq`: the two sides restrict the same section of `F` along two
morphisms of `C/A` with the same underlying morphism of `C`, whose sources differ by
associativity.
-/

@[expose] public section

open CategoryTheory Opposite CategoryTheory.Limits

namespace CategoryTheory.OverShriek

universe v u

variable {C : Type u} [Category.{v} C] {X A A' : C} (a : A ⟶ X) (m : A' ⟶ A)
  (F : (Over A)ᵒᵖ ⥤ Type v)

/-- A section of the relocalization `Λ_a F` over `W : C/X`: a factorization `ψ : W.left ⟶ A` of
the structure morphism of `W`, together with a section of `F` over `W.left →ψ A`. -/
def relocalizeMk {W : (Over X)ᵒᵖ} (ψ : (unop W).left ⟶ A) (s : F.obj (op (Over.mk ψ)))
    (h : ψ ≫ a = (unop W).hom) : ((relocalizePresheafFunctor a).obj F).obj W :=
  ⟨⟨ψ, s⟩, h⟩

/-- The factorization carried by a section of `Λ_a F` over `W` does factor the structure
morphism of `W`. -/
theorem relocalizeFactors {W : (Over X)ᵒᵖ} (x : ((relocalizePresheafFunctor a).obj F).obj W) :
    x.1.1 ≫ a = (unop W).hom :=
  x.2

/-- The structural morphism `Λ_a F ⟶ h_{(A ⟶ X)}` of the relocalization of a presheaf on `C/A`:
it sends a section to the factorization through `A` that the section carries. This is the
morphism to the representable presheaf that Stacks 04SG equips the image of `F` with. -/
def relocalizeToYoneda : (relocalizePresheafFunctor a).obj F ⟶ yoneda.obj (Over.mk a) where
  app W := ↾fun x => Over.homMk x.1.1 x.2
  naturality _ _ _ := by
    ext x
    exact Over.OverMorphism.ext rfl

/-- The structural morphism `Λ_a F ⟶ h_{(A ⟶ X)}` sends a section of `Λ_a F` to the morphism
of `C/X` given by the factorization through `A` that the section carries. -/
@[simp]
theorem relocalizeToYoneda_app_apply {W : (Over X)ᵒᵖ}
    (x : ((relocalizePresheafFunctor a).obj F).obj W) :
    (relocalizeToYoneda a F).app W x = Over.homMk x.1.1 x.2 :=
  rfl

end CategoryTheory.OverShriek

end
