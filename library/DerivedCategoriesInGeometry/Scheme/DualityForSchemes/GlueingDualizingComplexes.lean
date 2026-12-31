/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GlueingDualizingComplexes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Adjunction.Parametrized
public import Mathlib.CategoryTheory.Whiskering
public import Preliminaries.Categories.Monoidal.InvertibleObject
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.NormalizedDualizingTransitivity
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.TwistedInverseImage.QuasiCoherentPullback

/-!
# Glueing dualizing complexes: the twisted inverse image built from duality

Fix a Noetherian scheme `S` carrying a dualizing complex `ω_S^•` — Situation
[Stacks, Tag 0AU4] — and, for each scheme `X` of finite type over `S`, a complex `ω_X^•`
normalized relative to `ω_S^•` in the sense of [Stacks, Tag 0AU5]. Write
`D_X(-) = R𝓗om_{𝒪_X}(-, ω_X^•)`. For a morphism `f : X ⟶ Y` of schemes of finite type over
`S`, [Stacks, Tag 0AUE] part (5) gives the formula

`f_new^! M = D_X(Lf^* D_Y(M))`,

and this file takes that formula as the *definition* of `f_new^!`. The point of doing so is
that it needs no compactification and no `f^!`: the right hand side is a derived internal hom
against a fixed complex, a derived pullback, and a second derived internal hom.

The result of the file is the independence of `f_new^!` of the choice of `ω_S^•`,
[Stacks, Tag 0BV3]. By [Stacks, Tag 0ATP] a second dualizing complex on `S` is
`ω_S^• ⊗^L ℒ` for an invertible object `ℒ` of `D(𝒪_S)`, and by [Stacks, Tag 0A9T] the
normalized complexes upstairs are then replaced by `ω_X^• ⊗^L Lπ_X^*ℒ` and
`ω_Y^• ⊗^L Lπ_Y^*ℒ`. The computation

`D_X^new(K) ≅ D_X(K) ⊗ Lπ_X^*ℒ`,
`f_new^!,new M = D_X(Lf^*(D_Y M) ⊗ Lπ_X^*ℒ) ⊗ Lπ_X^*ℒ ≅ D_X(Lf^* D_Y M) = f_new^! M`

is then pure closed-monoidal algebra with an invertible object, carried out in
`StacksFrontier/AlgebraicGeometry/Duality/InvertibleTwistInternalHom.lean`, together with the
compatibility `Lf^* Lπ_Y^* ≅ Lπ_X^*` of
`DCAG.Duality.derivedPullbackCompIso`.

## Main definitions

All in the namespace `DCAG.Duality`.

## Main results

* `DCAG.Duality.dualizingIsoRightAdjointObj` — **[Stacks, Tag 0AUD]**: for a proper `f` the
  right adjoint of `Rf_*` carries `ω_Y^•` to `ω_X^•`.

## Implementation notes

*What is a parameter and why.* Three pieces of structure on `D(𝒪_X)` that the source uses
freely are not yet available in this repository at the model of the derived category which
`DCAG.Duality.derivedPullback` lives at, and are therefore instance arguments or explicit
hypotheses here:

* the symmetric monoidal structure `- ⊗^L_{𝒪_X} -` of [Stacks, Tag 06YU], as
  `[MonoidalCategory (DerivedCategory X.Modules)]` and `[BraidedCategory …]`;
* the derived internal hom `R𝓗om_{𝒪_X}(-, -)` of [Stacks, Tag 08DH] together with its
  tensor–hom bijection [Stacks, Tag 08DI], as `[MonoidalClosed (DerivedCategory X.Modules)]`
  — this is exactly the content of
  `DCAG.SheafOfModules.derivedSheafHom` and
  `DCAG.SheafOfModules.derivedSheafHomTensorEquiv`, which are available only at
  `HasDerivedCategory.standard` and so cannot be used in the same statement as
  `DCAG.Duality.derivedPullback`;
* monoidality of `Lf^*`, [Stacks, Tag 0B54], as the family of comparison isomorphisms
  `Lf^*(A ⊗ B) ≅ Lf^*A ⊗ Lf^*B` named `tf` below. Only its values on objects are used, so no
  coherence is asked for.

None of these is a part of [Stacks, Tag 0BV3]; each is an input the source already has.

*`ℒ` is an input, not a choice.* [Stacks, Tag 0ATP] is an existence statement — some invertible
`ℒ` with `ω' ≅ ω_S^• ⊗^L ℒ` exists — and nothing below applies it. The invertible object, its
chosen two-sided inverse, and the identifications of the twisted complexes are hypotheses, which
is also how [Stacks, Tag 0BV3] reads: *any* second dualizing complex is of that form, and the
comparison is built for each one.

*The comparison is an isomorphism of functors.* Every step of it is natural in the
contravariant variable of the internal hom, because the twisting isomorphisms it is built from
come from `DCAG.Duality.parametrizedRightAdjointUniq`, uniqueness of the right adjoint of an
adjunction *with a parameter*, the parameter being that contravariant variable.

*Why [Stacks, Tag 0AUE] carries no attribute.* Part (5) of that lemma is the formula
`f_new^! M = D_X(Lf^* D_Y M)`, and `fNewShriek` is *defined* by that formula, so
`fNewShriek_obj` holds by `rfl`. In the source part (5) is a theorem about an `f_new^!` built
by the glueing construction; proved by `rfl` against a definition that already is the formula
it asserts, it is a tautology and must not carry the tag.

*The right adjoint in [Stacks, Tag 0AUD].* `DCAG.Duality.twistedInverseImage` is
[Stacks, Tag 0A9E]'s right adjoint, but it lives on `quasiCoherentDerivedCategory` at a free
model of the derived category, where `DCAG.Duality.derivedPullback` cannot be read. The
statement below is therefore taken over the arbitrary family of categories `𝒟` that
`DCAG.Duality.UpperShriek` is already indexed by, which a consumer instantiates at
`quasiCoherentDerivedCategory` with `a := DCAG.Duality.twistedInverseImage f hpush`.

## References

* [Stacks Project, Tag 0AU4](https://stacks.math.columbia.edu/tag/0AU4)
* [Stacks Project, Tag 0AU5](https://stacks.math.columbia.edu/tag/0AU5)
* [Stacks Project, Tag 0ATP](https://stacks.math.columbia.edu/tag/0ATP)
* [Stacks Project, Tag 0A9T](https://stacks.math.columbia.edu/tag/0A9T)
* [Stacks Project, Tag 0AUE](https://stacks.math.columbia.edu/tag/0AUE)
* [Stacks Project, Tag 0AUD](https://stacks.math.columbia.edu/tag/0AUD)
* [Stacks Project, Tag 0BV3](https://stacks.math.columbia.edu/tag/0BV3)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed Opposite

universe v v' v₁ v₂ u u₁ u₂

namespace DCAG.Duality

/-! ### The dualizing complex upstairs is the twisted inverse image -/

section Proper

variable {𝒟 : Scheme.{u} → Type v} [∀ X : Scheme.{u}, Category.{v'} (𝒟 X)]

/-- **Stacks Project, Tag 0AUD.** Let `f : X ⟶ Y` be a morphism of schemes of finite type over
the base of [Stacks, Tag 0AU4], with structure morphisms `q : Y ⟶ S` and `p : X ⟶ S` and
`f ≫ q = p`. Let `a` be the right adjoint of `Rf_*` of [Stacks, Tag 0A9E]. If `ω_X^•` and
`ω_Y^•` are normalized relative to `ω_S^•`, there is a canonical isomorphism
`a(ω_Y^•) ≅ ω_X^•`.

This is the argument of the source in the case where the schemes are separated over `S`: there
`ω_X^• = p^!ω_S^•` and `ω_Y^• = q^!ω_S^•`, the properness of `f` enters only through the
identification of `f^!` with `a`, and the composition comparison `f^! ∘ q^! ≅ p^!` — the
`factorIso` field of `DCAG.Duality.UpperShriek` — finishes it. -/
@[stacks 0AUD "RESTRICTED: the upper shriek formalism is a parameter, normalization is taken in
the separated form omega_X = p^! omega_S, and the identification of f^! with the right adjoint,
which is the only place properness is used, is a hypothesis"]
def dualizingIsoRightAdjointObj (A : UpperShriek 𝒟) {X Y S : Scheme.{u}}
    {f : X ⟶ Y} {q : Y ⟶ S} {p : X ⟶ S} (hfq : f ≫ q = p)
    (hf : IsShriekable f) (hq : IsShriekable q) (hp : IsShriekable p)
    {a : 𝒟 Y ⥤ 𝒟 X} (hfa : A.shriek f hf ≅ a)
    (ωS : 𝒟 S) {ωX : 𝒟 X} {ωY : 𝒟 Y}
    (nX : ωX ≅ (A.shriek p hp).obj ωS) (nY : ωY ≅ (A.shriek q hq).obj ωS) :
    a.obj ωY ≅ ωX :=
  hfa.symm.app ωY ≪≫ (A.shriek f hf).mapIso nY ≪≫
    ((A.factorIso hfq hf hq hp).app ωS).symm ≪≫ nX.symm

end Proper

end DCAG.Duality

end
