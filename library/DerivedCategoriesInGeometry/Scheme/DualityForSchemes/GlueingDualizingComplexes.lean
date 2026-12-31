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
# The dualizing complex upstairs is the twisted inverse image of the one downstairs

Let `S` be a Noetherian scheme with a dualizing complex `ω_S^•`, and let `f : X ⟶ Y` be a proper
morphism of schemes separated and of finite type over `S`. The dualizing complexes `ω_X^•` and
`ω_Y^•` normalized relative to `ω_S^•` are the upper shrieks of `ω_S^•` along `X ⟶ S` and `Y ⟶ S`.
The right adjoint `a` of `Rf_*` carries `ω_Y^•` to `ω_X^•` ([Stacks, Tag 0AUD]), because it is `f^!`
and `f^! ∘ q^! ≅ (q ∘ f)^!` for `q : Y ⟶ S`.

## Main definitions

* `DCAG.Duality.dualizingIsoRightAdjointObj` — the isomorphism `a(ω_Y^•) ≅ ω_X^•`.

## Implementation notes

The statement is made for an arbitrary upper shriek formalism `DCAG.Duality.UpperShriek` on a family
of categories `𝒟`. It applies to `𝒟 X = D_QCoh^+(𝒪_X)`, the formalism
`DCAG.Duality.UpperShriek.nagata` and the right adjoint `DCAG.Duality.twistedInverseImage`; there
`DCAG.Duality.UpperShriek.twistedInverseImageObjIsoOfIsProper` gives the isomorphism.

## References

* [Stacks Project, Tag 0AUD](https://stacks.math.columbia.edu/tag/0AUD)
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

/-- **Stacks Project, Tag 0AUD.** Let `f : X ⟶ Y`, `q : Y ⟶ S` and `p : X ⟶ S` be morphisms with
`f ≫ q = p`, let `ω_X = p^!ω_S` and `ω_Y = q^!ω_S`, and let `a` be a functor isomorphic to `f^!`.
Then there is a canonical isomorphism `a(ω_Y) ≅ ω_X`, by `f^! ∘ q^! ≅ p^!`.

For a proper `f` the functor `f^!` is the right adjoint of `Rf_*`; and `p^!ω_S`, `q^!ω_S` are the
dualizing complexes normalized relative to a dualizing complex `ω_S`. -/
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
