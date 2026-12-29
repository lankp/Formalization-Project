/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/MapDerivedCategoryHomologyFactorsh.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorExtendHomotopyHomology
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology

/-!
# An exact functor and the homology of the derived category, read on the homotopy category

`CategoryTheory.Functor.mapDerivedCategoryHomologyIso` says that an exact additive functor
`F : C₁ ⥤ C₂` commutes with the homology functors of the unbounded derived categories,
`Hⁿ(F.mapDerivedCategory K) ≅ F(Hⁿ K)`. It is built by the universal property of the localization
`DerivedCategory.Q`, so nothing about it is visible at an object of the derived category which is
not of the form `Q.obj M`. This file computes it at `DerivedCategory.Qh.obj K` for an arbitrary
`K` in the homotopy category of cochain complexes, in terms of the three comparisons a consumer
on the homotopy category has: `CategoryTheory.Functor.mapDerivedCategoryFactorsh`,
`DerivedCategory.homologyFunctorFactorsh` and
`CategoryTheory.Functor.mapHomotopyCategoryHomologyIso`.

**Why this statement exists.** It is one of the two derived-category halves of the
*post-composition* coherence for the bridge
`DCAG.DerivedFunctor.singleCompDerivedCompHomologyIsoRightDerived` between a right derived
functor on the unbounded derived category and Mathlib's `CategoryTheory.Functor.rightDerived`:
the bridge is assembled out of `DerivedCategory.homologyFunctorFactorsh` whiskered into
`DCAG.DerivedIndexing.resH ⋙ w.mapHomotopyCategory (ComplexShape.up ℤ)`, so reading the bridge
for `w ⋙ G` at `Rw ⋙ G.mapDerivedCategory` asks exactly how `mapDerivedCategoryHomologyIso`
interacts with `homologyFunctorFactorsh`. The classical, `ℕ`-indexed half of that coherence is
`DCAG.DerivedIndexing.rightDerivedCompIso_hom_app_comp_rightDerivedIsoRes`, whose
implementation notes record the present statement as missing.

## Main results

* `CategoryTheory.Functor.mapDerivedCategoryHomologyIso_hom_app_Q`: the components of
  `mapDerivedCategoryHomologyIso` at `DerivedCategory.Q.obj M`, which are the components of the
  datum it was lifted from and nothing else.

## Implementation notes

**At `Q.obj M`.** `mapDerivedCategoryHomologyIso` is a `CategoryTheory.Localization.liftNatIso`,
so its `hom` *is* a `CategoryTheory.Localization.liftNatTrans` — by `rfl`, a projection — and
`CategoryTheory.Localization.liftNatTrans_app` computes it at `Q.obj M`. The two
`CategoryTheory.Localization.Lifting.iso`s that appear there are
`CategoryTheory.Localization.Lifting.compRight` of the instance carrying
`mapDerivedCategoryFactors`, and `CategoryTheory.Localization.Lifting.compLeft`, which is
`CategoryTheory.Iso.refl`; after the identities contributed by the associators of
`mapDerivedCategoryHomologyIsoAux` are cancelled, what is left is `rfl`.

**From `Q` to `Qh`.** `DerivedCategory.Qh` is not `@[expose]`, so `Qh.obj (quotient.obj M)` and
`Q.obj M` are *not* `rfl`; the two are related by `DerivedCategory.quotientCompQhIso`, and the
chase carries it. Each of the three comparisons on the homotopy category has a component at the
class of a complex which inserts a copy of that isomorphism —
`CategoryTheory.Functor.mapDerivedCategoryFactorsh_hom_app`,
`DerivedCategory.homologyFunctorFactorsh_hom_app_quotient_obj` and its `inv` form, together with
`DCAG.DerivedIndexing.mapHomotopyCategoryHomologyIso_hom_app_quotient` — and once all four are
substituted, every inserted copy cancels against the one next to it except the two outermost,
which are absorbed by the naturality of `mapDerivedCategoryHomologyIso` itself along
`quotientCompQhIso`. That is the whole content: four cancellations and one naturality square.

**Every step is a helper at a variable category, applied with `exact`.** The ambient category of
the goal is the variable `C₂`, but the morphisms being folded live in `DerivedCategory C₂` and in
the homotopy categories, where `rw [Category.assoc]` is not type-correct under `implicit`
transparency. `map_fold`, `map_unfold`, `id_mid`, `map_map_id` and `chase` are therefore stated at
arbitrary categories with the objects implicit and the morphisms explicit, so that applying one
never asks the elaborator to solve for an object. The one place an identity morphism between two
spellings of a single object has to be recognised — the component of
`CategoryTheory.Functor.mapHomotopyCategoryFactors`, which is `CategoryTheory.Iso.refl` — is
taken in two term-mode steps, a `congrArg` into `CategoryTheory.Functor.map_id`, because `rw` on
it reports that the motive is not type-correct.

**The general form from the quotient form.** An object of `HomotopyCategory C₁ c` is a structure
with one field, so `K` and `(HomotopyCategory.quotient _ _).obj K.as` are definitionally equal and
`..._Qh` is `..._Qh_quotient` at `K.as`.

## References

* [Stacks Project, Remark 20.34.12 (Tag 0G78)](https://stacks.math.columbia.edu/tag/0G78)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits

namespace CategoryTheory.Functor

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **The components of `CategoryTheory.Functor.mapDerivedCategoryHomologyIso` at the image of a
complex.** At `DerivedCategory.Q.obj M` the comparison is the datum it was lifted from: the
factorisation of `F.mapDerivedCategory` through `Q`, the factorisation of the homology functor of
`D(C₂)` through `Q`, the termwise comparison `mapHomologicalComplexHomologyIso`, and the
factorisation of the homology functor of `D(C₁)` through `Q`, inverted. -/
theorem mapDerivedCategoryHomologyIso_hom_app_Q (n : ℤ) (M : CochainComplex C₁ ℤ) :
    (F.mapDerivedCategoryHomologyIso n).hom.app (DerivedCategory.Q.obj M) =
      (DerivedCategory.homologyFunctor C₂ n).map (F.mapDerivedCategoryFactors.hom.app M) ≫
        (DerivedCategory.homologyFunctorFactors C₂ n).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
          (F.mapHomologicalComplexHomologyIso (ComplexShape.up ℤ) n).hom.app M ≫
            F.map ((DerivedCategory.homologyFunctorFactors C₁ n).inv.app M) := by
  have h : (F.mapDerivedCategoryHomologyIso n).hom = Localization.liftNatTrans
      DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
      ((F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⋙
        DerivedCategory.homologyFunctor C₂ n)
      (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor C₁ n ⋙ F)
      (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ n)
      (DerivedCategory.homologyFunctor C₁ n ⋙ F)
      (F.mapDerivedCategoryHomologyIsoAux n).hom := rfl
  rw [h, Localization.liftNatTrans_app]
  simp only [Functor.mapDerivedCategoryHomologyIsoAux, Iso.trans_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.symm_hom,
    Localization.Lifting.compRight_iso, Localization.Lifting.compLeft_iso, Iso.refl_inv,
    NatTrans.id_app, Category.id_comp, Category.comp_id]
  rfl

end CategoryTheory.Functor

end
