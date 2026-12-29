/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/SerreSubcategoryBounded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Localization.Equivalence
public import Mathlib.CategoryTheory.Triangulated.LocalizingSubcategory
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowCoreflection
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedSerreInducedTStructure
public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The bounded versions of `D(𝒜)/D_ℬ(𝒜) = D(𝒜/ℬ)`

Let `𝒜` be an abelian category, `ℬ ⊆ 𝒜` a Serre subcategory and `v : 𝒜 ⥤ 𝒜/ℬ` the quotient
functor, and assume `v` has a fully faithful left adjoint `u`. [Stacks, Tag 06XM] states that
`D(𝒜)/D_ℬ(𝒜) = D(𝒜/ℬ)` *and similarly for the bounded versions*. The unbounded statement is
`SerreClassLocalization.isLocalization_mapDerivedCategory_of_leftAdjoint` (in the namespace
`CategoryTheory.ObjectProperty`); this file proves the three bounded ones:

  `D⁺(𝒜)/D⁺_ℬ(𝒜) = D⁺(𝒜/ℬ)`, `D⁻(𝒜)/D⁻_ℬ(𝒜) = D⁻(𝒜/ℬ)`, `Dᵇ(𝒜)/Dᵇ_ℬ(𝒜) = Dᵇ(𝒜/ℬ)`.

Each says that the action of `v` on the bounded derived category (`DerivedCategory.Plus`,
`DerivedCategory.Minus`, `DerivedCategory.Bounded` of Mathlib, the full subcategories of `D(𝒜)`
of the objects with bounded below, above, or both, cohomology) is a localization functor for
the morphisms whose cone has all its cohomology objects in `ℬ`: the Verdier quotient of the
bounded derived category by its triangulated subcategory `D^?_ℬ(𝒜)`.

## Main definitions

* `CategoryTheory.Functor.mapDerivedCategoryMinus`,
  `CategoryTheory.Functor.mapDerivedCategoryBounded`: the action of an exact functor on the
  bounded above and on the bounded derived categories, next to the repository's
  `CategoryTheory.Functor.mapDerivedCategoryPlus`.

## Main results

* `DerivedCategoryB.isVerdierRightLocalizing_plus` and
  `DerivedCategoryB.isVerdierLeftLocalizing_minus`: for a weak Serre subcategory `ℬ`, `D⁺(𝒜)` is
  right `D_ℬ(𝒜)`-localizing and `D⁻(𝒜)` is left `D_ℬ(𝒜)`-localizing in the sense of Verdier.
* `SerreClassLocalization.isLocalization_mapDerivedCategoryPlus_of_leftAdjoint`,
  `..._mapDerivedCategoryMinus_of_leftAdjoint` and `..._mapDerivedCategoryBounded_of_leftAdjoint`
  (in the namespace `CategoryTheory.ObjectProperty`): the three bounded versions of
  [Stacks, Tag 06XM].

## Implementation notes

The bounded statements are deduced from the unbounded one; the source says only "similarly". A
triangulated subcategory `𝒜'` of `D(𝒜)` which is right or left localizing for `D_ℬ(𝒜)` in the
sense of Verdier has `𝒜'/(𝒜' ∩ D_ℬ(𝒜)) ⥤ D(𝒜)/D_ℬ(𝒜)` fully faithful
(`Mathlib.CategoryTheory.Triangulated.LocalizingSubcategory`), so as soon as the restricted
functor `𝒜' ⥤ D^?(𝒜/ℬ)` is essentially surjective it is a localization, by
`CategoryTheory.LocalizerMorphism.isLocalization_of_isLocalizedFullyFaithful`.

* The localizing conditions are the truncations: a morphism `X ⟶ Y` with `X ∈ D_ℬ(𝒜)` and
  `Y ≥ n` factors through `τ^{≥n}X`, which lies in `D⁺(𝒜) ∩ D_ℬ(𝒜)`; dually a morphism
  `X ⟶ Y` with `X ≤ n` and `Y ∈ D_ℬ(𝒜)` factors through `τ^{≤n}Y`.
* The bounded derived category is not right or left localizing inside `D(𝒜)` by a single
  truncation, so it is treated inside `D⁺(𝒜)`: there it is the bounded above part, which is left
  localizing for `D⁺_ℬ(𝒜)` by the same `τ^{≤n}` argument, `τ^{≤n}` preserving boundedness below.
  The result is transported along the identification of `Dᵇ(𝒜)` with that full subcategory of
  `D⁺(𝒜)`.
* Essential surjectivity uses `u`: an object of `D^?(𝒜/ℬ)` is represented by a complex `K`
  which is strictly bounded in the same way, `u` applied termwise to `K` is again strictly
  bounded, and `v u ≅ 𝟭` identifies its image with `K`.

## References

* [Stacks project, Tag 06XM](https://stacks.math.columbia.edu/tag/06XM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated

universe w w' v v' u u'

/-! ### Exact functors on the bounded above and bounded derived categories -/

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The action of an exact functor on the bounded derived category: the restriction of its
action on the unbounded derived category, which preserves boundedness on both sides. -/
def mapDerivedCategoryBounded : DerivedCategory.Bounded C ⥤ DerivedCategory.Bounded D :=
  DerivedCategory.TStructure.t.bounded.lift (DerivedCategory.Bounded.ι ⋙ F.mapDerivedCategory)
    (fun X ↦ by
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := X.property
      have : X.obj.IsLE b := hb
      exact ⟨⟨a, F.isGE_obj_mapDerivedCategory X.obj a ha⟩,
        ⟨b, DCAG.Homology.isLE_mapDerivedCategory_obj F X.obj b⟩⟩)

end CategoryTheory.Functor

/-! ### The bounded derived categories are localizing for `D_ℬ(𝒜)` -/

namespace DerivedCategoryB

open DerivedCategory ObjectProperty WeakSerre

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  (B : ObjectProperty A) [B.IsWeakSerreClass]

/-- `D⁺(𝒜)` is right `D_ℬ(𝒜)`-localizing: a morphism `X ⟶ Y` with `X ∈ D_ℬ(𝒜)` and `Y ≥ n`
factors through `τ^{≥n}X ∈ D⁺(𝒜) ∩ D_ℬ(𝒜)`. -/
instance isVerdierRightLocalizing_plus :
    (TStructure.t : TStructure (DerivedCategory A)).plus.IsVerdierRightLocalizing
      (derivedCategoryB B) where
  fac {X Y} f hX hY := by
    obtain ⟨n, hn⟩ := hY
    have := hn
    exact ⟨(TStructure.t.truncGE n).obj X, (TStructure.t.truncGEπ n).app X,
      TStructure.t.descTruncGE f n, ⟨n, inferInstance⟩,
      derivedCategoryB_truncGE_obj B (isWeakSerre_of_isWeakSerreClass B) n X hX,
      TStructure.t.π_descTruncGE f n⟩

/-- `D⁻(𝒜)` is left `D_ℬ(𝒜)`-localizing: a morphism `X ⟶ Y` with `X ≤ n` and `Y ∈ D_ℬ(𝒜)`
factors through `τ^{≤n}Y ∈ D⁻(𝒜) ∩ D_ℬ(𝒜)`. -/
instance isVerdierLeftLocalizing_minus :
    (TStructure.t : TStructure (DerivedCategory A)).minus.IsVerdierLeftLocalizing
      (derivedCategoryB B) where
  fac {X Y} f hX hY := by
    obtain ⟨n, hn⟩ := hX
    have := hn
    exact ⟨(TStructure.t.truncLE n).obj Y, TStructure.t.liftTruncLE f n,
      (TStructure.t.truncLEι n).app Y, ⟨n, inferInstance⟩,
      derivedCategoryB_truncLT_obj B (isWeakSerre_of_isWeakSerreClass B) (n + 1) Y hY,
      TStructure.t.liftTruncLE_ι f n⟩

/-- Inside `D⁺(𝒜)`, the bounded above objects are left `D⁺_ℬ(𝒜)`-localizing: a morphism
`X ⟶ Y` of `D⁺(𝒜)` with `X ≤ n` and `Y ∈ D_ℬ(𝒜)` factors through `τ^{≤n}Y`, which is still
bounded below. -/
instance isVerdierLeftLocalizing_minus_inverseImage_plus :
    ((TStructure.t : TStructure (DerivedCategory A)).minus.inverseImage
      (Plus.ι (C := A))).IsVerdierLeftLocalizing ((derivedCategoryB B).inverseImage Plus.ι) where
  fac {X Y} f hX hY := by
    obtain ⟨n, hn⟩ := hX
    obtain ⟨m, hm⟩ := Y.property
    have : TStructure.t.IsLE X.obj n := hn
    have := hm
    let Z : Plus A := ⟨(TStructure.t.truncLE n).obj Y.obj, ⟨m, inferInstance⟩⟩
    exact ⟨Z, ObjectProperty.homMk (TStructure.t.liftTruncLE f.hom n),
      ObjectProperty.homMk ((TStructure.t.truncLEι n).app Y.obj),
      ⟨n, (inferInstance : TStructure.t.IsLE ((TStructure.t.truncLE n).obj Y.obj) n)⟩,
      derivedCategoryB_truncLT_obj B (isWeakSerre_of_isWeakSerreClass B) (n + 1) Y.obj hY,
      ObjectProperty.hom_ext _ (TStructure.t.liftTruncLE_ι f.hom n)⟩

end DerivedCategoryB

