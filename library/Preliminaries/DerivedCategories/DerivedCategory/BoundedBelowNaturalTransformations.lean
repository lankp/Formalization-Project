/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/BoundedBelowNaturalTransformations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.BaseChange
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.CartesianObjectsLocalizing
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.DerivedCategory.TruncationLevelHomology
public import Preliminaries.Injectives.DerivedCategory.LocallySmall

/-!
# Natural transformations at bounded below objects

Let `η : H₁ ⟶ H₂` be a natural transformation of triangulated functors `D(C) ⥤ D(D)` that carry
`D^{≥ m}` into `D^{≥ m}` for all `m`, and let `K` be bounded below.  If `η` is an isomorphism at
every `H^q(K)`, placed in degree zero, then it is one at `K`.

## Main results

* `CategoryTheory.ObjectProperty.prop_of_isGE_of_isLE`: a triangulated subcategory contains a
  bounded object if it contains its cohomology objects.
* `CategoryTheory.NatTrans.isIso_app_of_isGE`: the statement above.

## References

* [Stacks Project, Tag 0D7T](https://stacks.math.columbia.edu/tag/0D7T)
* [Stacks Project, Tag 0D7S](https://stacks.math.columbia.edu/tag/0D7S)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]

namespace CategoryTheory.ObjectProperty

variable (P : ObjectProperty (DerivedCategory C)) [P.IsClosedUnderIsomorphisms]
  [P.IsStableUnderShift ℤ]

/-- If a property stable under the shift holds for `M` placed in degree zero, then it holds for `M`
placed in degree `q`. -/
theorem prop_singleFunctor_obj (M : C) (q : ℤ) (hM : P ((singleFunctor C 0).obj M)) :
    P ((singleFunctor C q).obj M) :=
  P.prop_of_iso (((singleFunctors C).shiftIso (-q) q 0 (by lia)).app M) (P.le_shift (-q) _ hM)

/-- Let `P` be closed under isomorphisms, shifts and extensions, and let `K` be an object with
cohomology in the degrees `[a, a + n]`.  If `P` holds for the cohomology objects of `K`, placed in
degree zero, then it holds for `K`. -/
theorem prop_of_isGE_of_isLE [P.IsTriangulatedClosed₂] (a : ℤ) (n : ℕ) (K : DerivedCategory C)
    (hGE : K.IsGE a) (hLE : K.IsLE (a + n))
    (hH : ∀ q : ℤ, a ≤ q → q ≤ a + n → P ((singleFunctor C 0).obj ((homologyFunctor C q).obj K))) :
    P K :=
  TStructure.t.prop_of_prop_truncGELT P a n K hGE hLE fun q hq hq' ↦
    P.prop_of_iso ((truncGELTIsoHomologyFunctorCompSingleFunctor q).app K).symm
      (P.prop_singleFunctor_obj _ q (hH q hq hq'))

end CategoryTheory.ObjectProperty

namespace CategoryTheory.NatTrans

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory D]
  {H₁ H₂ : DerivedCategory C ⥤ DerivedCategory D}
  [H₁.CommShift ℤ] [H₂.CommShift ℤ] [H₁.IsTriangulated] [H₂.IsTriangulated]
  (η : H₁ ⟶ H₂) [NatTrans.CommShift η ℤ]

/-- For `K` in `D^{≥ a}` and `a ≤ q`, the transformation `η` is an isomorphism at `τ^{<q+1} K` if it
is one at the cohomology objects of `K`. -/
private theorem isIso_app_truncLT_obj (K : DerivedCategory C) {a q : ℤ} (hq : a ≤ q)
    (hGE : K.IsGE a)
    (hH : ∀ q : ℤ, IsIso (η.app ((singleFunctor C 0).obj ((homologyFunctor C q).obj K)))) :
    IsIso (η.app ((TStructure.t.truncLT (q + 1)).obj K)) := by
  let P : ObjectProperty (DerivedCategory C) := fun K ↦ IsIso (η.app K)
  have : P.IsTriangulated := DCAG.DerivedCategoryComparisons.isIso_app_isTriangulated H₁ H₂ η
  have : P.IsClosedUnderIsomorphisms :=
    DCAG.DerivedCategoryComparisons.isIso_app_isClosedUnderIsomorphisms η
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = a + n := ⟨(q - a).toNat, by lia⟩
  exact P.prop_of_isGE_of_isLE a n _ (inferInstanceAs (TStructure.t.IsGE _ a))
    (TStructure.t.isLE_truncLT_obj K (a + n + 1) (a + n)) fun p _ hp ↦
      P.prop_of_iso ((singleFunctor C 0).mapIso
        ((truncLTCompHomologyFunctorIso (a + n + 1) p (by lia)).app K)).symm (hH p)

/-- Let `H₁` and `H₂` carry `D^{≥ m}` into `D^{≥ m}` for all `m`, and let `K` be an object of
`D^{≥ a}`.  If `η` is an isomorphism at the cohomology objects of `K`, placed in degree zero, then
it is one at `K`. -/
theorem isIso_app_of_isGE
    (hH₁ : ∀ (L : DerivedCategory C) (m : ℤ), L.IsGE m → (H₁.obj L).IsGE m)
    (hH₂ : ∀ (L : DerivedCategory C) (m : ℤ), L.IsGE m → (H₂.obj L).IsGE m)
    (K : DerivedCategory C) (a : ℤ) (hGE : K.IsGE a)
    (hH : ∀ q : ℤ, IsIso (η.app ((singleFunctor C 0).obj ((homologyFunctor C q).obj K)))) :
    IsIso (η.app K) := by
  rw [isIso_iff]
  intro q
  obtain hq | hq := lt_or_ge q a
  · have := hH₁ K a hGE
    have := hH₂ K a hGE
    exact ((H₁.obj K).isZero_of_isGE a q hq).isIso ((H₂.obj K).isZero_of_isGE a q hq) _
  · have hT := TStructure.t.triangleLTGE_distinguished (q + 1) K
    have hV : ((TStructure.t.truncGE (q + 1)).obj K).IsGE (q + 1) :=
      inferInstanceAs (TStructure.t.IsGE _ (q + 1))
    have h₁ := isIso_homologyMap_mor₁_of_isGE₃ _ (H₁.map_distinguished _ hT) q (q + 1)
      (hH₁ _ _ hV) (by lia)
    have h₂ := isIso_homologyMap_mor₁_of_isGE₃ _ (H₂.map_distinguished _ hT) q (q + 1)
      (hH₂ _ _ hV) (by lia)
    have := isIso_app_truncLT_obj η K hq hGE hH
    exact (η.isIso_map_app_iff (homologyFunctor D q) _ h₁ h₂).1
      ((homologyFunctor D q).map_isIso (η.app ((TStructure.t.truncLT (q + 1)).obj K)))

end CategoryTheory.NatTrans
