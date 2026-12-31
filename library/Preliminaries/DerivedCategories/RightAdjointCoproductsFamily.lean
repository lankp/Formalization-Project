/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/RightAdjointCoproductsFamily.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.CompactObjects.ThickSubcategory
public import Preliminaries.DerivedCategories.CompactObjects.CellStructure
public import Preliminaries.DerivedCategories.CompactObjects.CompactGenerators

/-!
# Right adjoints that preserve coproducts

Let `L ⊣ R` be an adjunction of functors between pretriangulated categories with coproducts, where
`L` is compatible with the shifts.

## Main results

* `CategoryTheory.Pretriangulated.preservesColimitsOfShape_discrete_of_isCompactObject_map_ofObj`:
  if `L` maps the objects of a weakly generating family of compact objects to compact objects, then
  `R` preserves coproducts.
* `preservesCoproducts_of_isCompactlyGenerated_of_isCompactObject_map` in the same namespace:
  if the source of `L` is compactly generated and `L` preserves compact objects, then `R` preserves
  coproducts.

## References

* [Stacks Project, Tag 0A9R](https://stacks.math.columbia.edu/tag/0A9R)
* [Stacks Project, Tag 09SQ](https://stacks.math.columbia.edu/tag/09SQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Pretriangulated

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  {L : D ⥤ C} {R : C ⥤ D} [L.Additive] [R.Additive] [L.CommShift ℤ]

omit [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [L.CommShift ℤ] in
/-- Let `L ⊣ R` be an adjunction and `A` an object such that `A` and `L(A)` are compact. Then
`Hom(A, -)` maps `∐ R(Xᵢ) ⟶ R(∐ Xᵢ)` to a bijection. -/
private lemma bijective_comp_sigmaComparison (adj : L ⊣ R) {A : D} (hA : IsCompactObject.{w} A)
    (hLA : IsCompactObject.{w} (L.obj A)) {I : Type w} (X : I → C) :
    Function.Bijective (fun f : A ⟶ ∐ (fun i ↦ R.obj (X i)) ↦ f ≫ sigmaComparison R X) := by
  classical
  have hsquare : (fun f : A ⟶ ∐ (fun i ↦ R.obj (X i)) ↦ f ≫ sigmaComparison R X) ∘
      cofanMap A (Limits.Sigma.ι (fun i ↦ R.obj (X i))) =
        cofanMap A (fun i ↦ R.map (Limits.Sigma.ι X i)) := by
    funext x
    have h := cofanMap_naturality A (Limits.Sigma.ι (fun i ↦ R.obj (X i)))
      (fun i ↦ R.map (Limits.Sigma.ι X i)) (fun i ↦ 𝟙 _) (sigmaComparison R X)
      (fun i ↦ by simp) x
    have hid : (DirectSum.map fun i ↦ Preadditive.rightComp A (𝟙 (R.obj (X i)))) x = x := by
      ext i
      simp [DirectSum.map_apply, Preadditive.rightComp]
    rw [hid] at h
    exact h.symm
  exact (Function.Bijective.of_comp_iff _
    (bijective_cofanMap A hA (Limits.Sigma.ι (fun i ↦ R.obj (X i))) (coproductIsCoproduct _))).1
      (hsquare ▸ bijective_cofanMap_of_adjunction adj A hLA (Limits.Sigma.ι X)
        (coproductIsCoproduct X))

/-- Let `L ⊣ R` be an adjunction, where `L` is compatible with the shifts, and let `E` be a weakly
generating family of compact objects of the source of `L`. If the objects `L(E i)` are compact, then
`R` preserves coproducts. -/
theorem preservesColimitsOfShape_discrete_of_isCompactObject_map_ofObj (adj : L ⊣ R)
    {ι : Type*} (E : ι → D) (hE : (ObjectProperty.ofObj E).IsWeakTriangulatedGenerator)
    (hcompact : ∀ i, IsCompactObject.{w} (E i)) (hmap : ∀ i, IsCompactObject.{w} (L.obj (E i)))
    (I : Type w) : PreservesColimitsOfShape (Discrete I) R := by
  let compactC : ObjectProperty C := IsCompactObject.{w}
  let compactD : ObjectProperty D := IsCompactObject.{w}
  obtain ⟨_, _, -⟩ :=
    isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject
      (D := C)
  obtain ⟨_, _, -⟩ :=
    isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject
      (D := D)
  constructor
  intro diagram
  let family := diagram.obj ∘ Discrete.mk
  have hbij (A : D) (hA : ((ObjectProperty.ofObj E).shiftClosure ℤ) A) : Function.Bijective
      (fun f : A ⟶ ∐ (fun i ↦ R.obj (family i)) ↦ f ≫ sigmaComparison R family) := by
    obtain ⟨original, degree, iso, horiginal⟩ := hA
    obtain ⟨i, rfl⟩ := (ObjectProperty.ofObj_iff E original).1 horiginal
    exact bijective_comp_sigmaComparison adj
      (compactD.prop_of_iso iso.symm (compactD.le_shift degree _ (hcompact i)))
      (compactC.prop_of_iso (L.mapIso iso ≪≫ (L.commShiftIso degree).app (E i)).symm
        (compactC.le_shift degree _ (hmap i))) family
  have : IsIso (sigmaComparison R family) :=
    isIso_of_rightOrthogonal_eq_zero hE _
      (fun {A} hA η ↦ ⟨((hbij A hA).2 η).choose, ((hbij A hA).2 η).choose_spec.symm⟩)
      (fun {A} hA ζ hζ ↦ (hbij A hA).1 (by simpa using hζ))
  have : PreservesColimit (Discrete.functor family) R :=
    PreservesCoproduct.of_iso_comparison _ _
  exact preservesColimit_of_iso_diagram _ Discrete.natIsoFunctor.symm

/-- Let `L ⊣ R` be an adjunction, where `L` is compatible with the shifts. If the source of `L` is
compactly generated and `L` preserves compact objects, then `R` preserves coproducts. -/
theorem preservesCoproducts_of_isCompactlyGenerated_of_isCompactObject_map (adj : L ⊣ R)
    (hD : IsCompactlyGenerated.{w} D)
    (hmap : ∀ K : D, IsCompactObject.{w} K → IsCompactObject.{w} (L.obj K)) :
    ∀ I : Type w, PreservesColimitsOfShape (Discrete I) R := by
  obtain ⟨ι, E, hEc, hE⟩ := hD
  exact preservesColimitsOfShape_discrete_of_isCompactObject_map_ofObj adj E hE hEc
    fun i ↦ hmap _ (hEc i)

end CategoryTheory.Pretriangulated

end
