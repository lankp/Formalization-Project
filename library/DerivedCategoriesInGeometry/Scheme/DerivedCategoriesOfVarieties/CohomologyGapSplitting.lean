/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/CohomologyGapSplitting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ExtVanishingRegular
public import Preliminaries.DerivedCategories.Elementary
public import SchemeTheory.ConstructionsOfSchemes.CoherentAbelian.SchemeModules

/-!
# Splitting a bounded coherent complex across a gap in its cohomology

Let `X` be a regular Noetherian scheme of dimension `d`, `K` an object of `D^b_{Coh}(𝒪_X)` and `a`
an integer with `H^i(K) = 0` for `a < i < a + d`. Then `K` is the direct sum of `τ^{≤ a + d - 1} K`
and `τ^{≥ a + d} K`. For `d > 0` the first summand is `τ^{≤ a} K`.

## Main results

* `AlgebraicGeometry.exists_iso_biprod_truncLE_truncGE`: the splitting, for every `d`.
* `AlgebraicGeometry.exists_iso_biprod_truncations`: the splitting with `τ^{≤ a} K`, for `d > 0`.

## References

* [Stacks Project, Tag 0FZ4](https://stacks.math.columbia.edu/tag/0FZ4), whose statement needs `d >
  0`: for `d = 0` the truncations `τ^{≤ a}` and `τ^{≥ a}` both keep `H^a(K)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

/-! ### Coherence of the cohomology of a truncation -/

/-- A zero sheaf of modules is coherent. -/
private theorem isCoherent_of_isZero {X : Scheme.{u}} {M : X.Modules} (hM : IsZero M) :
    M.IsCoherent :=
  have := DCAG.SheafOfModules.coherentModules_containsZero (R := X.ringCatSheaf)
  have := DCAG.SheafOfModules.coherentModules_isClosedUnderIsomorphisms (R := X.ringCatSheaf)
  ObjectProperty.prop_of_isZero (P := fun M : SheafOfModules X.ringCatSheaf ↦ M.IsCoherent) hM

/-- In degrees `≤ c` the map from `τ^{≤ c} K` to `K` is an isomorphism on cohomology. -/
private theorem isIso_homologyMap_truncLEι_app {X : Scheme.{u}} (K : DerivedCategory X.Modules)
    (c i : ℤ) (hic : i ≤ c) :
    IsIso ((DerivedCategory.homologyFunctor X.Modules i).map
      ((DerivedCategory.TStructure.t.truncLEι c).app K)) :=
  DerivedCategory.isIso_homologyMap_truncLTι_app (c + 1) i (by lia) K

/-- The truncation `τ^{≤ c}` of an object with coherent cohomology has coherent cohomology. -/
private theorem isCoherent_homology_truncLE_obj {X : Scheme.{u}} (K : DerivedCategory X.Modules)
    (hK : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj K).IsCoherent) (c i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((DerivedCategory.TStructure.t.truncLE c).obj K)).IsCoherent := by
  by_cases hic : i ≤ c
  · have := isIso_homologyMap_truncLEι_app K c i hic
    exact AlgebraicGeometry.isCoherent_of_moduleIso
      (asIso ((DerivedCategory.homologyFunctor X.Modules i).map
        ((DerivedCategory.TStructure.t.truncLEι c).app K))).symm (hK i)
  · exact isCoherent_of_isZero (DerivedCategory.isZero_of_isLE _ c i (by lia))

/-- The truncation `τ^{≥ c}` of an object with coherent cohomology has coherent cohomology. -/
private theorem isCoherent_homology_truncGE_obj {X : Scheme.{u}} (K : DerivedCategory X.Modules)
    (hK : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj K).IsCoherent) (c i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((DerivedCategory.TStructure.t.truncGE c).obj K)).IsCoherent := by
  by_cases hic : c ≤ i
  · have := DerivedCategory.isIso_homologyMap_truncGEπ_app c i hic K
    exact AlgebraicGeometry.isCoherent_of_moduleIso
      (asIso ((DerivedCategory.homologyFunctor X.Modules i).map
        ((DerivedCategory.TStructure.t.truncGEπ c).app K))) (hK i)
  · exact isCoherent_of_isZero (DerivedCategory.isZero_of_isGE _ c i (by lia))

/-- The shift of an object with coherent cohomology has coherent cohomology. -/
private theorem isCoherent_homology_shift {X : Scheme.{u}} (L : DerivedCategory X.Modules)
    (hL : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj L).IsCoherent) (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj (L⟦(1 : ℤ)⟧)).IsCoherent := by
  have e := ((DerivedCategory.homologyFunctor X.Modules 0).shiftIso (1 : ℤ) i (i + 1)
    (by lia)).app L
  have : (((DerivedCategory.homologyFunctor X.Modules 0).shift (i + 1)).obj L).IsCoherent := by
    simpa [DerivedCategory.shift_homologyFunctor] using hL (i + 1)
  simpa [DerivedCategory.shift_homologyFunctor] using
    AlgebraicGeometry.isCoherent_of_moduleIso e.symm this

/-! ### The gap pushes the lower truncation down -/

/-- If `H^i(K) = 0` for `a < i < a + d`, then `τ^{≤ a + d - 1} K` is in degrees `≤ a`. -/
private theorem isLE_truncLE_obj_of_cohomology_gap {X : Scheme.{u}}
    (K : DerivedCategory X.Modules) (a : ℤ) (d : ℕ)
    (hgap : ∀ i : ℤ, a < i → i < a + (d : ℤ) →
      IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj K)) :
    ((DerivedCategory.TStructure.t.truncLE (a + (d : ℤ) - 1)).obj K).IsLE a :=
  (DerivedCategory.isLE_iff _ a).2 fun i hi ↦ by
    by_cases hic : i ≤ a + (d : ℤ) - 1
    · have := isIso_homologyMap_truncLEι_app K (a + (d : ℤ) - 1) i hic
      exact (hgap i hi (by lia)).of_iso
        (asIso ((DerivedCategory.homologyFunctor X.Modules i).map
          ((DerivedCategory.TStructure.t.truncLEι (a + (d : ℤ) - 1)).app K)))
    · exact DerivedCategory.isZero_of_isLE _ (a + (d : ℤ) - 1) i (by lia)

/-! ### The splitting -/

/-- Let `X` be a regular Noetherian scheme of dimension `d`, `K` an object of `D^b_{Coh}(𝒪_X)` and
`a` an integer with `H^i(K) = 0` for `a < i < a + d`. Then `K` is the direct sum of `τ^{≤ a + d - 1}
K` and `τ^{≥ a + d} K`. -/
theorem exists_iso_biprod_truncLE_truncGE (X : Scheme.{u}) [IsNoetherian X]
    (hX : IsRegular X) (d : ℕ) (hd : topologicalKrullDim X = (d : WithBot ℕ∞))
    (K : DerivedCategory X.Modules)
    (hKbdd : DerivedCategory.TStructure.t.bounded K)
    (hKcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj K).IsCoherent)
    (a : ℤ)
    (hgap : ∀ i : ℤ, a < i → i < a + (d : ℤ) →
      IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj K)) :
    Nonempty (K ≅ (DerivedCategory.TStructure.t.truncLE (a + (d : ℤ) - 1)).obj K ⊞
      (DerivedCategory.TStructure.t.truncGE (a + (d : ℤ))).obj K) := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hKbdd
  have : DerivedCategory.TStructure.t.IsGE K m := hm
  have : DerivedCategory.TStructure.t.IsLE K n := hn
  have hA'LE := isLE_truncLE_obj_of_cohomology_gap K a d hgap
  have : (((DerivedCategory.TStructure.t.truncLE (a + (d : ℤ) - 1)).obj K)⟦(1 : ℤ)⟧).IsLE
      (a - 1) :=
    DerivedCategory.TStructure.t.isLE_shift _ a 1 (a - 1) (by lia)
  have hc : a + (d : ℤ) - 1 + 1 = a + (d : ℤ) := by lia
  have hBbdd : DerivedCategory.TStructure.t.bounded
      ((DerivedCategory.TStructure.t.truncGE (a + (d : ℤ))).obj K) :=
    ⟨⟨a + (d : ℤ), inferInstance⟩, ⟨n, inferInstance⟩⟩
  have hA'bdd : DerivedCategory.TStructure.t.bounded
      ((DerivedCategory.TStructure.t.truncLE (a + (d : ℤ) - 1)).obj K) :=
    ⟨⟨m, inferInstance⟩, ⟨a + (d : ℤ) - 1, inferInstance⟩⟩
  have hsub := subsingleton_hom_of_homology_separated_of_isRegular X hX d hd _ _ a hBbdd
    (DerivedCategory.TStructure.t.bounded.le_shift (1 : ℤ) _ hA'bdd)
    (isCoherent_homology_truncGE_obj K hKcoh (a + (d : ℤ)))
    (isCoherent_homology_shift _ (isCoherent_homology_truncLE_obj K hKcoh (a + (d : ℤ) - 1)))
    (fun i hi ↦ DerivedCategory.isZero_of_isGE _ (a + (d : ℤ)) i (by lia))
    (fun i hi ↦ DerivedCategory.isZero_of_isLE _ (a - 1) i (by lia))
  have hT := DerivedCategory.TStructure.t.triangleLEGE_distinguished (a + (d : ℤ) - 1)
    (a + (d : ℤ)) hc K
  set T := (DerivedCategory.TStructure.t.triangleLEGE (a + (d : ℤ) - 1) (a + (d : ℤ)) hc).obj K
  have hδ : T.mor₃ = 0 :=
    (show Subsingleton (T.obj₃ ⟶ T.obj₁⟦(1 : ℤ)⟧) from hsub).elim _ _
  obtain ⟨s, hs⟩ := T.coyoneda_exact₃ hT (𝟙 T.obj₃) (by rw [Category.id_comp, hδ])
  have := isIso_biprod_desc_of_distTriang T hT s hs.symm
  exact ⟨(asIso (biprod.desc T.mor₁ s)).symm⟩

/-- **[Stacks, Tag 0FZ4].** Let `X` be a regular Noetherian scheme of dimension `d > 0`, `K` an
object of `D^b_{Coh}(𝒪_X)` and `a` an integer with `H^i(K) = 0` for `a < i < a + d`. Then `K` is the
direct sum of `τ^{≤ a} K` and `τ^{≥ a + d} K`. -/
@[stacks 0FZ4 "for a scheme of positive dimension"]
theorem exists_iso_biprod_truncations (X : Scheme.{u}) [IsNoetherian X]
    (hX : IsRegular X) (d : ℕ) (hd : topologicalKrullDim X = (d : WithBot ℕ∞)) (hd0 : 0 < d)
    (K : DerivedCategory X.Modules)
    (hKbdd : DerivedCategory.TStructure.t.bounded K)
    (hKcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj K).IsCoherent)
    (a : ℤ)
    (hgap : ∀ i : ℤ, a < i → i < a + (d : ℤ) →
      IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj K)) :
    Nonempty (K ≅ (DerivedCategory.TStructure.t.truncLE a).obj K ⊞
      (DerivedCategory.TStructure.t.truncGE (a + (d : ℤ))).obj K) := by
  obtain ⟨e⟩ := exists_iso_biprod_truncLE_truncGE X hX d hd K hKbdd hKcoh a hgap
  have := isLE_truncLE_obj_of_cohomology_gap K a d hgap
  have : IsIso ((DerivedCategory.TStructure.t.truncLE a).map
      ((DerivedCategory.TStructure.t.truncLEι (a + (d : ℤ) - 1)).app K)) :=
    DerivedCategory.TStructure.t.isIso_truncLE_map_truncLEι_app a (a + (d : ℤ) - 1)
      (by lia) K
  exact ⟨e ≪≫ biprod.mapIso
    ((asIso ((DerivedCategory.TStructure.t.truncLEι a).app
        ((DerivedCategory.TStructure.t.truncLE (a + (d : ℤ) - 1)).obj K))).symm ≪≫
      asIso ((DerivedCategory.TStructure.t.truncLE a).map
        ((DerivedCategory.TStructure.t.truncLEι (a + (d : ℤ) - 1)).app K)))
    (Iso.refl _)⟩

end AlgebraicGeometry
