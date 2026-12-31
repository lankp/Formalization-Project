/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/Components.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Varieties.NumericalIntersection
public import SchemeTheory.Varieties.NumericalIntersectionLeadingTerm

/-!
# The intersection number as a sum over the top-dimensional components

Let `k` be a field, let `X` be a proper scheme over `k`, let `i : Z ⟶ X` be a closed subscheme
of dimension `d` and let `𝓛_1, …, 𝓛_d` be invertible `𝒪_X`-modules. Let `Z_1, …, Z_t` be the
irreducible components of `Z` of dimension `d`, with generic points `ξ_i` and multiplicities
`m_i = length_{𝒪_{X, ξ_i}} 𝒪_{Z, ξ_i}`. Then

`(𝓛_1 ⋯ 𝓛_d · Z) = ∑_i m_i (𝓛_1 ⋯ 𝓛_d · Z_i)`.

## Main results

* `AlgebraicGeometry.topologicalKrullDim_subscheme_le_of_topDimIntegralSubscheme`: the components
  `Z_i` have dimension at most `d`.
* `AlgebraicGeometry.intersectionNumber_eq_sum_topDimComponents`: the formula.

## References

* [Stacks Project, Tag 0BES](https://stacks.math.columbia.edu/tag/0BES)
* [Stacks Project, Tag 0BEN](https://stacks.math.columbia.edu/tag/0BEN)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

attribute [local instance] twistedSheaf_isCoherent isCoherent_pushforward_of_isClosedImmersion
  DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent

/-! ### The intersection number as a sum over the components -/

/-- The support of `i_*𝒪_Z`, for `i : Z ⟶ X` a closed subscheme of dimension `d`, has dimension
`d`. -/
private theorem topologicalKrullDim_supp_pushforward_unitModule {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] {d : ℕ} (hd : topologicalKrullDim Z = (d : WithBot ℕ∞)) :
    topologicalKrullDim (_root_.SheafOfModules.supp
      ((Scheme.Modules.pushforward i).obj (DCAG.Ample.unitModule Z))) = (d : WithBot ℕ∞) := by
  rw [DCAG.Chow.supp_pushforwardStructureSheaf i, topologicalKrullDim_range_eq i]
  exact hd

/-- Let `i : Z ⟶ X` be a closed subscheme of dimension `d`. A top-dimensional integral component of
the support of `i_*𝒪_Z` has dimension at most `d`, so its intersection number with `d` invertible
modules is defined. -/
theorem topologicalKrullDim_subscheme_le_of_topDimIntegralSubscheme {X Z : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] {d : ℕ}
    (hd : topologicalKrullDim Z = (d : WithBot ℕ∞))
    (W : TopDimIntegralSubscheme
      ((Scheme.Modules.pushforward i).obj (DCAG.Ample.unitModule Z))) :
    topologicalKrullDim W.1.subscheme ≤ (d : WithBot ℕ∞) := by
  exact le_of_eq (W.2.2.2.trans (topologicalKrullDim_supp_pushforward_unitModule i hd))

private theorem intersectionNumber_subschemeι_eq_sum (k : Type u) [Field k]
    {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i]
    (d : ℕ) (hd : topologicalKrullDim Z = (d : WithBot ℕ∞)) (L : Fin d → X.Modules)
    [∀ j, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)]
    (W : TopDimIntegralSubscheme ((Scheme.Modules.pushforward i).obj (DCAG.Ample.unitModule Z))) :
    ((intersectionNumber k f W.1.subschemeι d
        (topologicalKrullDim_subscheme_le_of_topDimIntegralSubscheme i hd W) L : ℤ) : ℚ) =
      ∑ T : Finset (Fin d), (-1 : ℚ) ^ (d - T.card) *
        (componentTwistEulerCharacteristic k f L W (fun j ↦ if j ∈ T then 1 else 0) : ℚ) := by
  rw [intersectionNumber_eq_sum_eulerCharacteristic]
  push_cast
  exact Finset.sum_congr rfl fun T _ ↦ rfl

/-- The `d`-fold mixed difference of `χ(Z, −) - ∑ m_W χ(W, −)` vanishes, `W` running over the
`d`-dimensional components of `Z` with multiplicities `m_W`: this difference is a polynomial of
degree less than `d`. -/
private theorem sum_neg_one_pow_mul_eulerCharacteristic_sub_eq_zero (k : Type u) [Field k]
    {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Z]
    (d : ℕ) (hd : topologicalKrullDim Z = (d : WithBot ℕ∞)) (L : Fin d → X.Modules)
    [∀ j, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)] :
    ∑ T : Finset (Fin d), (-1 : ℚ) ^ (d - T.card) *
      (((@eulerCharacteristic k _ Z (i ≫ f) inferInstance
            (twistedSheaf (DCAG.Ample.unitModule Z)
              (fun j ↦ (Scheme.Modules.pullback i).obj (L j))
              (fun j ↦ if j ∈ T then 1 else 0)) inferInstance : ℤ) : ℚ) -
        ∑ᶠ W : TopDimIntegralSubscheme
            ((Scheme.Modules.pushforward i).obj (DCAG.Ample.unitModule Z)),
          (DCAG.Chow.sheafMultiplicity
              ((Scheme.Modules.pushforward i).obj (DCAG.Ample.unitModule Z)) W.genericPt : ℚ) *
            (componentTwistEulerCharacteristic k f L W
              (fun j ↦ if j ∈ T then 1 else 0) : ℚ)) = 0 := by
  obtain ⟨P, hPdeg, hPeval⟩ := exists_eulerPolynomial_sub_topDimComponents_totalDegree_lt k f L
    ((Scheme.Modules.pushforward i).obj (DCAG.Ample.unitModule Z))
  rw [topologicalKrullDim_supp_pushforward_unitModule i hd] at hPdeg
  have hdeg : P = 0 ∨ P.totalDegree < d := hPdeg.imp_right fun h ↦ by exact_mod_cast h
  have hdegle : P.totalDegree ≤ d := by
    rcases hdeg with h | h
    · simp [h]
    · exact h.le
  have hcoeff : P.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) = 0 := by
    rcases hdeg with h | h
    · simp [h]
    · exact MvPolynomial.coeff_equivFunOnFinite_symm_one_eq_zero_of_totalDegree_lt h
  rw [← hcoeff, ← MvPolynomial.sum_neg_one_pow_mul_eval_indicator_eq_coeff_one P hdegle]
  refine Finset.sum_congr rfl fun T _ ↦ congrArg _ ?_
  have h := hPeval fun j ↦ if j ∈ T then (1 : ℤ) else 0
  rw [show (fun j : Fin d ↦ (((if j ∈ T then (1 : ℤ) else 0) : ℤ) : ℚ)) =
      fun j : Fin d ↦ if j ∈ T then (1 : ℚ) else 0 from
    funext fun j ↦ by split_ifs <;> simp] at h
  rw [h]
  exact congrArg (fun m : ℤ ↦ (m : ℚ) - _)
    (eulerCharacteristic_twistedSheaf_pushforward_of_isClosedImmersion k i f L
      (DCAG.Ample.unitModule Z) _ inferInstance inferInstance).symm

/-- **[Stacks, Tag 0BES]** Let `k` be a field, let `X` be proper over `k`, let `i : Z ⟶ X` be a
closed subscheme of dimension `d` and let `𝓛_1, …, 𝓛_d` be invertible `𝒪_X`-modules. Let `Z_1, …,
Z_t` be the irreducible components of `Z` of dimension `d`, with generic points `ξ_i` and
multiplicities `m_i = length_{𝒪_{X, ξ_i}} 𝒪_{Z, ξ_i}`. Then

`(𝓛_1 ⋯ 𝓛_d · Z) = ∑_i m_i (𝓛_1 ⋯ 𝓛_d · Z_i)`. -/
@[stacks 0BES "the intersection number is the length-weighted sum of the intersection numbers
of the top-dimensional irreducible components"]
theorem intersectionNumber_eq_sum_topDimComponents (k : Type u) [Field k]
    {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i]
    (d : ℕ) (hd : topologicalKrullDim Z = (d : WithBot ℕ∞)) (L : Fin d → X.Modules)
    [∀ j, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)] :
    intersectionNumber k f i d hd.le L =
      ∑ᶠ W : TopDimIntegralSubscheme
          ((Scheme.Modules.pushforward i).obj (DCAG.Ample.unitModule Z)),
        DCAG.Chow.sheafMultiplicity
            ((Scheme.Modules.pushforward i).obj (DCAG.Ample.unitModule Z)) W.genericPt *
          intersectionNumber k f W.1.subschemeι d
            (topologicalKrullDim_subscheme_le_of_topDimIntegralSubscheme i hd W) L := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := ⟨⟩
  set F := (Scheme.Modules.pushforward i).obj (DCAG.Ample.unitModule Z)
  have := finite_topDimIntegralSubscheme k f F
  have := Fintype.ofFinite (TopDimIntegralSubscheme F)
  have hzero := sum_neg_one_pow_mul_eulerCharacteristic_sub_eq_zero k f i d hd L
  simp only [mul_sub] at hzero
  rw [Finset.sum_sub_distrib, sub_eq_zero] at hzero
  refine Int.cast_injective (α := ℚ) ?_
  rw [finsum_eq_sum_of_fintype, intersectionNumber_eq_sum_eulerCharacteristic]
  push_cast
  rw [hzero]
  simp only [intersectionNumber_subschemeι_eq_sum k f i d hd L, finsum_eq_sum_of_fintype,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun T _ ↦ by ring

end AlgebraicGeometry
