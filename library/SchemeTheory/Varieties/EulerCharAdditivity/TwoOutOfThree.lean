/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EulerCharAdditivity/TwoOutOfThree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import SchemeTheory.Varieties.EulerCharAdditivity.Basic

/-!
# Additivity of the Euler characteristic from the outer terms of a short exact sequence

Let `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` be a short exact sequence of modules on a scheme over a field. If the
cohomology of `ℱ₁` and of `ℱ₃` in some degree is finite-dimensional, or zero, then so is that of
`ℱ₂`. Hence the Euler characteristic is additive as soon as the cohomology of `ℱ₁` and of `ℱ₃` is
finite-dimensional and vanishes in high degrees.

## Main results

* `Module.finiteDimensional_of_exact`: the middle term of an exact sequence of vector spaces with
  finite-dimensional outer terms is finite-dimensional.
* `AlgebraicGeometry.finiteDimensional_cohomologyOverField_of_shortExact`: finite dimensionality of
  the cohomology of the middle term.
* `AlgebraicGeometry.isZero_cohomologyOverField_of_shortExact`: vanishing of the cohomology of the
  middle term.
* `AlgebraicGeometry.finsum_alternating_finrank_cohomologyOverField_add_of_shortExact_of_outer`:
  additivity of the alternating sum of the dimensions of cohomology.
* `AlgebraicGeometry.eulerCharacteristic_add_of_shortExact_of_outer`: additivity of the Euler
  characteristic.

## References

* [Stacks Project, Tag 08AA](https://stacks.math.columbia.edu/tag/08AA)
* [Stacks Project, Tag 0BEJ](https://stacks.math.columbia.edu/tag/0BEJ)
-/

public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

namespace Module

variable {K : Type*} [Field K]

/-- If `A ⟶ B ⟶ C` is an exact sequence of vector spaces and `A` and `C` are finite-dimensional,
then so is `B`. -/
theorem finiteDimensional_of_exact {A B C : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C] [FiniteDimensional K A]
    [FiniteDimensional K C] (a : A →ₗ[K] B) (b : B →ₗ[K] C) (hab : Function.Exact a b) :
    FiniteDimensional K B := by
  have hrange : Function.Exact a b.rangeRestrict := fun y ↦ by
    rw [← hab y]
    exact Subtype.ext_iff
  exact Module.Finite.of_exact hrange b.surjective_rangeRestrict

end Module

namespace AlgebraicGeometry

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- A zero object of the category of vector spaces is finite-dimensional. -/
theorem finiteDimensional_of_isZero {M : ModuleCat.{u} k} (h : IsZero M) :
    FiniteDimensional k M :=
  have : Subsingleton M := ModuleCat.subsingleton_of_isZero h
  inferInstance

/-- For a short exact sequence `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` of modules on a scheme over `k`, if
`Hⁿ(X, ℱ₁)` and `Hⁿ(X, ℱ₃)` are finite-dimensional, then so is `Hⁿ(X, ℱ₂)`. -/
theorem finiteDimensional_cohomologyOverField_of_shortExact {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (n : ℕ) (h₁ : FiniteDimensional k (cohomologyOverField k f S.X₁ n))
    (h₃ : FiniteDimensional k (cohomologyOverField k f S.X₃ n)) :
    FiniteDimensional k (cohomologyOverField k f S.X₂ n) := by
  obtain ⟨_, _, hab, _, _⟩ := exists_cohomologyOverField_longExactSequence k f hS
  exact Module.finiteDimensional_of_exact (cohomologyOverFieldMap k f S.f n).hom
    (cohomologyOverFieldMap k f S.g n).hom (hab n)

/-- For a short exact sequence `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` of modules on a scheme over `k`, if
`Hⁿ(X, ℱ₁)` and `Hⁿ(X, ℱ₃)` vanish, then so does `Hⁿ(X, ℱ₂)`. -/
theorem isZero_cohomologyOverField_of_shortExact {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (n : ℕ) (h₁ : IsZero (cohomologyOverField k f S.X₁ n))
    (h₃ : IsZero (cohomologyOverField k f S.X₃ n)) :
    IsZero (cohomologyOverField k f S.X₂ n) := by
  obtain ⟨_, _, hab, _, _⟩ := exists_cohomologyOverField_longExactSequence k f hS
  have hs₁ := ModuleCat.subsingleton_of_isZero h₁
  have hs₃ := ModuleCat.subsingleton_of_isZero h₃
  have hz (z : cohomologyOverField k f S.X₂ n) : z = 0 := by
    obtain ⟨w, rfl⟩ := (hab n z).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim w 0, map_zero]
  exact ModuleCat.isZero_iff_subsingleton.2 ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

/-- **Additivity of the alternating sum of the dimensions of cohomology, from the outer terms.** For
a short exact sequence `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` of modules on a scheme over `k`, the alternating sum
for `ℱ₂` is the sum of those for `ℱ₁` and `ℱ₃` if the cohomology of `ℱ₁` and of `ℱ₃` is
finite-dimensional in the degrees below `N` and vanishes in the others. -/
theorem finsum_alternating_finrank_cohomologyOverField_add_of_shortExact_of_outer
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (N : ℕ)
    (hfin₁ : ∀ n < N, FiniteDimensional k (cohomologyOverField k f S.X₁ n))
    (hfin₃ : ∀ n < N, FiniteDimensional k (cohomologyOverField k f S.X₃ n))
    (hvan₁ : ∀ n, N ≤ n → IsZero (cohomologyOverField k f S.X₁ n))
    (hvan₃ : ∀ n, N ≤ n → IsZero (cohomologyOverField k f S.X₃ n)) :
    (∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k (cohomologyOverField k f S.X₂ n) : ℤ)) =
      (∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k (cohomologyOverField k f S.X₁ n) : ℤ)) +
        ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k (cohomologyOverField k f S.X₃ n) : ℤ) := by
  have hall₁ (n : ℕ) : FiniteDimensional k (cohomologyOverField k f S.X₁ n) :=
    if h : n < N then hfin₁ n h else finiteDimensional_of_isZero k (hvan₁ n (by lia))
  have hall₃ (n : ℕ) : FiniteDimensional k (cohomologyOverField k f S.X₃ n) :=
    if h : n < N then hfin₃ n h else finiteDimensional_of_isZero k (hvan₃ n (by lia))
  exact finsum_alternating_finrank_cohomologyOverField_add_of_shortExact k f hS hall₁
    (fun n ↦ finiteDimensional_cohomologyOverField_of_shortExact k f hS n (hall₁ n) (hall₃ n))
    hall₃ N hvan₁
    (fun n hn ↦ isZero_cohomologyOverField_of_shortExact k f hS n (hvan₁ n hn) (hvan₃ n hn))
    hvan₃

/-- **Additivity of the Euler characteristic, from the outer terms.** For a short exact sequence
`0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` of coherent modules on a proper scheme over `k`,
`χ(X, ℱ₂) = χ(X, ℱ₁) + χ(X, ℱ₃)` if the cohomology of `ℱ₁` and of `ℱ₃` is finite-dimensional in the
degrees below `N` and vanishes in the others. -/
theorem eulerCharacteristic_add_of_shortExact_of_outer [IsProper f]
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsCoherent] [S.X₂.IsCoherent] [S.X₃.IsCoherent] (N : ℕ)
    (hfin₁ : ∀ n < N, FiniteDimensional k (cohomologyOverField k f S.X₁ n))
    (hfin₃ : ∀ n < N, FiniteDimensional k (cohomologyOverField k f S.X₃ n))
    (hvan₁ : ∀ n, N ≤ n → IsZero (cohomologyOverField k f S.X₁ n))
    (hvan₃ : ∀ n, N ≤ n → IsZero (cohomologyOverField k f S.X₃ n)) :
    eulerCharacteristic k f S.X₂ =
      eulerCharacteristic k f S.X₁ + eulerCharacteristic k f S.X₃ := by
  rw [eulerCharacteristic_eq_finsum, eulerCharacteristic_eq_finsum, eulerCharacteristic_eq_finsum]
  exact finsum_alternating_finrank_cohomologyOverField_add_of_shortExact_of_outer k f hS N
    hfin₁ hfin₃ hvan₁ hvan₃

end AlgebraicGeometry

end
