/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CohomologyFinitenessDevissage/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.Varieties.EulerCharAdditivity.TwoOutOfThree

/-!
# Finite-dimensional cohomology and short exact sequences

Let `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` be a short exact sequence of modules on a scheme over a field.

## Main results

* `AlgebraicGeometry.forall_finiteDimensional_cohomologyOverField_twoOutOfThree`: if the cohomology
  of two of the modules is finite-dimensional in every degree, then so is that of the third.
* `AlgebraicGeometry.forall_finiteDimensional_cohomologyOverField_of_devissage`: the cohomology of
  every coherent module on an integral scheme is finite-dimensional if that of the structure sheaf
  and of the coherent modules supported in proper closed subsets is.

## References

* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 01YH](https://stacks.math.columbia.edu/tag/01YH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace AlgebraicGeometry

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-! ### Propagation across a short exact sequence, in the two remaining positions -/

variable {S : ShortComplex X.Modules}

/-- Let `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` be a short exact sequence.  If `Hⁿ(X, ℱ₂)` and `Hⁿ⁺¹(X, ℱ₁)` are
finite-dimensional, then so is `Hⁿ(X, ℱ₃)`. -/
theorem finiteDimensional_cohomologyOverField_three_of_shortExact (hS : S.ShortExact) (n : ℕ)
    (h₂ : FiniteDimensional k (cohomologyOverField k f S.X₂ n))
    (h₁ : FiniteDimensional k (cohomologyOverField k f S.X₁ (n + 1))) :
    FiniteDimensional k (cohomologyOverField k f S.X₃ n) := by
  obtain ⟨d, -, -, hgd, -⟩ := exists_cohomologyOverField_longExactSequence k f hS
  have := h₂
  have := h₁
  exact Module.finiteDimensional_of_exact (cohomologyOverFieldMap k f S.g n).hom (d n).hom (hgd n)

/-- Let `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` be a short exact sequence.  If `H⁰(X, ℱ₂)` is finite-dimensional,
then so is `H⁰(X, ℱ₁)`. -/
theorem finiteDimensional_cohomologyOverField_one_of_shortExact_zero (hS : S.ShortExact)
    (h₂ : FiniteDimensional k (cohomologyOverField k f S.X₂ 0)) :
    FiniteDimensional k (cohomologyOverField k f S.X₁ 0) := by
  obtain ⟨-, hinj, -, -, -⟩ := exists_cohomologyOverField_longExactSequence k f hS
  have := h₂
  exact FiniteDimensional.of_injective (cohomologyOverFieldMap k f S.f 0).hom hinj

/-- Let `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` be a short exact sequence.  If `Hⁿ(X, ℱ₃)` and `Hⁿ⁺¹(X, ℱ₂)` are
finite-dimensional, then so is `Hⁿ⁺¹(X, ℱ₁)`. -/
theorem finiteDimensional_cohomologyOverField_one_of_shortExact_succ (hS : S.ShortExact) (n : ℕ)
    (h₃ : FiniteDimensional k (cohomologyOverField k f S.X₃ n))
    (h₂ : FiniteDimensional k (cohomologyOverField k f S.X₂ (n + 1))) :
    FiniteDimensional k (cohomologyOverField k f S.X₁ (n + 1)) := by
  obtain ⟨d, -, -, -, hdf⟩ := exists_cohomologyOverField_longExactSequence k f hS
  have := h₃
  have := h₂
  exact Module.finiteDimensional_of_exact (d n).hom
    (cohomologyOverFieldMap k f S.f (n + 1)).hom (hdf n)

/-- Let `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` be a short exact sequence.  If the cohomology of two of the modules
is finite-dimensional in every degree, then so is that of the third. -/
theorem forall_finiteDimensional_cohomologyOverField_twoOutOfThree (hS : S.ShortExact) :
    (((∀ n, FiniteDimensional k (cohomologyOverField k f S.X₁ n)) ∧
        ∀ n, FiniteDimensional k (cohomologyOverField k f S.X₂ n)) →
          ∀ n, FiniteDimensional k (cohomologyOverField k f S.X₃ n)) ∧
      (((∀ n, FiniteDimensional k (cohomologyOverField k f S.X₁ n)) ∧
          ∀ n, FiniteDimensional k (cohomologyOverField k f S.X₃ n)) →
            ∀ n, FiniteDimensional k (cohomologyOverField k f S.X₂ n)) ∧
        (((∀ n, FiniteDimensional k (cohomologyOverField k f S.X₂ n)) ∧
            ∀ n, FiniteDimensional k (cohomologyOverField k f S.X₃ n)) →
              ∀ n, FiniteDimensional k (cohomologyOverField k f S.X₁ n)) := by
  refine ⟨fun ⟨h₁, h₂⟩ n => ?_, fun ⟨h₁, h₃⟩ n => ?_, fun ⟨h₂, h₃⟩ n => ?_⟩
  · exact finiteDimensional_cohomologyOverField_three_of_shortExact k f hS n (h₂ n) (h₁ (n + 1))
  · exact finiteDimensional_cohomologyOverField_of_shortExact k f hS n (h₁ n) (h₃ n)
  · cases n with
    | zero => exact finiteDimensional_cohomologyOverField_one_of_shortExact_zero k f hS (h₂ 0)
    | succ m =>
      exact finiteDimensional_cohomologyOverField_one_of_shortExact_succ k f hS m (h₃ m)
        (h₂ (m + 1))

/-! ### The floor reduced to the two base cases of the dévissage -/

/-- **Stacks 02O6.** By dévissage, the cohomology of every coherent module is finite dimensional if
that of the structure sheaf and that of the coherent modules supported in a proper closed subset
are. The two-out-of-three property is
`forall_finiteDimensional_cohomologyOverField_twoOutOfThree`. -/
theorem forall_finiteDimensional_cohomologyOverField_of_devissage
    (hdev : ∀ P : X.Modules → Prop,
      (∀ T : ShortComplex X.Modules, T.ShortExact → SheafOfModules.IsCoherent T.X₁ →
        SheafOfModules.IsCoherent T.X₂ → SheafOfModules.IsCoherent T.X₃ →
        ((P T.X₁ ∧ P T.X₂ → P T.X₃) ∧ (P T.X₁ ∧ P T.X₃ → P T.X₂) ∧
          (P T.X₂ ∧ P T.X₃ → P T.X₁))) →
      (∀ (G : X.Modules) (Z : Set X), IsClosed Z → Z ≠ Set.univ →
        _root_.SheafOfModules.supp G ⊆ Z → P G) →
      P (SheafOfModules.unit X.ringCatSheaf) →
      ∀ G : X.Modules, SheafOfModules.IsCoherent G → P G)
    (hclosed : ∀ (G : X.Modules) (Z : Set X), IsClosed Z → Z ≠ Set.univ →
      _root_.SheafOfModules.supp G ⊆ Z → SheafOfModules.IsCoherent G →
        ∀ n, FiniteDimensional k (cohomologyOverField k f G n))
    (hunit : ∀ n,
      FiniteDimensional k (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) n)) :
    ∀ G : X.Modules, SheafOfModules.IsCoherent G →
      ∀ n, FiniteDimensional k (cohomologyOverField k f G n) :=
  fun G hG =>
    hdev (fun G => SheafOfModules.IsCoherent G →
        ∀ n, FiniteDimensional k (cohomologyOverField k f G n))
      (fun _ hT t₁ t₂ t₃ =>
        have H := forall_finiteDimensional_cohomologyOverField_twoOutOfThree k f hT
        ⟨fun h _ => H.1 ⟨h.1 t₁, h.2 t₂⟩, fun h _ => H.2.1 ⟨h.1 t₁, h.2 t₃⟩,
          fun h _ => H.2.2 ⟨h.1 t₂, h.2 t₃⟩⟩)
      hclosed (fun _ => hunit) G hG hG

end AlgebraicGeometry

end
