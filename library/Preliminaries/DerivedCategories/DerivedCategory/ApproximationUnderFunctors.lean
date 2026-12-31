/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/BoundedAbovePreservation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statements on derived
categories; docstrings.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.KFlatResolvingDatum
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation

/-!
# Approximations in derived categories

A morphism `α : P ⟶ E` in `D(A)` is an approximation in the degrees `≥ m` if `H^i(α)` is an
isomorphism for `i > m` and an epimorphism for `i = m`. This notion is invariant under isomorphisms,
and exact functors that preserve upper bounds of the cohomology preserve it.

## Main results

* `DerivedCategory.map_approximation_of_isLE`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Pretriangulated

namespace DerivedCategory

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]

/-- Let `F : D(A) ⟶ D(B)` be an exact functor that preserves upper bounds of the cohomology. If `α`
is an approximation in the degrees `≥ m`, then so is `F(α)`. -/
theorem map_approximation_of_isLE (F : DerivedCategory A ⥤ DerivedCategory B) [F.CommShift ℤ]
    [F.IsTriangulated] (hF : ∀ (K : DerivedCategory A) (n : ℤ), K.IsLE n → (F.obj K).IsLE n)
    {P E : DerivedCategory A} (α : P ⟶ E) (m : ℤ)
    (hiso : ∀ i : ℤ, m < i → IsIso ((homologyFunctor A i).map α))
    (hepi : Epi ((homologyFunctor A m).map α)) :
    (∀ i : ℤ, m < i → IsIso ((homologyFunctor B i).map (F.map α))) ∧
      Epi ((homologyFunctor B m).map (F.map α)) := by
  obtain ⟨C, β, γ, hT⟩ := distinguished_cocone_triangle α
  exact approximation_of_triangle_isLE (F.mapTriangle.obj (Triangle.mk α β γ))
    (F.map_distinguished _ hT) m (hF C (m - 1)
      (triangle_obj₃_isLE_of_approximation (Triangle.mk α β γ) hT m hiso hepi))

variable {P P' E E' : DerivedCategory A}

/-- The composite of an approximation with an isomorphism is an approximation. -/
theorem approximation_comp_iso (α : P ⟶ E) (e : E ≅ E') (m : ℤ)
    (hiso : ∀ i : ℤ, m < i → IsIso ((homologyFunctor A i).map α))
    (hepi : Epi ((homologyFunctor A m).map α)) :
    (∀ i : ℤ, m < i → IsIso ((homologyFunctor A i).map (α ≫ e.hom))) ∧
      Epi ((homologyFunctor A m).map (α ≫ e.hom)) := by
  simp only [Functor.map_comp]
  exact ⟨fun i hi ↦ have := hiso i hi; inferInstance, inferInstance⟩

/-- The composite of an isomorphism with an approximation is an approximation. -/
theorem iso_comp_approximation (e : P' ≅ P) (α : P ⟶ E) (m : ℤ)
    (hiso : ∀ i : ℤ, m < i → IsIso ((homologyFunctor A i).map α))
    (hepi : Epi ((homologyFunctor A m).map α)) :
    (∀ i : ℤ, m < i → IsIso ((homologyFunctor A i).map (e.hom ≫ α))) ∧
      Epi ((homologyFunctor A m).map (e.hom ≫ α)) := by
  simp only [Functor.map_comp]
  exact ⟨fun i hi ↦ have := hiso i hi; inferInstance, inferInstance⟩

/-- A morphism of complexes that is an approximation gives one in the derived category. -/
theorem approximation_Q_map {P K : CochainComplex A ℤ} (α : P ⟶ K) (m : ℤ)
    (hiso : ∀ i : ℤ, m < i → IsIso (HomologicalComplex.homologyMap α i))
    (hepi : Epi (HomologicalComplex.homologyMap α m)) :
    (∀ i : ℤ, m < i → IsIso ((homologyFunctor A i).map (Q.map α))) ∧
      Epi ((homologyFunctor A m).map (Q.map α)) :=
  ⟨fun i hi ↦ (isIso_homologyFunctor_map_Q_map_iff α i).2 (hiso i hi),
    (epi_homologyFunctor_map_Q_map_iff α m).2 hepi⟩

end DerivedCategory

end
