/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteAffineRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; shorter proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleDenseSubsite

/-!
# Finite affine refinements of coverings of an affine étale chart

Every covering sieve of an affine étale chart in the small étale site contains a finite covering by
affine étale charts.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.exists_finite_affine_refinement`

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 04JS](https://stacks.math.columbia.edu/tag/04JS)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- Every covering sieve of an affine étale chart contains a finite family of affine étale charts
which generates a covering sieve. -/
theorem SmallEtale.exists_finite_affine_refinement (U : SmallEtale B S hS F)
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U))
    (R : Sieve U) (hR : R ∈ SmallEtale.topology B S hS F U) :
    ∃ (ι : Type) (_ : Finite ι) (V : ι → SmallEtale B S hS F) (f : ∀ i, V i ⟶ U),
      (∀ i, IsAffine
          ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (V i))) ∧
        Sieve.ofArrows V f ≤ R ∧
        Sieve.ofArrows V f ∈ SmallEtale.topology B S hS F U := by
  obtain ⟨_, ⟨E, rfl, hE⟩, hER⟩ :=
    AffineEtale.exists_covering_refining_pullback B S hS F hR (X := ⟨U, hU⟩) (𝟙 U)
  have : Finite E.I₀ := hE.2
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin E.I₀
  let E' := (E.map (AffineEtale.inclusion B S hS F)).restrictIndex e.symm
  refine ⟨Fin n, inferInstance, E'.X, E'.f, fun i ↦ (E.X (e.symm i)).property, ?_, ?_⟩
  · refine (Sieve.generate_le_iff _ _).2 ((Presieve.ofArrows_le_iff ..).2 fun i ↦ ?_)
    exact (congrArg (fun k ↦ R k)
      (Category.comp_id ((AffineEtale.inclusion B S hS F).map (E.f (e.symm i))))).mp
      (hER (E.f (e.symm i)) ⟨e.symm i⟩)
  · refine Precoverage.generate_mem_toGrothendieck
      ⟨E.map (AffineEtale.inclusion B S hS F), ?_, hE.1⟩
    exact PreZeroHypercover.presieve₀_restrictIndex_equiv
      (E.map (AffineEtale.inclusion B S hS F)) e.symm

end AlgebraicGeometry.Space
