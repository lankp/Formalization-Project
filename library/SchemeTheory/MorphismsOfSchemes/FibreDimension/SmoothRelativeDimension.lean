/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertSchemeSmoothness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; texts, proofs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Smooth

/-!
# The relative dimension of a smooth morphism and its fibres

A smooth morphism whose fibres have dimension $n$ at every point is smooth of relative dimension
$n$.

## Main results

* `DCAG.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq`: this statement, the converse of
  `AlgebraicGeometry.fiberDimensionAt_eq_of_smoothOfRelativeDimension`.
* `DCAG.Smooth.fiberDimensionAt_eq_zero_of_isFinite`: the fibres of a finite morphism have dimension
  zero.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Smooth

/-- The fibres of a finite morphism have dimension zero at every point. -/
theorem fiberDimensionAt_eq_zero_of_isFinite {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f]
    (x : X) : topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = 0 := by
  refine (quasiFiniteAt_iff_fiberDimensionAt_eq_zero f x).mp ⟨?_, f.quasiFiniteAt x⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (f ⁻¹ᵁ U).2
  exact ⟨⟨U, hU⟩, ⟨V, hV⟩, hxV, hVU, f.finiteType_appLE hU hV hVU⟩

/-- **A smooth morphism whose fibres have dimension `n` at every point is smooth of relative
dimension `n`.** -/
theorem smoothOfRelativeDimension_of_fiberDimensionAt_eq {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f]
    (n : ℕ)
    (hdim : ∀ x : X, topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = (n : WithBot ℕ∞)) :
    SmoothOfRelativeDimension n f := by
  classical
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hU, V, hV, hxV, hVU, hstd⟩ := Smooth.exists_isStandardSmooth f x
  let A := ToType Γ(S, U)
  let B := ToType Γ(X, V)
  let : Algebra A B := (f.appLE U V hVU).hom.toAlgebra
  let hs : Algebra.IsStandardSmooth A B := hstd.toAlgebra
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hs.out
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype σ := Fintype.ofFinite σ
  let g : Spec (.of B) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (f.appLE U V hVU).hom)
  let j : Spec (.of B) ⟶ X := hV.fromSpec
  let i : Spec (.of A) ⟶ S := hU.fromSpec
  have : IsOpenImmersion j := hV.isOpenImmersion_fromSpec
  have : IsOpenImmersion i := hU.isOpenImmersion_fromSpec
  have hcomp : j ≫ f = g ≫ i := (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU).symm
  let q : Spec (.of B) := hV.primeIdealOf ⟨x, hxV⟩
  have hq : j q = x := hV.fromSpec_primeIdealOf ⟨x, hxV⟩
  let : P.toPresentation.IsRelativeGlobalCompleteIntersection :=
    P.isRelativeGlobalCompleteIntersection
  have hdimChart := fiberDimensionAt_eq_card_sub_card P.toPresentation q
  have hchart := fiberDimensionAt_eq_of_open_square j f g i hcomp q
  have hPn : (P.dimension : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
    change _ = ((Nat.card ι - Nat.card σ : ℕ) : WithBot ℕ∞) at hdimChart
    rw [show ((P.dimension : ℕ) : WithBot ℕ∞) = ((Nat.card ι - Nat.card σ : ℕ) : WithBot ℕ∞) from
      rfl, ← hdimChart, hchart, hq]
    exact hdim x
  exact ⟨U, hU, V, hV, hxV, hVU,
    P.isStandardSmoothOfRelativeDimension (by exact_mod_cast hPn)⟩

end DCAG.Smooth

end
