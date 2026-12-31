/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/Bivariant/Vanishing.lean
StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardPrincipal/NormalizationDescent.lean
StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardPrincipal/ToProjectiveLine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Dominant.FunctionFieldMap

/-!
# Dominant and birational morphisms

## Main results

* `DCAG.Chow.isBirational_id`: the identity morphism is birational.
* `DCAG.Chow.bijective_dominantFunctionFieldMap_of_isBirational`: a birational dominant morphism of
  integral schemes induces an isomorphism of function fields.
* `AlgebraicGeometry.isDominant_Spec_map_of_injective`: an injective map of domains induces a
  dominant morphism of spectra.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace DCAG.Chow

/-- The identity morphism is birational. -/
theorem isBirational_id (T : Scheme.{u}) : AlgebraicGeometry.IsBirational (𝟙 T) := by
  refine ⟨?_, fun x _ ↦ ?_⟩
  · simpa using Set.bijOn_id (genericPoints T)
  · simp only [Scheme.Hom.stalkMap]
    infer_instance

/-- A birational morphism of integral schemes is an isomorphism on stalks at the generic point. -/
private theorem isIso_stalkMap_genericPoint_of_isBirational {X S : Scheme.{u}} (f : X ⟶ S)
    [IsIntegral X] (hf : IsBirational f) : IsIso (f.stalkMap (genericPoint X)) :=
  hf.2 _ (by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _)

/-- A birational dominant morphism of integral schemes induces an isomorphism of function fields. -/
theorem bijective_dominantFunctionFieldMap_of_isBirational {X S : Scheme.{u}} (f : X ⟶ S)
    [IsIntegral X] [IsIntegral S] [IsDominant f] (hf : IsBirational f) :
    Function.Bijective (dominantFunctionFieldMap f) := by
  have _ := isIso_stalkMap_genericPoint_of_isBirational f hf
  have key : ∀ (z : S) (h : f.base (genericPoint X) = z),
      Function.Bijective ((h ▸ f.stalkMap (genericPoint X)).hom) := by
    intro z h
    cases h
    exact ConcreteCategory.bijective_of_isIso _
  exact key _ _

end DCAG.Chow

namespace AlgebraicGeometry

/-- An injective map of domains induces a dominant morphism of spectra. -/
theorem isDominant_Spec_map_of_injective {R S : CommRingCat.{u}} [IsDomain R] [IsDomain S]
    (φ : R ⟶ S) (hφ : Function.Injective φ.hom) : IsDominant (Spec.map φ) := by
  refine ((tfae_isDominant_of_isIntegral (Spec.map φ)).out 1 2).mpr ?_
  rw [genericPoint_eq_bot_of_affine R, genericPoint_eq_bot_of_affine S]
  refine PrimeSpectrum.ext ?_
  change Ideal.comap φ.hom (⊥ : PrimeSpectrum S).asIdeal = (⊥ : PrimeSpectrum R).asIdeal
  ext x
  change φ.hom x ∈ (⊥ : Ideal S) ↔ x ∈ (⊥ : Ideal R)
  simp [map_eq_zero_iff _ hφ]

end AlgebraicGeometry
