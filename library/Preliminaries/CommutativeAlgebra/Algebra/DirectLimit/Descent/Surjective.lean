/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Algebra/DirectLimit/Descent/Surjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.DirectLimit
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.TensorProduct.Maps
public import Preliminaries.Tags.StacksAttribute

/-!
# Descent of surjectivity to a finite stage of a directed colimit

Let `A = colim_i Aᵢ` be a directed colimit of `A₀`-algebras for a base commutative ring `A₀`,
and let `φ₀` be the structure map `IsScalarTower.toAlgHom A₀ B₀ C₀` of a `B₀`-algebra `C₀`. If
the base change `id_A ⊗ φ₀ : A ⊗_{A₀} B₀ → A ⊗_{A₀} C₀` is surjective, then so is
`id_{Aᵢ} ⊗ φ₀` for some stage `i`.

## Implementation notes

The colimit is described concretely by the predicate `IsRingColimit`, with the base ring `A₀`
playing the role of the base stage and the index set restricted to the stages above it.

## References

* [Stacks Project, Tag 07RH](https://stacks.math.columbia.edu/tag/07RH)
-/

@[expose] public section

open scoped TensorProduct

section Colimit

variable
  (A₀ : Type*) [CommRing A₀]
  {I : Type*} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
  (Aᵢ : I → Type*) [(i : I) → CommRing (Aᵢ i)] [(i : I) → Algebra A₀ (Aᵢ i)]
  (f : (i j : I) → i ≤ j → (Aᵢ i →ₐ[A₀] Aᵢ j))
  (A : Type*) [CommRing A] [Algebra A₀ A]
  (g : (i : I) → (Aᵢ i →ₐ[A₀] A))

/-- `A`, together with the cocone maps `g`, is the directed colimit of the directed system of
`A₀`-algebras `(Aᵢ, f)`: the transition maps are functorial, the cocone is compatible with them,
every element of `A` comes from some stage, and two elements of a stage that become equal in `A`
already become equal at a later stage. -/
@[ega "IV 8.5.2.1"]
structure IsRingColimit : Prop where
  /-- `f i i` is the identity. -/
  map_id : ∀ (i : I) (h : i ≤ i) (a : Aᵢ i), f i i h a = a
  /-- The transition maps compose. -/
  map_comp : ∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k) (a : Aᵢ i),
    f j k hjk (f i j hij a) = f i k (le_trans hij hjk) a
  /-- The cocone maps are compatible with the transition maps. -/
  fac : ∀ (i j : I) (hij : i ≤ j) (a : Aᵢ i), g j (f i j hij a) = g i a
  /-- Every element of the colimit is the image of an element of some stage. -/
  jointly_surjective : ∀ x : A, ∃ i a, g i a = x
  /-- An equality in the colimit is witnessed at a finite stage. -/
  exists_eq : ∀ (i : I) (a b : Aᵢ i), g i a = g i b →
    ∃ (j : I) (hij : i ≤ j), f i j hij a = f i j hij b

end Colimit

section Statement

variable
  (A₀ : Type*) [CommRing A₀]
  {I : Type*} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
  (Aᵢ : I → Type*) [(i : I) → CommRing (Aᵢ i)] [(i : I) → Algebra A₀ (Aᵢ i)]
  (f : (i j : I) → i ≤ j → (Aᵢ i →ₐ[A₀] Aᵢ j))
  (A : Type*) [CommRing A] [Algebra A₀ A]
  (g : (i : I) → (Aᵢ i →ₐ[A₀] A))
  (B₀ C₀ : Type*) [CommRing B₀] [CommRing C₀]
  [Algebra A₀ B₀] [Algebra A₀ C₀] [Algebra B₀ C₀] [IsScalarTower A₀ B₀ C₀]

omit [Nonempty I] [IsDirected I fun x1 x2 ↦ x1 ≤ x2] in
/-- The transition maps of a ring colimit form a directed system of `A₀`-modules. -/
theorem IsRingColimit.directedSystem (hcolim : IsRingColimit A₀ Aᵢ f A g) :
    DirectedSystem Aᵢ fun i j h => ((f i j h).toLinearMap : Aᵢ i → Aᵢ j) :=
  ⟨fun i x => hcolim.map_id i le_rfl x, fun i j k hij hjk x => hcolim.map_comp k j i hij hjk x⟩

/-- The map `colim Aᵢ → A` of `A₀`-modules induced by the cocone `g` is bijective. -/
theorem IsRingColimit.bijective_lift [DecidableEq I] (hcolim : IsRingColimit A₀ Aᵢ f A g) :
    Function.Bijective (Module.DirectLimit.lift A₀ I Aᵢ (fun i j h => (f i j h).toLinearMap)
      (fun i => (g i).toLinearMap) fun i j hij x => by simp [hcolim.fac]) := by
  have := hcolim.directedSystem
  refine ⟨?_, fun x => ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    induction z using Module.DirectLimit.induction_on with
    | _ i a =>
      simp only [Module.DirectLimit.lift_of] at hz
      obtain ⟨j, hij, hfa⟩ := hcolim.exists_eq i a 0 (by rwa [map_zero])
      rw [map_zero] at hfa
      rw [← Module.DirectLimit.of_f (hij := hij)]
      simp [hfa]
  · obtain ⟨i, a, rfl⟩ := hcolim.jointly_surjective x
    exact ⟨Module.DirectLimit.of A₀ I Aᵢ _ i a, by simp⟩

/-- A ring colimit `A` of `(Aᵢ, f)` is the direct limit of the underlying `A₀`-modules. -/
noncomputable def IsRingColimit.linearEquivDirectLimit [DecidableEq I]
    (hcolim : IsRingColimit A₀ Aᵢ f A g) :
    Module.DirectLimit Aᵢ (fun i j h => (f i j h).toLinearMap) ≃ₗ[A₀] A :=
  LinearEquiv.ofBijective _ hcolim.bijective_lift

/-- The equivalence `colim Aᵢ ≃ A` sends `of i a` to `g i a`. -/
@[simp]
theorem IsRingColimit.linearEquivDirectLimit_of [DecidableEq I]
    (hcolim : IsRingColimit A₀ Aᵢ f A g) (i : I) (a : Aᵢ i) :
    IsRingColimit.linearEquivDirectLimit A₀ Aᵢ f A g hcolim
      (Module.DirectLimit.of A₀ I Aᵢ _ i a) = g i a := by
  simp [IsRingColimit.linearEquivDirectLimit]

end Statement

end
