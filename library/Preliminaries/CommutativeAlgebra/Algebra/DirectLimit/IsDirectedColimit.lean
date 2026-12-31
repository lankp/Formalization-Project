/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Algebra/DirectLimit/Descent/Surjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Colimit.Module
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Directed colimits of algebras over a base ring

## Main definitions

* `IsDirectedColimit`: a ring is the directed colimit of a system of `R`-algebras.
* `IsDirectedColimit.linearEquivDirectLimit`: the isomorphism with `Module.DirectLimit`.

## References

* [Stacks Project, Tag 07RH](https://stacks.math.columbia.edu/tag/07RH)
-/

@[expose] public section

/-- The `R`-algebra `L` with the maps `g` is the directed colimit of the system `(A, f)` of
`R`-algebras. -/
@[ega "IV 8.5.2.1"]
structure IsDirectedColimit
    {R : Type*} [CommRing R]
    {ι : Type*} [Preorder ι]
    (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    (f : ∀ ⦃i j⦄, i ≤ j → A i →ₐ[R] A j)
    (L : Type*) [CommRing L] [Algebra R L]
    (g : ∀ i, A i →ₐ[R] L) : Prop where
  /-- The transition maps respect composition. -/
  map_comp : ∀ ⦃i j k⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : A i),
    f hjk (f hij x) = f (le_trans hij hjk) x
  /-- The transition map along `i ≤ i` is the identity. -/
  map_id : ∀ i (x : A i), f (le_refl i) x = x
  /-- The structure maps form a cocone: `g j ∘ f_{ji} = g i`. -/
  comp : ∀ ⦃i j⦄ (hij : i ≤ j) (x : A i), g j (f hij x) = g i x
  /-- Every element of `L` comes from some stage. -/
  jointly_surjective : ∀ x : L, ∃ i, ∃ a : A i, g i a = x
  /-- If `a : A i` maps to `0` in `L`, then it already maps to `0` at some later
  stage `j ≥ i`. -/
  exists_eq_zero : ∀ ⦃i⦄ (a : A i), g i a = 0 → ∃ j, ∃ hij : i ≤ j, f hij a = 0

namespace IsDirectedColimit

variable {R : Type*} [CommRing R] {ι : Type*} [Preorder ι]
  {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
  {f : ∀ ⦃i j⦄, i ≤ j → A i →ₐ[R] A j}
  {L : Type*} [CommRing L] [Algebra R L] {g : ∀ i, A i →ₐ[R] L}

/-- The transition maps of a directed colimit form a directed system of `R`-modules. -/
theorem directedSystem (h : IsDirectedColimit A f L g) :
    DirectedSystem A fun i j hij ↦ ((f hij).toLinearMap : A i → A j) :=
  ⟨fun i x ↦ h.map_id i x, fun _ _ _ hij hjk x ↦ h.map_comp hij hjk x⟩

variable [Nonempty ι] [IsDirected ι (· ≤ ·)] [DecidableEq ι]

/-- The map `colim A i → L` of `R`-modules induced by the cocone `g` is bijective. -/
theorem bijective_lift (h : IsDirectedColimit A f L g) :
    Function.Bijective (Module.DirectLimit.lift R ι A (fun _ _ hij ↦ (f hij).toLinearMap)
      (fun i ↦ (g i).toLinearMap) fun _ _ hij x ↦ by simp [h.comp hij]) := by
  have := h.directedSystem
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    induction z using Module.DirectLimit.induction_on with
    | _ i a =>
      simp only [Module.DirectLimit.lift_of] at hz
      obtain ⟨j, hij, hfa⟩ := h.exists_eq_zero a hz
      rw [← Module.DirectLimit.of_f (hij := hij)]
      simp [hfa]
  · obtain ⟨i, a, rfl⟩ := h.jointly_surjective x
    exact ⟨Module.DirectLimit.of R ι A _ i a, by simp⟩

/-- A directed colimit `L` of `(A, f)` is the direct limit of the underlying `R`-modules. -/
noncomputable def linearEquivDirectLimit (h : IsDirectedColimit A f L g) :
    Module.DirectLimit A (fun _ _ hij ↦ (f hij).toLinearMap) ≃ₗ[R] L :=
  LinearEquiv.ofBijective _ h.bijective_lift

/-- The equivalence `colim A i ≃ L` sends `of i a` to `g i a`. -/
@[simp]
theorem linearEquivDirectLimit_of (h : IsDirectedColimit A f L g) (i : ι) (a : A i) :
    h.linearEquivDirectLimit (Module.DirectLimit.of R ι A _ i a) = g i a := by
  simp [linearEquivDirectLimit]

end IsDirectedColimit
