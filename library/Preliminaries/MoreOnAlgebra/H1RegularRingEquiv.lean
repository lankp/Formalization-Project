/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/H1RegularRingEquiv.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Relations

/-!
# `IsH1Regular` transported along a ring isomorphism

A ring isomorphism `e : R ≃+* S` maps an `H₁`-regular sequence `f` to the `H₁`-regular sequence
`e ∘ f`.

## Main results

* `Koszul.isH1Regular_map_ringEquiv`
-/

@[expose] public section

/-- An `H₁`-regular sequence stays `H₁`-regular after transport along a ring isomorphism. -/
theorem Koszul.isH1Regular_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {m : ℕ} (f : Fin m → R) (hf : Koszul.IsH1Regular f) :
    Koszul.IsH1Regular (fun i ↦ e (f i)) := by
  rw [Koszul.isH1Regular_iff_forall] at hf ⊢
  intro a ha
  let b : Fin m → R := fun i ↦ e.symm (a i)
  have hb : ∑ i, b i * f i = 0 := by
    apply e.injective
    simpa [b, map_sum, map_mul] using ha
  have hmem := hf b hb
  rw [Koszul.relSpan] at hmem ⊢
  have hmapped : (fun i ↦ e (b i)) ∈
      Submodule.span S (Set.range fun (p : Fin m × Fin m) ↦
        Koszul.trivRel (fun i ↦ e (f i)) p.1 p.2) := by
    refine Submodule.span_induction (p := fun x _ ↦ (fun i ↦ e (x i)) ∈
      Submodule.span S (Set.range fun (p : Fin m × Fin m) ↦
        Koszul.trivRel (fun i ↦ e (f i)) p.1 p.2)) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨p, rfl⟩
      refine Submodule.subset_span ⟨p, funext fun k ↦ ?_⟩
      simp only [Koszul.trivRel_apply]
      split_ifs <;> simp
    · rw [show (fun i ↦ e ((0 : Fin m → R) i)) = 0 from funext fun _ ↦ map_zero e]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [show (fun i ↦ e ((x + y) i)) = (fun i ↦ e (x i)) + (fun i ↦ e (y i)) from
        funext fun i ↦ map_add e _ _]
      exact add_mem hx hy
    · intro r x _ hx
      rw [show (fun i ↦ e ((r • x) i)) = e r • (fun i ↦ e (x i)) from
        funext fun i ↦ map_mul e _ _]
      exact Submodule.smul_mem _ (e r) hx
  simpa [b] using hmapped
