/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/Module.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge

/-!
# Finite locally free modules

## Main results

* `Module.isFiniteLocallyFree_iff`: a module is finite locally free if and only if it is flat and of
  finite presentation.

## References

* [Stacks Project, Tag 00NX](https://stacks.math.columbia.edu/tag/00NX)
-/

@[expose] public section

universe u

/-- A module is finite locally free if and only if it is of finite presentation and flat. See also
[Stacks, Tag 02KB]. -/
theorem Module.isFiniteLocallyFree_iff (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M]
    [Module R M] :
    Module.IsFiniteLocallyFree R M ↔
      Module.FinitePresentation R M ∧ Module.Flat R M := by
  refine ⟨fun ⟨ι, f, hspan, hfree⟩ ↦ ?_, fun ⟨_, _⟩ ↦ ?_⟩
  · have h (a : Set.range f) : Module.Free (Localization.Away a.1) (LocalizedModule.Away a.1 M) ∧
        Module.Finite (Localization.Away a.1) (LocalizedModule.Away a.1 M) := by
      obtain ⟨_, i, rfl⟩ := a
      exact hfree i
    refine ⟨Module.FinitePresentation.of_localizationSpan _ hspan fun a ↦ ?_,
      Module.flat_of_localized_span R M _ hspan fun a ↦ ?_⟩ <;> obtain ⟨_, _⟩ := h a
    · exact Module.finitePresentation_of_projective _ _
    · exact Module.Flat.trans R (Localization.Away a.1) _
  · have hlocal (p : PrimeSpectrum R) : ∃ a : R, a ∉ p.asIdeal ∧
        Module.Free (Localization.Away a) (LocalizedModule.Away a M) := by
      have : Module.Free (Localization.AtPrime p.asIdeal)
          (LocalizedModule p.asIdeal.primeCompl M) := Module.free_of_flat_of_isLocalRing
      obtain ⟨a, ha, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
        p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M)
        (Localization.AtPrime p.asIdeal)
      exact ⟨a, ha, hfree⟩
    choose f hf hfree using hlocal
    refine ⟨PrimeSpectrum R, f, ?_, fun p ↦ ⟨hfree p, inferInstance⟩⟩
    rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff, eq_top_iff]
    intro p _
    simp only [TopologicalSpace.Opens.mem_iSup]
    exact ⟨p, by simpa [PrimeSpectrum.mem_basicOpen] using hf p⟩
