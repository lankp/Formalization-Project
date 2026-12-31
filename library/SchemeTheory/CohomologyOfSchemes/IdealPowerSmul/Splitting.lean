/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IdealPowerSmul/Splitting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.Cokernel
public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.Support
public import SchemeTheory.PropertiesOfSchemes.IdealPowerSmul.Coherence

/-!
# Splitting the support of a coherent module

* `DCAG.AlgebraicGeometry.IdealPowerSmul.exists_mono_supp_subset_of_supp_eq_union`: a coherent
  module on a Noetherian scheme with support `Z₁ ∪ Z₂` is an extension of a coherent module with
  support in `Z₂` by one with support in `Z₁`.

## References

* [Stacks Project, Tag 01YD](https://stacks.math.columbia.edu/tag/01YD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.IdealPowerSmul

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

/-- Let `F` be a coherent module on a Noetherian scheme whose support is the union of two closed
sets `Z₁` and `Z₂`. There is a short exact sequence `0 ⟶ G ⟶ F ⟶ G' ⟶ 0` of coherent modules with
the support of `G` in `Z₁` and that of `G'` in `Z₂`. -/
@[stacks 01YD]
theorem exists_mono_supp_subset_of_supp_eq_union (X : Scheme.{u}) [IsNoetherian X]
    (F : X.Modules) (hF : F.IsCoherent) (Z₁ Z₂ : Set X) (hZ₁ : IsClosed Z₁) (hZ₂ : IsClosed Z₂)
    (hsupp : SheafOfModules.supp F = Z₁ ∪ Z₂) :
    ∃ (G : X.Modules) (ι : G ⟶ F), Mono ι ∧ G.IsCoherent ∧ (cokernel ι).IsCoherent ∧
      SheafOfModules.supp G ⊆ Z₁ ∧ SheafOfModules.supp (cokernel ι) ⊆ Z₂ := by
  have hFc : F.IsCoherent := hF
  have hFqc : F.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent F
  let Z : Closeds X := ⟨Z₂, hZ₂⟩
  obtain ⟨n, hn⟩ := exists_supp_idealPowSmul_subset F ⟨Z₁, hZ₁⟩ Z hsupp.le
  have hGc : (idealPowSmulModule (closedIdeal Z) n F).IsCoherent := isCoherent_idealPowSmul _ n F
  refine ⟨_, idealPowSmulHom (closedIdeal Z) n F,
    inferInstanceAs (Mono (idealPowSmul (closedIdeal Z) n F).ι), hGc, ?_, hn, ?_⟩
  · exact DCAG.SheafOfModules.isCoherent_cokernel _
  · intro x hx
    by_contra hxZ
    refine notMem_supp_cokernel (closedIdeal Z) n F
      (U := ⟨(Z₂ : Set X)ᶜ, hZ₂.isOpen_compl⟩) x hxZ ?_ hx
    intro W hW
    have hemp : W.2.fromSpec ⁻¹' (Z : Set X) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ hW (fromSpec_mem W p) hp
    exact (congrArg PrimeSpectrum.vanishingIdeal hemp).trans PrimeSpectrum.vanishingIdeal_empty

end DCAG.AlgebraicGeometry.IdealPowerSmul

end
