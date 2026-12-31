/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFreeRank/FieldSeparableSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.FieldSections
public import Preliminaries.CommutativeAlgebra.TotallySplit.FiniteSeparableSplitting
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Points of a finite étale scheme over a separable extension

* `DCAG.Morphisms.exists_finiteSeparable_hom_of_etale_isFiniteLocallyFreeOfRank`: an étale scheme
  over a field `K` that is finite locally free of rank `d` has `d` distinct points with values in
  some finite separable extension of `K`.

## References

* [Stacks Project, Tag 00U3](https://stacks.math.columbia.edu/tag/00U3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

universe u

namespace DCAG.Morphisms

/-- Let `Z` be an étale scheme over a field `K` that is finite locally free of rank `d`. There are a
finite separable extension `K'` of `K` and `d` distinct morphisms `Spec K' ⟶ Z` over `K`. -/
theorem exists_finiteSeparable_hom_of_etale_isFiniteLocallyFreeOfRank {K : Type u} [Field K]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of K)) (d : ℕ)
    (hf : IsFiniteLocallyFreeOfRank f d) (hetale : Etale f) :
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K') (_ : Module.Finite K K')
      (_ : Algebra.IsSeparable K K') (σ : Fin d → (Spec (CommRingCat.of K') ⟶ Z)),
      Function.Injective σ ∧
        ∀ k, σ k ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K K')) := by
  obtain ⟨haff, hfin, hrank⟩ := (isFiniteLocallyFreeOfRank_iff_finrank_sections_eq f d).1 hf
  have _ : IsAffine Z := isAffine_of_isAffineHom f
  let α : CommRingCat.of K ⟶ Γ(Z, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop
  let _ : Algebra K ↑Γ(Z, ⊤) := (CommRingCat.Hom.hom α).toAlgebra
  have hα : Spec.map α = Z.isoSpec.inv ≫ f := by
    rw [show α = (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop from rfl, Spec.map_comp,
      ← Scheme.isoSpec_Spec_inv]
    exact Scheme.isoSpec_inv_naturality f
  have _ : Algebra.Etale K ↑Γ(Z, ⊤) := by
    refine (HasRingHomProperty.Spec_iff (P := @Etale) (φ := α)).1 ?_
    rw [hα]
    infer_instance
  subst hrank
  obtain ⟨K', instK', instAlg, instFin, instSep, w, hw⟩ :=
    DCAG.TotallySplit.exists_finiteSeparable_injective_algHom (K := K) (A := ↑Γ(Z, ⊤))
  let φ : Fin (Module.finrank K ↑Γ(Z, ⊤)) → (↑Γ(Z, ⊤) →ₐ[K] K') := fun k ↦
    (AlgHom.restrictScalars K (w k)).comp Algebra.TensorProduct.includeRight
  have hφ : Function.Injective φ := fun k l hkl ↦
    hw (Algebra.TensorProduct.ext_ring hkl)
  refine ⟨K', instK', instAlg, instFin, instSep,
    fun k ↦ Spec.map (CommRingCat.ofHom (φ k).toRingHom) ≫ Z.isoSpec.inv, ?_, ?_⟩
  · intro k l hkl
    have h1 : CommRingCat.ofHom (φ k).toRingHom = CommRingCat.ofHom (φ l).toRingHom :=
      Spec.map_injective ((cancel_mono Z.isoSpec.inv).1 hkl)
    exact hφ (AlgHom.toRingHom_injective (congrArg CommRingCat.Hom.hom h1))
  · intro k
    rw [Category.assoc, hα.symm, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
    exact (φ k).commutes x

end DCAG.Morphisms

end
