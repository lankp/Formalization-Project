/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFreeRank/FieldSeparableSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.FieldSections
public import Preliminaries.CommutativeAlgebra.TotallySplit.FiniteSeparableSplitting
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# A finite locally free étale morphism to the spectrum of a field acquires all its sections

Let `K` be a field and `f : Z ⟶ Spec K` an étale morphism which is finite locally free of rank
`d`. Then there is a finite separable extension `K'/K` over which `f` has `d` pairwise distinct
`K'`-points, that is, `d` pairwise distinct morphisms `Spec K' ⟶ Z` over `Spec K`; equivalently
`d` pairwise distinct sections of the base change `Z ×_{Spec K} Spec K' ⟶ Spec K'`.

Together with `DCAG.Morphisms.exists_eq_of_isFiniteLocallyFreeOfRank`, which says that `d`
distinct sections of a morphism of rank `d` to the spectrum of a field are *all* its sections,
this says that `K'` splits the fibre completely.

The statement is about *morphisms*, not about points of the topological space of `Z`: two
distinct `K'`-points of `Z` over `Spec K` can have the same image in `|Z|`, as they do for
`Z = Spec L` with `L/K` quadratic Galois and `K' = L`.

## Main results

* `DCAG.Morphisms.exists_finiteSeparable_hom_of_etale_isFiniteLocallyFreeOfRank`: `d`
  pairwise distinct `K'`-points of `Z` over `Spec K`, for some finite separable `K'/K`.

## References

* [Stacks Project, Tag 00U3](https://stacks.math.columbia.edu/tag/00U3)
* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

universe u

namespace DCAG.Morphisms

/-- An étale morphism to the spectrum of a field which is finite locally free of rank `d` has
`d` pairwise distinct `K'`-points over the base, for some finite separable extension `K'/K`. -/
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
