/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/ResidueFieldShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.Invertible
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.DerivedCoextensionIsDualizing
import Preliminaries.MoreOnAlgebra.Dualizing.OverField

/-!
# Derived Hom from a residue field to a dualizing complex

Let `A` be a Noetherian ring, `ω` a dualizing complex and `κ` the residue field of a maximal ideal.
Then `RHom_A(κ, ω)` is a shift of `κ`.

## Main results

* `Dualizing.derivedHom_residueField_iso_shift`: the statement above.
* `Dualizing.derivedHom_localResidueField_iso_shift`: the statement for a local ring.

## Implementation notes

The field structure on `A ⧸ m` extends the ring structure of the quotient, so that both give the
same derived category.

## References

* [Stacks Project, Tag 0A7L](https://stacks.math.columbia.edu/tag/0A7L)
* [Stacks Project, Tag 0AX0](https://stacks.math.columbia.edu/tag/0AX0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- An object of the derived category of a field whose endomorphisms are the field is simple. -/
private theorem simple_of_endLinearEquiv {k : Type u} [Field k]
    (M : DerivedCategory (ModuleCat.{max v u} k)) (e : End M ≃ₗ[k] k) : Simple M := by
  let e' : (M ⟶ M) ≃ₗ[k] k := End.linearEquiv.symm.trans e
  have h (f : M ⟶ M) (hf : e' (𝟙 M) ≠ 0) : f = (e' f * (e' (𝟙 M))⁻¹) • 𝟙 M :=
    e'.injective (by simp [hf])
  have hId : 𝟙 M ≠ 0 := fun h₀ ↦ one_ne_zero (α := k) <| by
    rw [← e'.apply_symm_apply 1, ← Category.comp_id (e'.symm 1), h₀, comp_zero, map_zero]
  refine DerivedCategory.Invertible.simple_of_endomorphism_eq_zero_or_isIso M hId fun f ↦ ?_
  obtain ⟨c, rfl⟩ : ∃ c : k, f = c • 𝟙 M := ⟨_, h f (by simpa using hId)⟩
  by_cases hc : c = 0
  · exact Or.inl (by rw [hc, zero_smul])
  · exact Or.inr ⟨c⁻¹ • 𝟙 M, by simp [smul_smul, inv_mul_cancel₀ hc],
      by simp [smul_smul, mul_inv_cancel₀ hc]⟩

/-- Let `m` be a maximal ideal of a Noetherian ring `A` and `K` a dualizing complex. Then
`RHom_A(A/m, K)` is a shift of `A/m`. -/
@[stacks 0A7L]
theorem derivedHom_residueField_iso_shift
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsDualizingComplex K)
    (m : Ideal A) (hm : m.IsMaximal) :
    ∃ n : ℤ, Nonempty
      ((derivedHom.{u, v, u} (Ideal.Quotient.mk m)).obj K ≅
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} (A ⧸ m)) 0).obj
          ((ModuleCat.uliftFunctor.{v} (A ⧸ m)).obj
            (ModuleCat.of (A ⧸ m) (A ⧸ m))))⟦n⟧) := by
  let quotientRing : Ring (A ⧸ m) := inferInstance
  let _ : Field (A ⧸ m) :=
    { Ideal.Quotient.field m with
      toDivisionRing :=
        { (Ideal.Quotient.field m).toDivisionRing with toRing := quotientRing } }
  have hfinite : (Ideal.Quotient.mk m).Finite :=
    RingHom.Finite.of_surjective _ (Ideal.Quotient.mk_surjective)
  have hdual : IsDualizingComplex
      ((derivedHom.{u, v, u} (Ideal.Quotient.mk m)).obj K) :=
    isDualizingComplex_derivedHom_of_finite.{u, v}
      (Ideal.Quotient.mk m) hfinite K hK
  let D := (derivedHom.{u, v, u} (Ideal.Quotient.mk m)).obj K
  have : Simple D := simple_of_endLinearEquiv.{u, v} D
    (nonempty_endLinearEquiv_derivedHom.{u, v} (Ideal.Quotient.mk m) hfinite K hK).some
  obtain ⟨a, b, I, hge, hle, _, ⟨eI⟩⟩ := hdual.finiteInjectiveDimension
  have := hge
  have := hle
  have : D.IsGE a := DerivedCategory.TStructure.t.isGE_of_iso eI.symm a
  have : D.IsLE b := DerivedCategory.TStructure.t.isLE_of_iso eI.symm b
  exact simple_bounded_iso_shift_field D a b

/-- Let `A` be a Noetherian local ring with residue field `κ` and `K` a dualizing complex. Then
`RHom_A(κ, K)` is a shift of `κ`. -/
theorem derivedHom_localResidueField_iso_shift
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsDualizingComplex K) :
    ∃ n : ℤ, Nonempty
      ((derivedHom.{u, v, u} (IsLocalRing.residue A)).obj K ≅
        ((DerivedCategory.singleFunctor
          (ModuleCat.{max v u} (IsLocalRing.ResidueField A)) 0).obj
            ((ModuleCat.uliftFunctor.{v} (IsLocalRing.ResidueField A)).obj
              (ModuleCat.of (IsLocalRing.ResidueField A)
                (IsLocalRing.ResidueField A))))⟦n⟧) :=
  derivedHom_residueField_iso_shift.{u, v} K hK (IsLocalRing.maximalIdeal A)
    (IsLocalRing.maximalIdeal.isMaximal A)

/-- **A dualizing complex over a field is simple.** The homothety condition identifies the
endomorphisms of the complex in the derived category with the scalars, and over a field every
nonzero scalar is invertible. -/
theorem simple_of_isDualizingComplex_field
    {k : Type u} [Field k]
    (M : DerivedCategory (ModuleCat.{max v u} k))
    (hM : IsDualizingComplex M) : Simple M := by
  obtain ⟨a, b, I, hge, hle, hInj, ⟨eI⟩⟩ := hM.finiteInjectiveDimension
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I a
  have hq := (quasiIso_homothety_iff_moduleScalarHomothety.{u, v} I).1
    (hM.homothetyQuasiIso I ⟨eI.symm⟩ hInj ⟨a, b, hge, hle⟩)
  have := (quasiIsoAt_iff_isIso_homologyMap _ 0).1 (hq.quasiIsoAt 0)
  let e := (asIso (HomologicalComplex.homologyMap (moduleScalarHomothety.{u, v} I) 0)).symm ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _
  have := simple_of_endLinearEquiv.{u, v} (DerivedCategory.Q.obj I)
    ((homologyZeroEndLinearEquiv I).symm.trans (e.toLinearEquiv.trans ULift.moduleEquiv))
  exact Simple.of_iso eI

end Dualizing
