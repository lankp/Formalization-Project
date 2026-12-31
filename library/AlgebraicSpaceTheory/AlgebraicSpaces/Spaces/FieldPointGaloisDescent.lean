/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FieldPointGaloisDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Finite separable extensions of a field

## Main results

* `AlgHom.exists_algEquiv_comp_eq_of_normal`: two embeddings of a normal extension differ by an
  automorphism.
* `exists_isGalois_of_finiteDimensional_of_isSeparable`: a finite separable extension is contained
  in a finite Galois extension.
* `AlgebraicGeometry.etale_specMap_algebraMap`: a finite separable extension gives an étale morphism
  of spectra.

## References

* [Stacks Project, Tag 02Z5](https://stacks.math.columbia.edu/tag/02Z5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

/-- Two embeddings over `K` of a normal extension `L` of `K` in a field differ by an automorphism of
`L` over `K`. -/
theorem AlgHom.exists_algEquiv_comp_eq_of_normal (K L M : Type*) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Normal K L] (p q : L →ₐ[K] M) :
    ∃ σ : L ≃ₐ[K] L, q.comp σ.toAlgHom = p := by
  let : Algebra L M := q.toRingHom.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' q.comp_algebraMap.symm
  exact ⟨Normal.algHomEquivAut K M L p, (Normal.algHomEquivAut K M L).symm_apply_apply p⟩

/-- Every finite separable extension of a field `K` is contained in a finite Galois extension of
`K`. -/
theorem exists_isGalois_of_finiteDimensional_of_isSeparable (K E : Type u) [Field K] [Field E]
    [Algebra K E] [FiniteDimensional K E] [Algebra.IsSeparable K E] :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra K M) (_ : FiniteDimensional K M)
      (_ : IsGalois K M), Nonempty (E →ₐ[K] M) := by
  classical
  let A := AlgebraicClosure K
  obtain ⟨φ⟩ := IntermediateField.nonempty_algHom_of_splits (F := K) (E := E) (K := A)
    fun x ↦ ⟨Algebra.IsIntegral.isIntegral (R := K) x, IsAlgClosed.splits _⟩
  let : Algebra E A := φ.toRingHom.toAlgebra
  have : IsScalarTower K E A := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let M := IntermediateField.normalClosure K E A
  have : FiniteDimensional K M := normalClosure.is_finiteDimensional K E A
  have (f : E →ₐ[K] A) : Algebra.IsSeparable K f.fieldRange :=
    AlgEquiv.Algebra.isSeparable (AlgEquiv.ofInjectiveField f)
  have : Algebra.IsSeparable K M := by
    change Algebra.IsSeparable K (↑(⨆ f : E →ₐ[K] A, f.fieldRange : IntermediateField K A))
    infer_instance
  have : IsGalois K M := isGalois_iff.2 ⟨inferInstance, inferInstance⟩
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨(normalClosure.algHomEquiv K E A).symm φ⟩⟩

namespace AlgebraicGeometry

/-- If `L` is a finite separable extension of a field `K`, then `Spec L ⟶ Spec K` is étale. -/
theorem etale_specMap_algebraMap (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  change (algebraMap K L).Etale
  rw [RingHom.etale_algebraMap]
  exact ⟨Algebra.FormallyEtale.of_isSeparable K L,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

end AlgebraicGeometry
