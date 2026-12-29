/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FieldPointGaloisDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Galois.Basic
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.DescentFullyFaithful

/-!
# Galois descent for field-valued points of a scheme

A morphism `Spec L ⟶ X` which is invariant under every element of the Galois group of a
finite Galois extension `L/K` factors through `Spec K`, and the graphs of the automorphisms
of `L/K` cover the self-product `Spec L ×_{Spec K} Spec L`. Together these two facts are the
descent data for field-valued points of a scheme along a finite Galois extension.

The input for producing such an extension is also collected here: a scheme étale over
`Spec K` with a point has a point valued in a finite separable extension of `K`, and every
finite separable extension of `K` embeds into a finite Galois one.

## Main results

* `exists_isGalois_of_finiteDimensional_of_isSeparable`: a finite separable extension embeds
  into a finite Galois extension.
* `AlgebraicGeometry.etale_specMap_algebraMap`: a finite separable extension of fields gives
  an étale morphism of spectra.

## Implementation notes

`Spec` is contravariant on rings, so an automorphism `σ` of `L` over `K` acts on `Spec L` by
`Spec.map σ`, and invariance of a morphism `f : Spec L ⟶ X` is `Spec.map σ ≫ f = f` for every
`σ`. The factorization is read off the description of a field-valued point of a scheme as a
point together with an embedding of its residue field
(`AlgebraicGeometry.Scheme.SpecToEquivOfField`): invariance says that the embedding lands in
the fixed field of the Galois group, which is the image of `K`.

The covering statement is phrased with the graph morphisms given by
`CategoryTheory.Limits.pullback.lift (Spec.map σ) (𝟙 _)`; each is a section of the second
projection and therefore an open immersion, so the family is an étale covering.

## References

* [Stacks Project, Tag 02Z5](https://stacks.math.columbia.edu/tag/02Z5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

/-! ### Two facts about finite separable extensions -/

/-- Two embeddings of a normal extension `L/K` into a field `M` over `K` differ by an
automorphism of `L/K`. -/
theorem AlgHom.exists_algEquiv_comp_eq_of_normal (K L M : Type*) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Normal K L] (p q : L →ₐ[K] M) :
    ∃ σ : L ≃ₐ[K] L, q.comp σ.toAlgHom = p := by
  let : Algebra L M := q.toRingHom.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' q.comp_algebraMap.symm
  exact ⟨Normal.algHomEquivAut K M L p, (Normal.algHomEquivAut K M L).symm_apply_apply p⟩

/-- Every finite separable extension of `K` embeds into a finite Galois extension of `K`,
namely into the normal closure of the extension inside an algebraic closure of `K`. -/
theorem exists_isGalois_of_finiteDimensional_of_isSeparable (K E : Type u) [Field K] [Field E]
    [Algebra K E] [FiniteDimensional K E] [Algebra.IsSeparable K E] :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra K M) (_ : FiniteDimensional K M)
      (_ : IsGalois K M), Nonempty (E →ₐ[K] M) := by
  classical
  let A := AlgebraicClosure K
  obtain ⟨φ⟩ := IntermediateField.nonempty_algHom_of_splits (F := K) (E := E) (K := A)
    fun x => ⟨Algebra.IsIntegral.isIntegral (R := K) x, IsAlgClosed.splits _⟩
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

/-! ### Spectra of field extensions -/

/-- The morphism of spectra induced by a finite separable extension of fields is étale. -/
theorem etale_specMap_algebraMap (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  change (algebraMap K L).Etale
  rw [RingHom.etale_algebraMap]
  exact ⟨Algebra.FormallyEtale.of_isSeparable K L,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

end AlgebraicGeometry

end
