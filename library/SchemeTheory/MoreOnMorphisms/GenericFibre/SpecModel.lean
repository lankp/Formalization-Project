/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/SpecModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.GenericFibre.FibreOfOpenRestriction
public import SchemeTheory.MoreOnMorphisms.GenericFibre.PolynomialQuotientBaseChange

/-!
# Geometrically irreducible fibres of a family of hypersurfaces

Let `P` be a polynomial over a ring `R` and let `a ∈ R`. If `P` is irreducible over every field over
`R` in which `a` is invertible, then the fibres of `Spec R[xᵢ] ⧸ (P)` over the points of the
principal open `D(a)` of `Spec R` are geometrically irreducible.

## Main results

* `AlgebraicGeometry.geometricallyIrreducible_fiber_specMap_mvPolynomialQuotient`

## References

* [Stacks Project, Lemma 37.27.5 (Tag 0559)](https://stacks.math.columbia.edu/tag/0559)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- If the image of `P : MvPolynomial ι R` in `κ[xᵢ]` is irreducible for every homomorphism from `R`
to a field `κ` which does not kill `a`, then the hypersurface `Spec (R[xᵢ] ⧸ (P))` has geometrically
irreducible fibres over the points of `D(a)`. -/
theorem geometricallyIrreducible_fiber_specMap_mvPolynomialQuotient {R : CommRingCat.{u}}
    {ι : Type} (P : MvPolynomial ι R) {a : R}
    (hP : ∀ (κ : Type u) [Field κ] (φ : R →+* κ), φ a ≠ 0 → Irreducible (P.map φ)) {y : Spec R}
    (hy : y ∈ PrimeSpectrum.basicOpen a) :
    GeometricallyIrreducible ((Spec.map (CommRingCat.ofHom
      (algebraMap R (MvPolynomial ι R ⧸ Ideal.span {P})))).fiberToSpecResidueField y) := by
  rw [GeometricallyIrreducible.eq_geometrically]
  intro K _ q Z fst snd hpb
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (q ≫ (Spec R).fromSpecResidueField y)
  let : Algebra R K := φ.hom.toAlgebra
  have hφa : φ.hom a ≠ 0 := fun h ↦ by
    let z : Spec (.of K) := IsLocalRing.closedPoint K
    have hpt : Spec.map φ z = y :=
      congr($hφ z).trans (Scheme.fromSpecResidueField_apply y (q z))
    refine (hpt ▸ hy : Spec.map φ z ∈ PrimeSpectrum.basicOpen a) ?_
    change φ.hom a ∈ (IsLocalRing.closedPoint K).asIdeal
    exact h ▸ Ideal.zero_mem _
  have := MvPolynomial.isDomain_quotientSpan_tensor R ι P (hP K φ.hom hφa)
  have hsq := hpb.paste_horiz (isPullback_fiberι_fiberToSpecResidueField _ y)
  exact (hsq.isoPullback ≪≫ pullback.congrHom rfl hφ.symm ≪≫
    pullbackSpecIso R _ K).hom.homeomorph.irreducibleSpace_iff.2 inferInstance

end AlgebraicGeometry
