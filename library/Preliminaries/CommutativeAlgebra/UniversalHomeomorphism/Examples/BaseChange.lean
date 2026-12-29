/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/UniversalHomeomorphism/Examples/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.UniversalHomeomorphism.Examples.PowerConditions
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Universal homeomorphisms: base change

Base change of surjective ring maps, the power condition on residue field extensions, and the
criteria for an integral ring map to be a closed embedding, resp. a homeomorphism, on spectra
universally, from `StacksFrontier.RingTheory.UniversalHomeomorphism.Examples`.

## Main results

* `Algebra.IsPushout.surjective_and_ker_eq_map_of_surjective`: the base change of a surjective
  ring map is surjective, with kernel the image ideal of the original kernel.
* `Ideal.ResidueField.exists_pow_mem_range_map`: the power condition passes to the residue
  field extensions induced by a ring map having it.
* `Algebra.IsPushout.injective_comap_and_residueFieldMap_isPurelyInseparable`: injectivity on
  spectra together with pure inseparability of the residue field extensions is stable under
  base change.
* `PrimeSpectrum.isClosedEmbedding_comap_of_isIntegral`,
  `PrimeSpectrum.isClosedEmbedding_comap_and_baseChange_of_injective_comap_of_isPurelyInseparable`,
  `PrimeSpectrum.isHomeomorph_comap_and_baseChange_of_bijective_comap_of_isPurelyInseparable`:
  an integral ring map injective, resp. bijective, on spectra is a closed embedding, resp. a
  homeomorphism, on spectra, universally so when the residue field extensions are purely
  inseparable.

## References

* [Stacks Project, Tag 0BR6](https://stacks.math.columbia.edu/tag/0BR6)
* [Stacks Project, Tag 0BR8](https://stacks.math.columbia.edu/tag/0BR8)
* [Stacks Project, Tag 0BRB](https://stacks.math.columbia.edu/tag/0BRB)
* [Stacks Project, Tag 0BRC](https://stacks.math.columbia.edu/tag/0BRC)
* [Stacks Project, Tag 0BRD](https://stacks.math.columbia.edu/tag/0BRD)
-/

@[expose] public section

universe u v u' v' w

/-- Every element of the residue field `κ(q)` of a prime `q` of `S` is a ratio of two elements of
the image of `S`, the denominator coming from an element outside `q`. -/
public theorem Ideal.exists_div_algebraMap_residueField_eq {S : Type*} [CommRing S]
    (q : Ideal S) [q.IsPrime] (x : q.ResidueField) :
    ∃ y z : S, z ∉ q ∧ algebraMap S q.ResidueField y / algebraMap S q.ResidueField z = x := by
  obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective (R := Localization.AtPrime q) x
  obtain ⟨y, ⟨z, hz⟩, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl u
  refine ⟨y, z, hz, ?_⟩
  have hz0 : algebraMap S q.ResidueField z ≠ 0 := by simpa using hz
  rw [div_eq_iff hz0]
  simp only [IsScalarTower.algebraMap_apply S (Localization.AtPrime q) q.ResidueField,
    IsLocalRing.ResidueField.algebraMap_eq, ← map_mul]
  exact congrArg _ (IsLocalization.mk'_spec (Localization.AtPrime q) y ⟨z, hz⟩).symm

section

open TensorProduct

/-- Extending the base field of a nonzero fibre ring keeps it nonzero: if `K ⊗[R] S` is nonzero
for a field `K`, then so is `L ⊗[R] S` for every nonzero `K`-algebra `L`. -/
private theorem nontrivial_tensorProduct_of_isScalarTower {R S K L : Type*} [CommRing R]
    [CommRing S] [Field K] [CommRing L] [Algebra R S] [Algebra R K] [Algebra R L] [Algebra K L]
    [IsScalarTower R K L] [Nontrivial L] (h : Nontrivial (K ⊗[R] S)) : Nontrivial (L ⊗[R] S) := by
  have : Nontrivial (L ⊗[K] (K ⊗[R] S)) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left
      (R := K) (A := L) (B := K ⊗[R] S) (algebraMap K _).injective
  exact (Algebra.TensorProduct.cancelBaseChange R K K L S).injective.nontrivial

/-- The fibre ring of a base change is the base change of the fibre ring: for a pushout square
`R → S`, `R' → S'` and an `R'`-algebra `T`, the ring `T ⊗[R'] S'` is nonzero as soon as `T ⊗[R] S`
is. -/
private theorem nontrivial_tensorProduct_of_isPushout {R S R' S' : Type*} [CommRing R] [CommRing S]
    [CommRing R'] [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra S S'] [Algebra R' S']
    [Algebra R S'] [IsScalarTower R R' S'] [IsScalarTower R S S'] [Algebra.IsPushout R S R' S']
    {T : Type*} [CommRing T] [Algebra R T] [Algebra R' T] [IsScalarTower R R' T]
    (h : Nontrivial (T ⊗[R] S)) : Nontrivial (T ⊗[R'] S') := by
  have : Nontrivial (S ⊗[R] T) := (Algebra.TensorProduct.comm R T S).injective.nontrivial
  have : Nontrivial (S' ⊗[R'] T) :=
    (Algebra.IsPushout.cancelBaseChangeAlg R S R' S' T).symm.injective.nontrivial
  exact (Algebra.TensorProduct.comm R' S' T).injective.nontrivial

/-- Surjectivity of the map of spectra is stable under base change: this is the second half of
Stacks Tag 00FI, for an arbitrary pushout square `R → S`, `R' → S'` of algebras. -/
private theorem surjective_comap_of_isPushout {R S R' S' : Type*}
    [CommRing R] [CommRing S] [CommRing R'] [CommRing S'] [Algebra R S] [Algebra R R']
    [Algebra S S'] [Algebra R' S'] [Algebra R S'] [IsScalarTower R R' S'] [IsScalarTower R S S']
    [Algebra.IsPushout R S R' S']
    (h : Function.Surjective (PrimeSpectrum.comap (algebraMap R S))) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap R' S')) := by
  intro p'
  rw [← Set.mem_range, ← PrimeSpectrum.nontrivial_iff_mem_rangeComap]
  set p : Ideal R := p'.asIdeal.comap (algebraMap R R')
  let _ : Algebra p.ResidueField p'.asIdeal.ResidueField :=
    (Ideal.ResidueField.map p p'.asIdeal (algebraMap R R') rfl).toAlgebra
  have : IsScalarTower R p.ResidueField p'.asIdeal.ResidueField :=
    .of_algebraMap_eq fun x => by
      rw [RingHom.algebraMap_toAlgebra, Ideal.ResidueField.map_algebraMap,
        ← IsScalarTower.algebraMap_apply]
  have hp : Nontrivial (p.ResidueField ⊗[R] S) :=
    (PrimeSpectrum.nontrivial_iff_mem_rangeComap (⟨p, inferInstance⟩ : PrimeSpectrum R)).mpr (h _)
  exact nontrivial_tensorProduct_of_isPushout (nontrivial_tensorProduct_of_isScalarTower hp)

end
