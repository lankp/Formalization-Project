/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Valuative/GermInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.SpreadingOut
public import Mathlib.Topology.Irreducible
public import Preliminaries.CommutativeAlgebra.Localization.AwayToAtPrime

/-!
# Injectivity of germs on reduced schemes

* `AlgebraicGeometry.Scheme.isGermInjective_of_isReduced_of_finite_irreducibleComponents`: on a
  reduced scheme with finitely many irreducible components, every point has an affine open
  neighbourhood whose ring of sections injects into the local ring of the point.

## References

* [Stacks Project, Tag 0BX3](https://stacks.math.columbia.edu/tag/0BX3)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A space with an open embedding into a space with finitely many irreducible components has
finitely many irreducible components. -/
lemma finite_irreducibleComponents_of_isOpenEmbedding
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : Y → Z) (hf : Topology.IsOpenEmbedding f)
    (hZ : (irreducibleComponents Z).Finite) :
    (irreducibleComponents Y).Finite := by
  classical
  apply (hZ.image fun C : Set Z ↦ f ⁻¹' C).subset
  intro C hC
  obtain ⟨D, hD, hCD⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (f '' C) (hC.1.image f hf.continuous.continuousOn)
  have hsub : C ⊆ f ⁻¹' D := fun y hy ↦ hCD ⟨y, hy, rfl⟩
  obtain ⟨y, hy⟩ := hC.1.1
  exact ⟨D, hD, (Set.Subset.antisymm hsub (hC.2 (preimage_mem_irreducibleComponents
    hD hf ⟨f y, hsub hy, y, rfl⟩).1 hsub)).symm⟩

/-- The spectrum of a reduced ring with finitely many irreducible components is germ injective. -/
private lemma isGermInjective_Spec_of_isReduced_finite_irreducibleComponents
    (R : CommRingCat.{u}) [_root_.IsReduced R]
    (hR : (irreducibleComponents (PrimeSpectrum R)).Finite) :
    (Spec R).IsGermInjective := by
  apply Scheme.IsGermInjective.Spec
  intro p hp
  have : p.IsPrime := hp
  obtain ⟨f, hf, hinj⟩ :=
    exists_injective_localizationAwayToAtPrime_of_isReduced_finite_minimalPrimes p
      (((Equiv.set_finite_iff
        (minimalPrimes.equivIrreducibleComponents R).toEquiv).mpr hR).subset
          (Set.sep_subset _ _))
  refine ⟨f, hf, ?_⟩
  intro x y hyx hy
  have hxAway : algebraMap R (Localization.Away f) x = 0 := by
    apply hinj
    simpa [localizationAwayToAtPrime] using
      (IsLocalization.map_eq_zero_iff p.primeCompl _ _).2 ⟨⟨y, hy⟩, hyx⟩
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ _] at hxAway
  obtain ⟨⟨z, n, rfl⟩, hn⟩ := hxAway
  exact ⟨n, hn⟩

/-- A reduced affine scheme with finitely many irreducible components is germ injective. -/
private lemma isGermInjective_of_isAffine_isReduced_finite_irreducibleComponents
    (Y : Scheme.{u}) [IsAffine Y] [IsReduced Y]
    (hY : (irreducibleComponents Y).Finite) : Y.IsGermInjective := by
  let R := Γ(Y, ⊤)
  have : _root_.IsReduced R := (affine_isReduced_iff R).mp
    (isReduced_of_isOpenImmersion Y.isoSpec.inv)
  have : (Spec R).IsGermInjective :=
    isGermInjective_Spec_of_isReduced_finite_irreducibleComponents R
      (finite_irreducibleComponents_of_isOpenEmbedding Y.isoSpec.inv
        Y.isoSpec.inv.isOpenEmbedding hY)
  intro y
  have : Y.IsGermInjectiveAt (Y.isoSpec.inv (Y.isoSpec.hom y)) := inferInstance
  simpa using this

/-- A reduced scheme with finitely many irreducible components is germ injective: every point has an
affine open neighbourhood whose ring of sections injects into the local ring of the point. -/
lemma Scheme.isGermInjective_of_isReduced_of_finite_irreducibleComponents
    (X : Scheme.{u}) [IsReduced X]
    (hX : (irreducibleComponents X).Finite) : X.IsGermInjective :=
  @Scheme.IsGermInjective.of_openCover _ X.affineCover (fun i ↦ by
    have : IsReduced (X.affineCover.X i) :=
      isReduced_of_isOpenImmersion (X.affineCover.f i)
    exact isGermInjective_of_isAffine_isReduced_finite_irreducibleComponents _
      (finite_irreducibleComponents_of_isOpenEmbedding (X.affineCover.f i)
      (X.affineCover.f i).isOpenEmbedding hX))

end AlgebraicGeometry

end
