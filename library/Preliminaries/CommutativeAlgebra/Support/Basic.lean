/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Support/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Spectrum.Prime.Module
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# The support of a base change

Let `R → S` be a ring map and `N` the base change to `S` of an `R`-module `M`.

## Main results

* `IsBaseChange.annihilator_le_comap_annihilator`: the annihilator of `M` annihilates `N`.
* `IsBaseChange.support_eq_preimage_comap`: if `M` is finite, then `Supp(N)` is the inverse image of
  `Supp(M)`.

## References

* [StackProject 0BUR](https://stacks.math.columbia.edu/tag/0BUR)
-/

@[expose] public section

open TensorProduct

namespace PrimeSpectrum

/-- The fibre of `S ⊗_R M` at a prime `𝔮 ⊆ S` is the fibre of `M` at `𝔭 = 𝔮 ∩ R` extended along
the residue field extension `κ(𝔭) → κ(𝔮)`; being a field extension it is faithfully flat, so the
fibre at `𝔮` is nonzero as soon as the fibre at `𝔭` is. -/
theorem nontrivial_residueField_tensorProduct_baseChange {R S M : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] {p : PrimeSpectrum R}
    (q : PrimeSpectrum S) (hpq : p.asIdeal = q.asIdeal.comap (algebraMap R S))
    [Nontrivial (p.asIdeal.ResidueField ⊗[R] M)] :
    Nontrivial (q.asIdeal.ResidueField ⊗[S] (S ⊗[R] M)) := by
  let φ := Ideal.ResidueField.mapₐ (R := R) p.asIdeal q.asIdeal (Algebra.ofId R S) hpq
  let _ : Algebra p.asIdeal.ResidueField q.asIdeal.ResidueField := φ.toRingHom.toAlgebra
  have : IsScalarTower R p.asIdeal.ResidueField q.asIdeal.ResidueField := .of_algHom φ
  rw [(AlgebraTensorModule.cancelBaseChange R S q.asIdeal.ResidueField
        q.asIdeal.ResidueField M).toEquiv.nontrivial_congr,
    ← (AlgebraTensorModule.cancelBaseChange R p.asIdeal.ResidueField q.asIdeal.ResidueField
        q.asIdeal.ResidueField M).toEquiv.nontrivial_congr]
  infer_instance

end PrimeSpectrum

namespace IsBaseChange

/-- The annihilator of `M` is carried into the annihilator of any base change of `M`: if
`f : M →ₗ[R] N` exhibits `N` as `S ⊗_R M`, then every `a ∈ Ann_R(M)` has
`algebraMap R S a ∈ Ann_S(N)`. -/
theorem annihilator_le_comap_annihilator {R S M N : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} (h : IsBaseChange S f) :
    Module.annihilator R M ≤ (Module.annihilator S N).comap (algebraMap R S) := fun a ha ↦
  have H : LinearMap.lsmul S N (algebraMap R S a) = 0 :=
    h.algHom_ext _ _ fun m ↦ by simp [← map_smul, Module.mem_annihilator.mp ha]
  Module.mem_annihilator.mpr fun n ↦ congr($H n)

/-- Let `R → S` be a ring map, let `M` be a finite `R`-module and let `f : M →ₗ[R] N` exhibit the
`S`-module `N` as the base change `S ⊗_R M`. Then `Supp_S(N)` is the inverse image of `Supp_R(M)`
under the map `Spec(S) → Spec(R)` induced by `R → S`. -/
@[stacks 0BUR]
theorem support_eq_preimage_comap {R S M N : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup N]
    [Module R N] [Module S N] [IsScalarTower R S N] {f : M →ₗ[R] N} (h : IsBaseChange S f) :
    Module.support S N = PrimeSpectrum.comap (algebraMap R S) ⁻¹' Module.support R M := by
  have : Module.Finite S N := .equiv h.equiv
  refine subset_antisymm (fun q hq ↦ ?_) ?_
  · simp only [Set.mem_preimage, Module.mem_support_iff_of_finite,
      PrimeSpectrum.comap_asIdeal] at hq ⊢
    exact h.annihilator_le_comap_annihilator.trans (Ideal.comap_mono hq)
  · rw [← h.equiv.support_eq]
    intro q hq
    simp only [Set.mem_preimage,
      Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hq ⊢
    exact PrimeSpectrum.nontrivial_residueField_tensorProduct_baseChange q
      (PrimeSpectrum.comap_asIdeal _ q)

end IsBaseChange

add_to_ega "0 1.7.1" "definition of Supp(M)" Module.support
add_to_sga "2 III 1.1" "the Supp M clause" Module.support

add_to_ega "0 1.7.4" Module.support_eq_zeroLocus
add_to_stacks 00L2 "the support of a finite module is closed" Module.isClosed_support
add_to_sga "3 VIA 2.1.3" "special case" Module.isClosed_support
add_to_ega "0 16.1.7" "partial" Module.isClosed_support
add_to_ega "0 5.2.2" "special case" Module.isClosed_support
add_to_ega "I 4.1.2" "affine case" Module.isClosed_support
add_to_ega "IV 5.1.12" "special case" Module.isClosed_support
add_to_ega "IV 8.9.1" "closedness of Supp(F)" Module.isClosed_support

add_to_ega "0 1.7.2" Module.support_of_exact

add_to_stacks 0585 Module.support_eq_empty_iff
add_to_ega "0 1.7.1" "M = 0 ⇔ Supp M = ∅" Module.support_eq_empty_iff

/-- The support of a submodule is contained in the support of the ambient module. -/
@[stacks 00L3 "(2)", ega "0 1.7.2" "partial"]
theorem support_submodule_subset
    {R : Type*} {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) :
    Module.support R N ⊆ Module.support R M :=
  Module.support_subset_of_injective N.subtype Subtype.val_injective

open PrimeSpectrum

variable {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-- If the support of a module equals the zero locus of some finitely generated ideal `I`, then the
support is closed in `Spec R` and its complement is quasi-compact. -/
lemma support_isClosed_and_compl_isCompact_of_eq_zeroLocus_FG
    {I : Ideal R} (hI : I.FG)
    (hsupp : Module.support R M = zeroLocus (I : Set R)) :
    IsClosed (Module.support R M) ∧ IsCompact (Module.support R M)ᶜ := by
  have hClosed : IsClosed (Module.support R M) := by
    rw [hsupp]; exact isClosed_zeroLocus _
  exact ⟨hClosed, (isCompact_isOpen_iff_ideal.mpr ⟨I, hI, by rw [hsupp]⟩).left⟩

add_to_ega "I 10.8.12" "affine case, M finite" Module.support_quotient
