/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Kaehler/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Preliminaries.CommutativeAlgebra.Kaehler.JacobiZariski
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# Kähler differentials, localization and base change

## Main results

* `bijective_map_of_isLocalization_base`: if `A → B` factors through a localization `Aₛ` of `A`,
  then `Ω_{B/A} ≃ Ω_{B/Aₛ}`.
* `KaehlerDifferential.exists_retraction_mapBaseChange`: for `R → A → B` with `A → B` formally
  smooth, the sequence `0 → B ⊗_A Ω_{A/R} → Ω_{B/R} → Ω_{B/A} → 0` is split exact.

## References

* [StacksProject 00RT](https://stacks.math.columbia.edu/tag/00RT)
* [StacksProject 00RV](https://stacks.math.columbia.edu/tag/00RV)
* [StacksProject 031K](https://stacks.math.columbia.edu/tag/031K)
-/

@[expose] public section

/-- Let `A → B` be a ring map and let `S ⊆ A` be a multiplicative subset whose image consists of
units of `B`, so that `B` is an `Aₛ = S⁻¹A`-algebra. Then the canonical `B`-linear map
`Ω_{B/A} → Ω_{B/Aₛ}` is bijective. -/
@[stacks 00RT "(1)", ega "0 20.5.5" "special case"]
theorem bijective_map_of_isLocalization_base
    (A : Type*) [CommRing A] (B : Type*) [CommRing B] [Algebra A B]
    (S : Submonoid A) (Aₛ : Type*) [CommRing Aₛ] [Algebra A Aₛ] [IsLocalization S Aₛ]
    [Algebra Aₛ B] [IsScalarTower A Aₛ B] :
    Function.Bijective (KaehlerDifferential.map A Aₛ B B) := by
  refine ⟨?_, KaehlerDifferential.map_surjective A Aₛ B⟩
  have : Algebra.FormallyUnramified A Aₛ :=
    Algebra.FormallyUnramified.of_isLocalization (M := S) (Rₘ := Aₛ)
  have : Subsingleton (Ω[Aₛ⁄A]) := (Algebra.formallyUnramified_iff A Aₛ).mp this
  have : Subsingleton (TensorProduct Aₛ B (Ω[Aₛ⁄A])) := by infer_instance
  have hexact := KaehlerDifferential.exact_mapBaseChange_map A Aₛ B
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, hy⟩ := (hexact x).mp hx
  rw [← hy, Subsingleton.elim y 0, map_zero]

add_to_stacks 00RT "(2)" KaehlerDifferential.isLocalizedModule_map
add_to_ega "0 20.5.9" KaehlerDifferential.isLocalizedModule_map

/-! ## Base change of the module of differentials -/

add_to_stacks 00RV "for any pushout square" KaehlerDifferential.tensorKaehlerEquivBase
add_to_sga "3 III 0.12" "special case" KaehlerDifferential.tensorKaehlerEquivBase
add_to_sga "3 III 4.8" "(iii), special case" KaehlerDifferential.tensorKaehlerEquivBase
add_to_sga "3 VIA 1.3.2" "Differentials clause" KaehlerDifferential.tensorKaehlerEquivBase
add_to_sga "5 III 6.9" "special case" KaehlerDifferential.tensorKaehlerEquivBase
add_to_sga "7 VI 5.5" "special case" KaehlerDifferential.tensorKaehlerEquivBase
add_to_ega "0 21.3.6" "partial" KaehlerDifferential.tensorKaehlerEquivBase
add_to_ega "0 22.4.4.7" "more general" KaehlerDifferential.tensorKaehlerEquivBase
add_to_ega "0 22.4.8" "more general" KaehlerDifferential.tensorKaehlerEquivBase
add_to_ega "IV 16.4.5" "special case" KaehlerDifferential.tensorKaehlerEquivBase
add_to_ega "IV 16.5.10" "(16.5.10.1) affine case" KaehlerDifferential.tensorKaehlerEquivBase
add_to_stacks 00RV "the variant over the base-changed algebra"
  KaehlerDifferential.tensorKaehlerEquiv
add_to_ega "0 20.5.5" KaehlerDifferential.tensorKaehlerEquiv
add_to_ega "0 21.3.6" "partial" KaehlerDifferential.tensorKaehlerEquiv
add_to_ega "0 22.4.4.7" "more general" KaehlerDifferential.tensorKaehlerEquiv
add_to_ega "0 22.4.8" "more general" KaehlerDifferential.tensorKaehlerEquiv
add_to_ega "IV 16.5.10" "(16.5.10.1) affine case" KaehlerDifferential.tensorKaehlerEquiv
add_to_ega "0 20.5.5" KaehlerDifferential.tensorKaehlerEquivBase

open TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

open scoped TensorProduct

namespace DCAG.KaehlerDifferential.TowerSplitting

/-- An exact sequence of modules `M → N → P` with `f` injective, `g` surjective and `P` projective
is left split: `f` admits a retraction. -/
private theorem exists_retraction_of_exact_of_projective {R M N P : Type*} [Semiring R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]
    [Module.Projective R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P} (h : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) :
    ∃ r : N →ₗ[R] M, r ∘ₗ f = LinearMap.id :=
  ((h.split_tfae hf hg).out 1 2).mp (Module.projective_lifting_property g LinearMap.id hg)

/-- Let `R → A → B` be ring maps with `A → B` formally smooth. Then `B ⊗_A Ω_{A/R} → Ω_{B/R}` has a
`B`-linear retraction, so that `0 → B ⊗_A Ω_{A/R} → Ω_{B/R} → Ω_{B/A} → 0` is split exact. -/
@[stacks 031K,
  ega
  "0 20.5.7" "(ii), sufficiency",
  ega "IV 17.2.3" "(ii), affine case",
  ega "0 20.7.3" "discrete case, necessity",
  ega "0 20.7.2" "sufficiency",
  sga "1 II 4.3" "(i) inj., affine case",
  sga "1 II 4.4" "special case",
  sga "6 VIII 2.6" "partial"]
theorem _root_.KaehlerDifferential.exists_retraction_mapBaseChange (R : Type*) [CommRing R]
    (A B : Type*) [CommRing A] [CommRing B] [Algebra R A] [Algebra A B] [Algebra R B]
    [IsScalarTower R A B] [Algebra.FormallySmooth A B] :
    ∃ r : Ω[B⁄R] →ₗ[B] B ⊗[A] Ω[A⁄R],
      r ∘ₗ KaehlerDifferential.mapBaseChange R A B = LinearMap.id :=
  have ⟨_, _⟩ := (Algebra.formallySmooth_iff A B).mp ‹_›
  exists_retraction_of_exact_of_projective (KaehlerDifferential.exact_mapBaseChange_map R A B)
    (_root_.KaehlerDifferential.mapBaseChange_injective R A B)
    (KaehlerDifferential.map_surjective R A B)

end DCAG.KaehlerDifferential.TowerSplitting
