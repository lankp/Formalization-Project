/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/InjectiveModMaximalIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.LocalCriterionEssFP
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Injectivity and flatness of the cokernel from injectivity modulo the maximal ideal

Let `R → S` be a local homomorphism of local rings with `S` essentially of finite presentation
over `R`, let `𝔪` be the maximal ideal of `R` and let `u : M → N` be a map of `S`-modules with `M`
finite over `S` and `N` of finite presentation over `S` and flat over `R`. If
`ū : M/𝔪M → N/𝔪N` is injective, then `N/u(M)` is flat over `R`, and if moreover `Ker u` is a
finite `S`-module, then `u` is injective.

## Main results

* `Module.Flat.flat_quotient_range_of_injective_mapQ_maximalIdeal`: if `ū` is injective, then
  `N/u(M)` is flat over `R`.
* `CategoryTheory.isLocalHom_map_of_isLocalHom_app`: if the components of a cone from a diagram
  of commutative rings to a ring are local homomorphisms, then so are the transition maps.

## Implementation notes

The fibre `M/𝔪M` is the quotient `M ⧸ 𝔪 • (⊤ : Submodule R M)`, and `ū` is the map
`Submodule.mapQ` of `u.restrictScalars R` between two such quotients, the required inclusion being
`Submodule.smul_top_le_comap_smul_top`. The submodules `𝔪 • (⊤ : Submodule R M)` and
`(𝔪S) • (⊤ : Submodule S M)` have the same elements, so nothing is lost by taking the quotient
over `R` rather than over `S`.

## References

* [Stacks Project, Tag 046Y](https://stacks.math.columbia.edu/tag/046Y)
-/

@[expose] public section

open CategoryTheory IsLocalRing TensorProduct
universe u u₁ u₂ u₃ u₄

namespace Module.Flat

section SMulOfTensor

variable {R : Type*} [CommRing R] (I : Ideal R) {X Y : Type*} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]

/-- The action map `I ⊗_R X → X`, `i ⊗ x ↦ i • x`, as the composite of
`LinearMap.rTensor X I.subtype` with `TensorProduct.lid`. -/
private noncomputable def smulOfTensor : I ⊗[R] X →ₗ[R] X :=
  (TensorProduct.lid R X).toLinearMap ∘ₗ LinearMap.rTensor X I.subtype

private lemma smulOfTensor_tmul (i : I) (x : X) : smulOfTensor I (i ⊗ₜ x) = (i : R) • x :=
  rfl

/-- The image of the action map `I ⊗_R X → X` is `I • X`. -/
private lemma range_smulOfTensor : LinearMap.range (smulOfTensor I (X := X)) = I • ⊤ := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    induction y using TensorProduct.inductionOn with
    | tmul i x => exact smulOfTensor_tmul I i x ▸ Submodule.smul_mem_smul i.2 Submodule.mem_top
    | add a b ha hb => simpa using Submodule.add_mem _ ha hb
  · rw [Submodule.smul_le]
    intro r hr x _
    exact ⟨(⟨r, hr⟩ : I) ⊗ₜ x, rfl⟩

/-- Over a flat module the action map `I ⊗_R X → X` is injective. -/
private lemma injective_smulOfTensor [Module.Flat R X] :
    Function.Injective (smulOfTensor I (X := X)) := by
  rw [smulOfTensor, LinearMap.coe_comp]
  exact
    (TensorProduct.lid R X).injective.comp
      (Module.Flat.iff_rTensor_injective'.mp ‹Module.Flat R X› I)

/-- The action map is natural in the module. -/
private lemma smulOfTensor_lTensor (f : X →ₗ[R] Y) (y : I ⊗[R] X) :
    smulOfTensor I (LinearMap.lTensor (↥I) f y) = f (smulOfTensor I y) := by
  induction y using TensorProduct.inductionOn with
  | tmul i x => simp [smulOfTensor_tmul]
  | add a b ha hb => simp [ha, hb]

/-- The action map lands in `I • X`. -/
private lemma smulOfTensor_mem_smul_top (y : I ⊗[R] X) :
    smulOfTensor I y ∈ I • (⊤ : Submodule R X) := by
  rw [← range_smulOfTensor]
  exact LinearMap.mem_range_self _ _

end SMulOfTensor

/-- Every module over the quotient of a ring by a maximal ideal is flat. -/
private lemma flat_of_isMaximal_quotient {R : Type*} [CommRing R] (I : Ideal R) (hI : I.IsMaximal)
    (X : Type*) [AddCommGroup X] [Module (R ⧸ I) X] : Module.Flat (R ⧸ I) X :=
  have := hI
  let : Field (R ⧸ I) := Ideal.Quotient.field I
  Module.Flat.of_free

section Flatness

variable {R : Type u₁} {S : Type u₂} {M : Type u₃} {N : Type u₄} [CommRing R] [CommRing S]
  [Algebra R S] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [AddCommGroup N]
  [Module R N] [Module S N] [IsScalarTower R S N]

/-- Injectivity of `ū : M/IM → N/IN` says that `u` pulls `IN` back into `IM`. -/
private lemma mem_smul_top_of_map_mem (I : Ideal R) (u : M →ₗ[S] N)
    (hu :
      Function.Injective
        (Submodule.mapQ (I • (⊤ : Submodule R M)) (I • (⊤ : Submodule R N)) (u.restrictScalars R)
          (Submodule.smul_top_le_comap_smul_top I (u.restrictScalars R)))) {m : M}
    (hm : u m ∈ I • (⊤ : Submodule R N)) : m ∈ I • (⊤ : Submodule R M) := by
  rw [← Submodule.Quotient.mk_eq_zero]
  exact hu (by simpa using hm)

/-- Injectivity of `ū : M/IM → N/IN` says that `u` pulls `IN` back into `IM`, hence that
`u(M) ∩ IN = I u(M)`. -/
private lemma inf_range_le_smul_range (I : Ideal R) (u : M →ₗ[S] N)
    (hu :
      Function.Injective
        (Submodule.mapQ (I • (⊤ : Submodule R M)) (I • (⊤ : Submodule R N)) (u.restrictScalars R)
          (Submodule.smul_top_le_comap_smul_top I (u.restrictScalars R)))) :
    (I • (⊤ : Submodule R N)) ⊓ LinearMap.range (u.restrictScalars R) ≤
      I • LinearMap.range (u.restrictScalars R) := by
  rintro x ⟨hx, m, rfl⟩
  rw [LinearMap.range_eq_map, ← Submodule.map_smul'']
  exact Submodule.mem_map_of_mem (mem_smul_top_of_map_mem I u hu hx)

/-- If `N` is flat over `R` and `ū : M/IM → N/IN` is injective, then the action map
`I ⊗_R (N/u(M)) → N/u(M)` is injective. -/
private lemma injective_smulOfTensor_quotient_range [Module.Flat R N] (I : Ideal R) (u : M →ₗ[S] N)
    (hu :
      Function.Injective
        (Submodule.mapQ (I • (⊤ : Submodule R M)) (I • (⊤ : Submodule R N)) (u.restrictScalars R)
          (Submodule.smul_top_le_comap_smul_top I (u.restrictScalars R)))) :
    Function.Injective (smulOfTensor I (X := N ⧸ LinearMap.range u)) := by
  set v := u.restrictScalars R with hv
  set g := ((LinearMap.range u).mkQ).restrictScalars R with hg
  have hgv : g ∘ₗ v = 0 := by
    ext m; simp [hg, hv]
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hgs : Function.Surjective g := by
    rw [hg, LinearMap.coe_restrictScalars]
    exact Submodule.mkQ_surjective _
  obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective (↥I) hgs x
  have h1 : g (smulOfTensor I y) = 0 := by
    rw [← smulOfTensor_lTensor]
    exact hx
  have h2 : smulOfTensor I y ∈ (I • (⊤ : Submodule R N)) ⊓ LinearMap.range v := by
    refine ⟨?_, ?_⟩
    · exact smulOfTensor_mem_smul_top I y
    · obtain ⟨m, hm⟩ : smulOfTensor I y ∈ LinearMap.range u :=
        (Submodule.Quotient.mk_eq_zero _).mp h1
      exact ⟨m, hm⟩
  have h3 := inf_range_le_smul_range I u hu h2
  rw [LinearMap.range_eq_map, ← Submodule.map_smul'', ← range_smulOfTensor] at h3
  obtain ⟨m, hm, hmv⟩ := h3
  obtain ⟨z, hz⟩ := hm
  have hy : LinearMap.lTensor (↥I) v z = y := by
    apply injective_smulOfTensor I (X := N)
    rw [smulOfTensor_lTensor, hz, hmv]
  rw [← hy, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hgv]
  simp

variable [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)] [Module.Finite S M]
  [Module.FinitePresentation S N]

/-- Let `R → S` be a local homomorphism of local rings with `S` essentially of finite presentation
over `R`, let `𝔪` be the maximal ideal of `R`, and let `u : M → N` be a map of `S`-modules with `M`
finite over `S`, `N` of finite presentation over `S` and `N` flat over `R`. If
`ū : M/𝔪M → N/𝔪N` is injective, then `N/u(M)` is flat over `R`. -/
public theorem flat_quotient_range_of_injective_mapQ_maximalIdeal [Module.Flat R N]
    (hS : (algebraMap R S).EssentiallyOfFinitePresentation) (u : M →ₗ[S] N)
    (hu :
      Function.Injective
        (Submodule.mapQ (maximalIdeal R • (⊤ : Submodule R M))
          (maximalIdeal R • (⊤ : Submodule R N)) (u.restrictScalars R)
          (Submodule.smul_top_le_comap_smul_top (maximalIdeal R) (u.restrictScalars R)))) :
    Module.Flat R (N ⧸ LinearMap.range u) := by
  have hQ : Module.FinitePresentation S (N ⧸ LinearMap.range u) := by
    refine
      Module.finitePresentation_of_surjective (LinearMap.range u).mkQ (Submodule.mkQ_surjective _)
        ?_
    rw [Submodule.ker_mkQ, ← Submodule.map_top]
    exact (Module.Finite.fg_top (R := S) (M := M)).map u
  refine
    Module.Flat.of_rTensor_subtype_injective_of_flat_quotient_of_essentiallyOfFinitePresentation S
      _ hS (maximalIdeal R) (maximalIdeal.isMaximal R).ne_top ?_ ?_
  · have h := injective_smulOfTensor_quotient_range (maximalIdeal R) u hu
    rw [smulOfTensor, LinearMap.coe_comp] at h
    exact h.of_comp
  · exact flat_of_isMaximal_quotient (maximalIdeal R) (maximalIdeal.isMaximal R) _

end Flatness

end Module.Flat

/-- If every component `A i → R` of a cone `ρ` from a diagram `A` of commutative rings is a local
homomorphism, then so is every transition map `A i → A j`. -/
public lemma CategoryTheory.isLocalHom_map_of_isLocalHom_app {Λ : Type u} [Preorder Λ]
    {A : Λ ⥤ CommRingCat.{u}} {R : Type u} [CommRing R]
    (ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R)) (hρ : ∀ i, IsLocalHom (ρ.app i).hom)
    ⦃i j : Λ⦄ (h : i ⟶ j) : IsLocalHom (A.map h).hom := by
  have hnat : A.map h ≫ ρ.app j = ρ.app i := by simp
  refine ⟨fun a ha => ?_⟩
  have h2 : (ρ.app j).hom ((A.map h).hom a) = (ρ.app i).hom a := by
    rw [← hnat]; rfl
  exact (hρ i).map_nonunit a (h2 ▸ ha.map (ρ.app j).hom)
