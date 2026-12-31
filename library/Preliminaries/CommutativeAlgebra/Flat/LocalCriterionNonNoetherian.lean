/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/LocalCriterionNonNoetherian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
public import Preliminaries.CommutativeAlgebra.SpreadingOut.ModuleMapSystem
public import Preliminaries.CommutativeAlgebra.SpreadingOut.ResidueFibre

/-!
# Injectivity modulo the maximal ideal for maps essentially of finite presentation

Let `R → S` be a local homomorphism of local rings, essentially of finite presentation, and let
`u : M → N` be a map of `S`-modules of finite presentation with `N` flat over `R`.

## Main results

* `Module.Flat.injective_and_flat_quotient_range_of_injective_mapQ_maximalIdeal`: if `M/𝔪M → N/𝔪N`
  is injective, then `u` is injective and `N/u(M)` is flat over `R`.

## References

* [Stacks Project, Tag 046Y](https://stacks.math.columbia.edu/tag/046Y)
-/

@[expose] public section

universe u u₁ u₂ u₃ u₄
open CategoryTheory Limits IsLocalRing

namespace Module.Flat

/-- Let `A → B` be a local homomorphism of local rings, both essentially of finite type over `ℤ`,
and let `u : M → N` be a map of `B`-modules with `M` finite and `N` flat over `A`. If only the
elements of `𝔪M` go to `𝔪N`, for `𝔪` the maximal ideal of `A`, then `u` is injective. -/
private theorem injective_of_essFiniteType {A B M N : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (φ : A →+* B) [IsLocalHom φ] [Algebra.EssFiniteType ℤ A]
    (hφ : φ.EssFiniteType) [AddCommGroup M] [Module B M] [Module.Finite B M] [AddCommGroup N]
    [Module B N] (hN : letI := Module.compHom N φ; Module.Flat A N) (u : M →ₗ[B] N)
    (hu : ∀ m, u m ∈ (maximalIdeal A).map φ • (⊤ : Submodule B N) →
      m ∈ (maximalIdeal A).map φ • (⊤ : Submodule B M)) : Function.Injective u := by
  let := φ.toAlgebra
  let := Module.compHom M φ
  let := Module.compHom N φ
  have : IsScalarTower A B M := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A B N := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsLocalHom (algebraMap A B) := ‹IsLocalHom φ›
  have : Algebra.EssFiniteType A B := hφ
  have : Module.Flat A N := hN
  have : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing ℤ A
  have : IsNoetherianRing B := Algebra.EssFiniteType.isNoetherianRing A B
  refine (injective_and_flat_quotient_range_of_injective_mapQ (S := B) (u.restrictScalars A)
    ((DCAG.Flatness.FibreNonZeroDivisor.mapQ_injective_iff _).mpr fun m hm ↦ ?_)).1
  exact (mem_map_smul_top_iff (S := B) _ m).mp (hu m ((mem_map_smul_top_iff (S := B) _ _).mpr hm))

/-- `Module.Flat.injective_of_injective_mapQ_maximalIdeal` when `R`, `S`, `M` and `N` lie in one
universe. -/
private theorem injective_of_univ_eq {R S M N : Type u} [CommRing R] [CommRing S] [IsLocalRing R]
    [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] [AddCommGroup M] [Module R M]
    [Module S M] [IsScalarTower R S M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] [Module.FinitePresentation S M] [Module.FinitePresentation S N]
    [Module.Flat R N] (hS : (algebraMap R S).EssentiallyOfFinitePresentation) (u : M →ₗ[S] N)
    (hu :
      Function.Injective
        (Submodule.mapQ (maximalIdeal R • (⊤ : Submodule R M))
          (maximalIdeal R • (⊤ : Submodule R N)) (u.restrictScalars R)
          (Submodule.smul_top_le_comap_smul_top (maximalIdeal R) (u.restrictScalars R)))) :
    Function.Injective u := by
  obtain ⟨Λ, _, _, _, A, B, φ, MF, NF, instM, instN, hsmulM, hsmulN, ρ, σ, μ, ν, hρ, hσ, hμ, hν,
      us, hcomm, hμsemi, hνsemi, hAloc, hBloc, hφloc, hρloc, hσloc, hAess, hφess, hMfin, hNfin,
      hcart, hMbc, hNbc, husmul, huscolim⟩ :=
    RingHom.EssentiallyOfFinitePresentation.exists_isColimit_essFiniteType_module_map hS u
  refine SpreadingOut.injective_of_forall_exists_ge_injective u hμ hν us huscolim fun i ↦ ?_
  obtain ⟨j, hij, hflatj⟩ := Module.Flat.exists_ge_flat_of_isColimit (R := R) (S := S) (M := N)
    instN hsmulN hρ hσ hν hcomm hνsemi hAloc hBloc hφloc
    (CategoryTheory.isLocalHom_map_of_isLocalHom_app ρ hρloc) hAess hφess hNfin hcart hNbc i
  refine ⟨j, hij, ?_⟩
  have := hAloc j
  have := hBloc j
  have := hφloc j
  have := hAess j
  have := hMfin j
  have hmj : (maximalIdeal R).comap (ρ.app j).hom = maximalIdeal (A.obj j) :=
    have : IsLocalRing (((Functor.const Λ).obj (CommRingCat.of R)).obj j) :=
      inferInstanceAs (IsLocalRing R)
    have := hρloc j
    SpreadingOut.comap_maximalIdeal_of_isLocalHom (ρ.app j).hom
  let uj : MF.obj j →ₗ[B.obj j] NF.obj j := ⟨(us.app j).hom.toAddHom, husmul j⟩
  refine injective_of_essFiniteType (φ.app j).hom (hφess j) hflatj uj fun m hm ↦ ?_
  rw [← hmj] at hm ⊢
  refine SpreadingOut.mem_smul_top_of_leg_mem_smul_top φ ρ σ μ instM hsmulM hcomm hμsemi hρ hσ hμ
    hAloc hBloc hφloc hρloc hσloc hcart hMbc j m ?_
  have hm' : u (μ.app j m) ∈ (maximalIdeal R).map (algebraMap R S) • (⊤ : Submodule S N) :=
    (huscolim j m).symm ▸ DCAG.SpreadingOut.QuotientSystem.subN_le_comap_leg φ ρ σ ν
      (maximalIdeal R) instN hcomm hνsemi j hm
  exact (mem_map_smul_top_iff (M := M) (S := S) _ _).mpr <|
    (DCAG.Flatness.FibreNonZeroDivisor.mapQ_injective_iff _).mp hu <|
      (mem_map_smul_top_iff (S := S) _ _).mp hm'

/-- Let `R → S` be a local homomorphism of local rings, essentially of finite presentation, and let
`u : M → N` be a map of `S`-modules of finite presentation with `N` flat over `R`. If `M/𝔪M → N/𝔪N`
is injective, then `u` is injective. -/
theorem injective_of_injective_mapQ_maximalIdeal {R : Type u₁} {S : Type u₂} {M : Type u₃}
    {N : Type u₄} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [Module.FinitePresentation S M] [Module.FinitePresentation S N] [Module.Flat R N]
    (hS : (algebraMap R S).EssentiallyOfFinitePresentation) (u : M →ₗ[S] N)
    (hu :
      Function.Injective
        (Submodule.mapQ (maximalIdeal R • (⊤ : Submodule R M))
          (maximalIdeal R • (⊤ : Submodule R N)) (u.restrictScalars R)
          (Submodule.smul_top_le_comap_smul_top (maximalIdeal R) (u.restrictScalars R)))) :
    Function.Injective u := by
  let R' := ULift.{max u₂ u₃ u₄} R
  let S' := ULift.{max u₁ u₃ u₄} S
  let M' := ULift.{max u₁ u₂ u₄} M
  let N' := ULift.{max u₁ u₂ u₃} N
  let : Algebra R' S' := ULift.algebra' R S'
  have : IsLocalRing R' := .ulift R
  have : IsLocalRing S' := .ulift S
  have : IsLocalHom (algebraMap R' S') := isLocalHom_algebraMap_ulift
  have : Module.FinitePresentation S' M' := .ulift S M
  have : Module.FinitePresentation S' N' := .ulift S N
  have : Module.Flat R' N' := .ulift_ulift R N
  let u' : M' →ₗ[S'] N' :=
    { toFun m := ⟨u m.down⟩
      map_add' a b := congrArg ULift.up (map_add u a.down b.down)
      map_smul' a b := congrArg ULift.up (map_smul u a.down b.down) }
  have hu' := injective_of_univ_eq hS.ulift u' <|
    (DCAG.Flatness.FibreNonZeroDivisor.mapQ_injective_iff _).mpr fun m hm ↦
      mem_maximalIdeal_smul_top_ulift_iff.mpr <|
        (DCAG.Flatness.FibreNonZeroDivisor.mapQ_injective_iff _).mp hu <|
          mem_maximalIdeal_smul_top_ulift_iff.mp hm
  exact fun a b hab ↦ congrArg ULift.down (@hu' ⟨a⟩ ⟨b⟩ (congrArg ULift.up hab))

end Module.Flat

open IsLocalRing in
/-- Let `R → S` be a local homomorphism of local rings, essentially of finite presentation, and let
`u : M → N` be a map of `S`-modules of finite presentation with `N` flat over `R`. If `M/𝔪M → N/𝔪N`
is injective, then `u` is injective and `N/u(M)` is flat over `R`. See also [SGA, 1 IV 5.7]. -/
@[stacks 046Y]
theorem Module.Flat.injective_and_flat_quotient_range_of_injective_mapQ_maximalIdeal
    {R S M N : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [Module.FinitePresentation S M] [Module.FinitePresentation S N] [Module.Flat R N]
    (hS : (algebraMap R S).EssentiallyOfFinitePresentation) (u : M →ₗ[S] N)
    (hu :
      Function.Injective
        (Submodule.mapQ (maximalIdeal R • (⊤ : Submodule R M))
          (maximalIdeal R • (⊤ : Submodule R N)) (u.restrictScalars R)
          (Submodule.smul_top_le_comap_smul_top (maximalIdeal R) (u.restrictScalars R)))) :
    Function.Injective u ∧ Module.Flat R (N ⧸ LinearMap.range u) :=
  ⟨Module.Flat.injective_of_injective_mapQ_maximalIdeal hS u hu,
    Module.Flat.flat_quotient_range_of_injective_mapQ_maximalIdeal hS u hu⟩
