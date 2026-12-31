/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/LocalCriterionEssFP.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import Preliminaries.CommutativeAlgebra.Flat.ULift
public import Preliminaries.CommutativeAlgebra.SpreadingOut.QuotientSystem

/-!
# The local criterion for flatness for maps essentially of finite presentation

## Main results

* `Module.Flat.of_rTensor_injective_of_flat_quotient_of_essFinitePresentation`: let `R → S` be a
  local homomorphism of local rings, essentially of finite presentation, let `I ≠ R` be an ideal and
  let `M` be an `S`-module of finite presentation. If `I ⊗_R M → M` is injective, that is
  `Tor_1^R(R/I, M) = 0`, and `M/IM` is flat over `R/I`, then `M` is flat over `R`.

## Implementation notes

The data are a filtered colimit of data over Noetherian local rings, which needs `R`, `S` and `M` in
one universe. The general case follows by `ULift`.

## References

* [Stacks Project, Tag 0471](https://stacks.math.columbia.edu/tag/0471)
-/

@[expose] public section

universe u v w x y

open CategoryTheory Limits
open scoped TensorProduct

namespace DCAG.Flatness.EssFPLocalCriterion

/-- If every component `A i → R` of a cone `ρ` from a diagram `A` of commutative rings is a local
homomorphism, then so is every transition map `A i → A j`. -/
lemma _root_.CategoryTheory.isLocalHom_map_of_isLocalHom_app {Λ : Type u} [Preorder Λ]
    {A : Λ ⥤ CommRingCat.{u}} {R : Type u} [CommRing R]
    (ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R)) (hρ : ∀ i, IsLocalHom (ρ.app i).hom)
    ⦃i j : Λ⦄ (h : i ⟶ j) : IsLocalHom (A.map h).hom := by
  have hnat : A.map h ≫ ρ.app j = ρ.app i := by simp
  refine ⟨fun a ha ↦ ?_⟩
  have h2 : (ρ.app j).hom ((A.map h).hom a) = (ρ.app i).hom a := by
    rw [← hnat]; rfl
  exact (hρ i).map_nonunit a (h2 ▸ ha.map (ρ.app j).hom)

/-- The local criterion for flatness for a local map `R → S` essentially of finite presentation and
an `S`-module `M` of finite presentation, with `R`, `S` and `M` in a single universe. See also
[SGA, 3 VIB 12.7]. -/
private theorem flat_of_rTensor_injective_of_flat_quotient_of_univ_eq {R S M : Type u}
    [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Module.FinitePresentation S M]
    (hS : (algebraMap R S).EssentiallyOfFinitePresentation) (I : Ideal R) (hI : I ≠ ⊤)
    (hTor : Function.Injective (I.subtype.rTensor M))
    (hflat : Module.Flat (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M)))) :
    Module.Flat R M := by
  obtain ⟨Λ, _, _, _, A, B, φ, N, mod, hsmul, ρ, σ, ν, hRc, hSc, hMc,
      hφ, hν, hAlocal, hBlocal, hφlocal, hρlocal, hAft, hφft, hNfin, hBloc, hNbc⟩ :=
    RingHom.EssentiallyOfFinitePresentation.exists_isColimit_essFiniteType_module (M := M) hS
  have hQflat := Module.Flat.exists_ge_flat_quotient_of_isColimit mod hsmul hRc hSc hMc hφ hν
    hAlocal hBlocal hφlocal
    (fun _ _ h ↦ CategoryTheory.isLocalHom_map_of_isLocalHom_app ρ hρlocal h) hAft hφft hNfin hBloc
    hNbc I hI hflat
  have hTor' {n : ℕ} (p : Fin n → I) (u : Fin n → M)
      (h : ∑ k, HSMul.hSMul (α := R) (β := M) (p k : R) (u k) = 0) :
      ∑ k, p k ⊗ₜ[R] u k = (0 : I ⊗[R] M) :=
    hTor ((TensorProduct.lid R M).injective (by simpa [map_sum] using h))
  let modA (k : Λ) : Module (A.obj k) (N.obj k) := Module.compHom _ (φ.app k).hom
  refine Module.Flat.of_isColimit_of_forall_exists_ge_flat modA (fun k l h x m ↦ ?_) hRc hMc
    (fun k x m ↦ (hν k (φ.app k x) m).trans ?_)
    (Module.Flat.exists_ge_flat_of_isColimit_of_rTensor_subtype_injective mod hsmul hRc hMc hφ hν
      hAlocal hBlocal hφlocal hAft hφft hNfin hBloc hNbc I hI hTor' hQflat)
  · refine (hsmul h (φ.app k x) m).trans (congrArg (fun b : B.obj l ↦ b • N.map h m) ?_)
    simp
  · have h : (σ.app k (φ.app k x) : S) = algebraMap R S (ρ.app k x) := by
      simpa using ConcreteCategory.congr_hom (hφ k) x
    rw [h, algebraMap_smul]

/-- Let `R → S` be a local homomorphism of local rings, essentially of finite presentation, let
`I ≠ R` be an ideal and let `M` be an `S`-module of finite presentation. If `I ⊗_R M → R ⊗_R M` is
injective, that is `Tor₁^R(R/I, M) = 0`, and `M/IM` is flat over `R/I`, then `M` is flat over `R`.
See also [SGA, 1 IV 5.6], [EGA, IV 11.3.12]. -/
@[stacks 0471]
theorem _root_.Module.Flat.of_rTensor_injective_of_flat_quotient_of_essFinitePresentation
    {R : Type u} (S : Type v) (M : Type w) [CommRing R] [CommRing S] [IsLocalRing R]
    [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] [AddCommGroup M] [Module R M]
    [Module S M] [IsScalarTower R S M] [Module.FinitePresentation S M]
    (hS : (algebraMap R S).EssentiallyOfFinitePresentation) (I : Ideal R) (hI : I ≠ ⊤)
    (hTor : Function.Injective (I.subtype.rTensor M))
    (hflat : Module.Flat (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M)))) :
    Module.Flat R M := by
  let R' := ULift.{max v w} R
  let S' := ULift.{max u w} S
  let M' := ULift.{max u v} M
  let : Algebra R' S' := ULift.algebra' R S'
  have : IsLocalRing R' := .ulift R
  have : IsLocalRing S' := .ulift S
  have : IsLocalHom (algebraMap R' S') := IsLocalRing.isLocalHom_algebraMap_ulift
  have : Module.FinitePresentation S' M' := .ulift S M
  have hI' : I.map (algebraMap R R') ≠ ⊤ := fun h ↦ hI <| by
    rw [← Ideal.comap_map_of_bijective (algebraMap R R') (ULift.ringEquiv : R' ≃+* R).symm.bijective
      (I := I), h, Ideal.comap_top]
  have : Module.Flat R' M' :=
    flat_of_rTensor_injective_of_flat_quotient_of_univ_eq (S := S') hS.ulift
      (I.map (algebraMap R R')) hI' (I.rTensor_subtype_map_ulift_injective hTor)
      (Module.Flat.ulift_quotient_smul_top I)
  have : Module.Flat R R' := .of_linearEquiv ULift.moduleEquiv
  have : Module.Flat R M' := .trans R R' M'
  exact .of_linearEquiv (ULift.moduleEquiv : M' ≃ₗ[R] M).symm

end DCAG.Flatness.EssFPLocalCriterion
