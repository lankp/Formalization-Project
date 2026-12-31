/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/SpreadingOut/ResidueFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

public import Preliminaries.CommutativeAlgebra.Flat.InjectiveModMaximalIdeal
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Residue fibres of a directed system

Let `(A_λ → B_λ, N_λ)` be a directed system of local homomorphisms of local rings and `B_λ`-modules,
with colimit `(R → S, M)`, such that `B_μ` is a localization of `B_λ ⊗_{A_λ} A_μ` at a prime and
`N_μ = N_λ ⊗_{B_λ} B_μ` for `λ ≤ μ`. Let `𝔪` be the maximal ideal of `R` and `𝔪_λ` its inverse image
in `A_λ`.

## Main results

* `SpreadingOut.mem_smul_top_of_leg_mem_smul_top`: `N_λ / 𝔪_λ N_λ → M / 𝔪 M` is injective.
* `SpreadingOut.flat_map_of_isLocalization_pushout`: if `A_λ → A_μ` is flat, so is `B_λ → B_μ`.
* `SpreadingOut.injective_of_isBaseChange_of_faithfullyFlat`: a base change along a faithfully flat
  algebra is injective.
* `SpreadingOut.comap_maximalIdeal_of_isLocalHom`: the contraction of the maximal ideal along a
  local homomorphism is the maximal ideal.
-/

@[expose] public section

universe u

open CategoryTheory Limits IsLocalRing
open scoped TensorProduct
open DCAG.SpreadingOut.QuotientSystem

namespace SpreadingOut

/-! ### Injectivity of a base change -/

/-- A base change along a faithfully flat algebra is injective. -/
lemma injective_of_isBaseChange_of_faithfullyFlat
    {C C' P Q : Type*} [CommRing C] [CommRing C'] [Algebra C C'] [Module.FaithfullyFlat C C']
    [AddCommGroup P] [Module C P] [AddCommGroup Q] [Module C Q] [Module C' Q]
    [IsScalarTower C C' Q] {f : P →ₗ[C] Q} (h : IsBaseChange C' f) :
    Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  refine (Module.FaithfullyFlat.one_tmul_eq_zero_iff C P (A := C') p).1 (h.equiv.injective ?_)
  rwa [map_zero, h.equiv_tmul, one_smul]

/-! ### Flatness of the transition maps -/

/-- Let `φ : A ⟶ B` be a map of systems of commutative rings in which every `B l` is a
localization at a prime of the pushout of `B k ← A k → A l`. If the transition map `A k → A l` is
flat, then so is `B k → B l`. -/
lemma flat_map_of_isLocalization_pushout
    {Λ : Type u} [Preorder Λ] {A B : Λ ⥤ CommRingCat.{u}} (φ : A ⟶ B)
    (hBloc : ∀ ⦃i j : Λ⦄ (h : i ⟶ j),
      letI := (pushout.desc (B.map h) (φ.app j) (φ.naturality h).symm).hom.toAlgebra
      ∃ (q : Ideal ↑(pushout (φ.app i) (A.map h))) (_ : q.IsPrime),
        IsLocalization q.primeCompl ↑(B.obj j))
    ⦃k l : Λ⦄ (h : k ⟶ l)
    (hflat : letI : Algebra ↑(A.obj k) ↑(A.obj l) := (A.map h).hom.toAlgebra
      Module.Flat ↑(A.obj k) ↑(A.obj l)) :
    letI : Algebra ↑(B.obj k) ↑(B.obj l) := (B.map h).hom.toAlgebra
    Module.Flat ↑(B.obj k) ↑(B.obj l) := by
  let algAkBk : Algebra ↑(A.obj k) ↑(B.obj k) := (φ.app k).hom.toAlgebra
  let algAkAl : Algebra ↑(A.obj k) ↑(A.obj l) := (A.map h).hom.toAlgebra
  let algBkBl : Algebra ↑(B.obj k) ↑(B.obj l) := (B.map h).hom.toAlgebra
  let algAlBl : Algebra ↑(A.obj l) ↑(B.obj l) := (φ.app l).hom.toAlgebra
  let algAkBl : Algebra ↑(A.obj k) ↑(B.obj l) := ((B.map h).hom.comp (φ.app k).hom).toAlgebra
  have towBk : IsScalarTower ↑(A.obj k) ↑(B.obj k) ↑(B.obj l) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have towAl : IsScalarTower ↑(A.obj k) ↑(A.obj l) ↑(B.obj l) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (phi_map φ h x).symm
  let algTensor : Algebra (↑(B.obj k) ⊗[↑(A.obj k)] ↑(A.obj l)) ↑(B.obj l) :=
    (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom ↑(A.obj k) ↑(B.obj k) ↑(B.obj l))
      (IsScalarTower.toAlgHom ↑(A.obj k) ↑(A.obj l) ↑(B.obj l))).toRingHom.toAlgebra
  obtain ⟨T, hT⟩ := CommRingCat.exists_isLocalization_tensorProduct_of_pushout
    (Ri := ↑(A.obj k)) (Si := ↑(B.obj k)) (Rj := ↑(A.obj l)) (Sj := ↑(B.obj l))
    (fun _ ↦ rfl) (φ.naturality h).symm (hBloc h)
  have := hT
  have := hflat
  have h1 : Module.Flat ↑(B.obj k) (↑(B.obj k) ⊗[↑(A.obj k)] ↑(A.obj l)) :=
    Module.Flat.baseChange ↑(A.obj k) ↑(B.obj k) ↑(A.obj l)
  have h2 : Module.Flat (↑(B.obj k) ⊗[↑(A.obj k)] ↑(A.obj l)) ↑(B.obj l) :=
    IsLocalization.flat _ T
  have tow2 : IsScalarTower ↑(B.obj k) (↑(B.obj k) ⊗[↑(A.obj k)] ↑(A.obj l)) ↑(B.obj l) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      (Algebra.TensorProduct.productMap_left_apply
        (IsScalarTower.toAlgHom ↑(A.obj k) ↑(B.obj k) ↑(B.obj l))
        (IsScalarTower.toAlgHom ↑(A.obj k) ↑(A.obj l) ↑(B.obj l)) x).symm
  exact Module.Flat.trans ↑(B.obj k) (↑(B.obj k) ⊗[↑(A.obj k)] ↑(A.obj l)) ↑(B.obj l)

/-! ### The residue fibre injects -/

/-- The contraction of the maximal ideal along a local homomorphism is the maximal ideal. -/
@[ega "0 1.0.7" "local implies φ⁻¹(n)=m"]
lemma comap_maximalIdeal_of_isLocalHom {A₀ R₀ : Type*} [CommRing A₀] [CommRing R₀]
    [IsLocalRing A₀] [IsLocalRing R₀] (f : A₀ →+* R₀) [IsLocalHom f] :
    (maximalIdeal R₀).comap f = maximalIdeal A₀ := by
  ext x
  simp only [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
  exact ⟨fun h hu ↦ h (hu.map f), fun h hu ↦ h (IsLocalHom.map_nonunit x hu)⟩

/-- If `A_i → R` is a local homomorphism, then the inverse image of the maximal ideal of `R` in
`A_i` is maximal. -/
private lemma isMaximal_idealA_maximalIdeal {R : Type u} [CommRing R] [IsLocalRing R]
    {Λ : Type u} [Preorder Λ] {A : Λ ⥤ CommRingCat.{u}}
    (ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R)) (i : Λ) [IsLocalRing ↑(A.obj i)]
    [IsLocalHom (ρ.app i).hom] : (idealA ρ (maximalIdeal R) i).IsMaximal := by
  have : IsLocalRing ↑(((Functor.const Λ).obj (CommRingCat.of R)).obj i) :=
    inferInstanceAs (IsLocalRing R)
  rw [show idealA ρ (maximalIdeal R) i = maximalIdeal ↑(A.obj i) from
    comap_maximalIdeal_of_isLocalHom (ρ.app i).hom]
  exact maximalIdeal.isMaximal _

/-- In the situation of `mem_smul_top_of_leg_mem_smul_top`, the maps `B i/𝔪_i B i → B j/𝔪_j B j`
are faithfully flat. -/
private lemma faithfullyFlat_qmapB_maximalIdeal
    {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R]
    {Λ : Type u} [Preorder Λ]
    {A B : Λ ⥤ CommRingCat.{u}} (φ : A ⟶ B)
    (ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R))
    (σ : B ⟶ (Functor.const Λ).obj (CommRingCat.of S))
    (hAlocal : ∀ i, IsLocalRing ↑(A.obj i)) (hBlocal : ∀ i, IsLocalRing ↑(B.obj i))
    (hφlocal : ∀ i, IsLocalHom (φ.app i).hom)
    (hρlocal : ∀ i, IsLocalHom (ρ.app i).hom)
    (hσlocal : ∀ i, IsLocalHom (σ.app i).hom)
    (hBloc : ∀ ⦃i j : Λ⦄ (h : i ⟶ j),
      letI := (pushout.desc (B.map h) (φ.app j) (φ.naturality h).symm).hom.toAlgebra
      ∃ (p : Ideal ↑(pushout (φ.app i) (A.map h))) (_ : p.IsPrime),
        IsLocalization p.primeCompl ↑(B.obj j))
    ⦃i j : Λ⦄ (h : i ⟶ j) :
    letI := (qmapB φ ρ (maximalIdeal R) h).toAlgebra
    Module.FaithfullyFlat (↑(B.obj i) ⧸ idealB φ ρ (maximalIdeal R) i)
      (↑(B.obj j) ⧸ idealB φ ρ (maximalIdeal R) j) := by
  have hI : maximalIdeal R ≠ ⊤ := (maximalIdeal.isMaximal R).ne_top
  have := hAlocal i; have := hAlocal j; have := hBlocal i; have := hBlocal j
  have := hφlocal i; have := hφlocal j; have := hρlocal i
  have hCloc (i : Λ) : IsLocalRing (↑(B.obj i) ⧸ idealB φ ρ (maximalIdeal R) i) :=
    hBlocalQ φ ρ (maximalIdeal R) hI hAlocal hBlocal hφlocal i
  have hCi := hCloc i
  have hCj := hCloc j
  have hne := idealB_ne_top φ ρ (maximalIdeal R) hI hAlocal hBlocal hφlocal
  have hBmap : IsLocalHom (B.map h).hom :=
    CategoryTheory.isLocalHom_map_of_isLocalHom_app σ hσlocal h
  have hqloc : IsLocalHom (qmapB φ ρ (maximalIdeal R) h) :=
    isLocalHom_quotientMap (B.map h).hom _ (hne i) (hne j)
      (idealB_le_comap φ ρ (maximalIdeal R) h)
  let algK : Algebra (↑(A.obj i) ⧸ idealA ρ (maximalIdeal R) i)
      (↑(A.obj j) ⧸ idealA ρ (maximalIdeal R) j) :=
    ((funA ρ (maximalIdeal R)).map h).hom.toAlgebra
  have hfieldflat : Module.Flat (↑(A.obj i) ⧸ idealA ρ (maximalIdeal R) i)
      (↑(A.obj j) ⧸ idealA ρ (maximalIdeal R) j) := by
    have := isMaximal_idealA_maximalIdeal ρ i
    let := Ideal.Quotient.field (idealA ρ (maximalIdeal R) i)
    exact Module.Flat.of_free
  have hflat := flat_map_of_isLocalization_pushout
    (funPhi φ ρ (maximalIdeal R))
    (isLocalization_funB_map φ ρ (maximalIdeal R) hI hAlocal hBlocal hφlocal hBloc) h hfieldflat
  let := (qmapB φ ρ (maximalIdeal R) h).toAlgebra
  have : Module.Flat (↑(B.obj i) ⧸ idealB φ ρ (maximalIdeal R) i)
      (↑(B.obj j) ⧸ idealB φ ρ (maximalIdeal R) j) := hflat
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

/-- In the situation of `mem_smul_top_of_leg_mem_smul_top`, the maps `N i/𝔪_i N i → N j/𝔪_j N j`
are injective. -/
private lemma injective_funN_map_maximalIdeal
    {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R]
    {Λ : Type u} [Preorder Λ]
    {A B : Λ ⥤ CommRingCat.{u}} {N : Λ ⥤ AddCommGrpCat.{u}} (φ : A ⟶ B)
    (ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R))
    (σ : B ⟶ (Functor.const Λ).obj (CommRingCat.of S))
    (mod : ∀ i, Module ↑(B.obj i) ↑(N.obj i))
    (hsmul : ∀ ⦃i j : Λ⦄ (h : i ⟶ j) (b : ↑(B.obj i)) (m : ↑(N.obj i)),
      N.map h (b • m) = B.map h b • N.map h m)
    (hAlocal : ∀ i, IsLocalRing ↑(A.obj i)) (hBlocal : ∀ i, IsLocalRing ↑(B.obj i))
    (hφlocal : ∀ i, IsLocalHom (φ.app i).hom)
    (hρlocal : ∀ i, IsLocalHom (ρ.app i).hom)
    (hσlocal : ∀ i, IsLocalHom (σ.app i).hom)
    (hBloc : ∀ ⦃i j : Λ⦄ (h : i ⟶ j),
      letI := (pushout.desc (B.map h) (φ.app j) (φ.naturality h).symm).hom.toAlgebra
      ∃ (p : Ideal ↑(pushout (φ.app i) (A.map h))) (_ : p.IsPrime),
        IsLocalization p.primeCompl ↑(B.obj j))
    (hNbc : ∀ ⦃i j : Λ⦄ (h : i ⟶ j),
      letI : Algebra ↑(B.obj i) ↑(B.obj j) := (B.map h).hom.toAlgebra
      letI : Module ↑(B.obj i) ↑(N.obj j) := Module.compHom _ (B.map h).hom
      letI : IsScalarTower ↑(B.obj i) ↑(B.obj j) ↑(N.obj j) :=
        .of_algebraMap_smul fun _ _ ↦ rfl
      IsBaseChange ↑(B.obj j)
        (⟨(N.map h).hom.toAddHom, hsmul h⟩ : ↑(N.obj i) →ₗ[↑(B.obj i)] ↑(N.obj j)))
    ⦃i j : Λ⦄ (h : i ⟶ j) :
    Function.Injective ((funN φ ρ (maximalIdeal R) mod hsmul).map h) := by
  let := (qmapB φ ρ (maximalIdeal R) h).toAlgebra
  have := faithfullyFlat_qmapB_maximalIdeal φ ρ σ hAlocal hBlocal hφlocal hρlocal hσlocal hBloc h
  let modBN : Module
      (↑(B.obj i) ⧸ idealB φ ρ (maximalIdeal R) i)
      (↑(N.obj j) ⧸ (idealB φ ρ (maximalIdeal R) j)
        • (⊤ : Submodule ↑(B.obj j) ↑(N.obj j))) :=
    Module.compHom _ (qmapB φ ρ (maximalIdeal R) h)
  let towBB := tower_of_algebraMap_smul
    (R₀ := ↑(B.obj i) ⧸ idealB φ ρ (maximalIdeal R) i)
    (S₀ := ↑(B.obj j) ⧸ idealB φ ρ (maximalIdeal R) j)
    (M₀ := ↑(N.obj j) ⧸ (idealB φ ρ (maximalIdeal R) j)
      • (⊤ : Submodule ↑(B.obj j) ↑(N.obj j))) (fun _ _ ↦ rfl)
  exact injective_of_isBaseChange_of_faithfullyFlat
    (isBaseChange_funN_map φ ρ (maximalIdeal R) mod hsmul hNbc h)

/-- Let `(A λ → B λ, N λ)` be a directed system of local homomorphisms of local rings and modules
with colimits `R → S` and `M`, in which every `B μ` is a localization at a prime of
`B λ ⊗_{A λ} A μ` and every `N μ` is the base change of `N λ`, and all of whose structure maps
`ρ_λ : A λ → R` and `σ_λ : B λ → S` are local; let `𝔪` be the maximal ideal of `R`. If the image
of `x ∈ N λ` in `M` lies in `𝔪 M`, then `x` already lies in `𝔪_λ N λ`, where `𝔪_λ = ρ_λ^{-1}(𝔪)`.
Equivalently, `N λ/𝔪_λ N λ → M/𝔪M` is injective. -/
theorem mem_smul_top_of_leg_mem_smul_top
    {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R]
    [AddCommGroup M] [Module S M]
    {Λ : Type u} [Preorder Λ] [Nonempty Λ] [IsDirected Λ (· ≤ ·)]
    {A B : Λ ⥤ CommRingCat.{u}} {N : Λ ⥤ AddCommGrpCat.{u}} (φ : A ⟶ B)
    (ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R))
    (σ : B ⟶ (Functor.const Λ).obj (CommRingCat.of S))
    (ν : N ⟶ (Functor.const Λ).obj (AddCommGrpCat.of M))
    (mod : ∀ i, Module ↑(B.obj i) ↑(N.obj i))
    (hsmul : ∀ ⦃i j : Λ⦄ (h : i ⟶ j) (b : ↑(B.obj i)) (m : ↑(N.obj i)),
      N.map h (b • m) = B.map h b • N.map h m)
    (hφ : ∀ i, φ.app i ≫ σ.app i = ρ.app i ≫ CommRingCat.ofHom (algebraMap R S))
    (hν : ∀ (i : Λ) (b : ↑(B.obj i)) (m : ↑(N.obj i)),
      (ν.app i (b • m) : M) = HSMul.hSMul (α := S) (β := M) (σ.app i b) (ν.app i m))
    (hR : IsColimit (Cocone.mk (CommRingCat.of R) ρ))
    (hS : IsColimit (Cocone.mk (CommRingCat.of S) σ))
    (hM : IsColimit (Cocone.mk (AddCommGrpCat.of M) ν))
    (hAlocal : ∀ i, IsLocalRing ↑(A.obj i)) (hBlocal : ∀ i, IsLocalRing ↑(B.obj i))
    (hφlocal : ∀ i, IsLocalHom (φ.app i).hom)
    (hρlocal : ∀ i, IsLocalHom (ρ.app i).hom)
    (hσlocal : ∀ i, IsLocalHom (σ.app i).hom)
    (hBloc : ∀ ⦃i j : Λ⦄ (h : i ⟶ j),
      letI := (pushout.desc (B.map h) (φ.app j) (φ.naturality h).symm).hom.toAlgebra
      ∃ (p : Ideal ↑(pushout (φ.app i) (A.map h))) (_ : p.IsPrime),
        IsLocalization p.primeCompl ↑(B.obj j))
    (hNbc : ∀ ⦃i j : Λ⦄ (h : i ⟶ j),
      letI : Algebra ↑(B.obj i) ↑(B.obj j) := (B.map h).hom.toAlgebra
      letI : Module ↑(B.obj i) ↑(N.obj j) := Module.compHom _ (B.map h).hom
      letI : IsScalarTower ↑(B.obj i) ↑(B.obj j) ↑(N.obj j) :=
        .of_algebraMap_smul fun _ _ ↦ rfl
      IsBaseChange ↑(B.obj j)
        (⟨(N.map h).hom.toAddHom, hsmul h⟩ : ↑(N.obj i) →ₗ[↑(B.obj i)] ↑(N.obj j)))
    (k : Λ) (x : ↑(N.obj k))
    (hx : (ν.app k x : M) ∈ ((maximalIdeal R).map (algebraMap R S)) • (⊤ : Submodule S M)) :
    x ∈ (((maximalIdeal R).comap (ρ.app k).hom).map (φ.app k).hom)
      • (⊤ : Submodule ↑(B.obj k) ↑(N.obj k)) := by
  have : IsFiltered Λ := inferInstance
  let modQinst := modQ φ ρ (maximalIdeal R) mod hsmul
  have hcol := legNIsColimit φ ρ σ ν (maximalIdeal R) mod hsmul hφ hν hR hS hM
  have hzero : (legN φ ρ σ ν (maximalIdeal R) mod hsmul hφ hν).app k (Submodule.Quotient.mk x) =
      (legN φ ρ σ ν (maximalIdeal R) mod hsmul hφ hν).app k 0 := by
    rw [map_zero, legN_app_mk]
    exact (Submodule.Quotient.mk_eq_zero _).2 hx
  obtain ⟨q, f, g, hfg⟩ := (IsColimit.eq_iff (funN φ ρ (maximalIdeal R) mod hsmul) hcol).1 hzero
  exact (Submodule.Quotient.mk_eq_zero _).1 (injective_funN_map_maximalIdeal φ ρ σ mod hsmul hAlocal
    hBlocal hφlocal hρlocal hσlocal hBloc hNbc f (hfg.trans ((map_zero _).trans (map_zero _).symm)))

end SpreadingOut
