/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ConstantSheafHom
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.Perfect.CompactObjectAnyModel
public import Preliminaries.MoreOnAlgebra.Perfect.Regular
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Module.Torsion.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.RightResolvingSubcategoryPlus
public import Preliminaries.DerivedCategories.PseudoCoherentNoetherianModels
public import Preliminaries.HomologicalAlgebra.AdicQuotientComplex
public import Preliminaries.SitesAndSheaves.DerivedTensorModuleSheaf.ChangeOfRings

/-!
# Complexes with cohomology killed by an ideal come from a quotient ring

Let `R` be a Noetherian ring, `J` an ideal and `N` a bounded object of `D(R)` with finitely
generated cohomology modules, killed by `J`.  Then `N` is the restriction of scalars of an object
of `D(R ⧸ J ^ n)` for some `n`.

## Main results

* `ModuleCat.exists_restrictScalars_iso_of_surjective`: a module killed by the kernel of a
  surjection `R ⟶ A` is an `A`-module.
* `DerivedCategory.exists_iso_restrictScalars_of_pow`: the object of `D(R ⧸ J ^ n)`.

## References

* [Nee92] A. Neeman, *The chromatic tower for D(R)*, Lemma 1.2.
-/

public section

universe w u

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

variable {R A : Type u} [CommRing R] [CommRing A] {φ : R →+* A} (hφ : Function.Surjective φ)

include hφ

/-- A module killed by the kernel of a surjective ring map `R ⟶ A` is an `A`-module. -/
theorem exists_restrictScalars_iso_of_surjective (M : ModuleCat.{u} R)
    (hM : Module.IsTorsionBySet R M (RingHom.ker φ)) :
    ∃ N : ModuleCat.{u} A, Nonempty ((restrictScalars φ).obj N ≅ M) := by
  let _ : Module (R ⧸ RingHom.ker φ) M := hM.module
  let e := RingHom.quotientKerEquivOfSurjective hφ
  let _ : Module A M := Module.compHom M e.symm.toRingHom
  have h (r : R) (x : M) : (φ r • x : M) = r • x := by
    change e.symm (φ r) • x = r • x
    have : e.symm (φ r) = Ideal.Quotient.mk _ r := e.symm_apply_eq.2 rfl
    rw [this]
    exact hM.mk_smul r x
  let l : (restrictScalars φ).obj (of A M) ≃ₗ[R] M :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ h r x }
  exact ⟨of A M, ⟨l.toModuleIso⟩⟩

end ModuleCat

namespace CochainComplex

variable {R : Type u} [CommRing R] (K : CochainComplex (ModuleCat.{u} R) ℤ)

/-- If `r` kills the cohomology of a complex of modules, then `r` times a cocycle is a
coboundary. -/
theorem exists_d_eq_smul_of_smul_homology_eq_zero (i : ℤ) (r : R)
    (hr : ∀ y : K.homology i, r • y = 0) (x : K.X i) (hx : K.d i (i + 1) x = 0) :
    ∃ y, K.d (i - 1) i y = r • x := by
  let T := K.sc' (i - 1) i (i + 1)
  let e : K.homology i ≅ T.moduleCatLeftHomologyData.H :=
    K.homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp) ≪≫ T.moduleCatHomologyIso
  let c : LinearMap.ker T.g.hom := ⟨x, hx⟩
  let y : T.moduleCatLeftHomologyData.H := (LinearMap.range T.moduleCatToCycles).mkQ c
  have hy : r • y = 0 := by
    have h := congrArg e.hom.hom (hr (e.inv.hom y))
    rw [map_smul, map_zero] at h
    have h' : e.hom.hom (e.inv.hom y) = y := e.toLinearEquiv.apply_symm_apply y
    rwa [h'] at h
  have hy' : (LinearMap.range T.moduleCatToCycles).mkQ (r • c) = 0 := hy
  obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).1 hy'
  exact ⟨z, congrArg Subtype.val hz⟩

end CochainComplex

namespace DerivedCategory

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- **Objects with cohomology killed by an ideal**: let `R` be Noetherian and let `N` be a bounded
object of `D(R)` with finitely generated cohomology modules, killed by the ideal `J`.  Then for some
`n` the object `N` is the restriction of scalars of an object of `D(A)`, for every surjective ring
map `R ⟶ A` with kernel `J ^ n`. -/
theorem exists_iso_restrictScalars_of_pow (N : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ)
    [N.IsGE a] [N.IsLE b] (hN : ∀ i, Module.Finite R ((homologyFunctor (ModuleCat.{u} R) i).obj N))
    (J : Ideal R)
    (hJ : ∀ i, ∀ r ∈ J, ∀ y : (homologyFunctor (ModuleCat.{u} R) i).obj N, r • y = 0) :
    ∃ n : ℕ, ∀ (A : Type u) [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)] (φ : R →+* A),
      Function.Surjective φ → RingHom.ker φ = J ^ n →
        ∃ K : DerivedCategory (ModuleCat.{u} A),
          Nonempty ((ModuleCat.restrictScalars φ).mapDerivedCategory.obj K ≅ N) := by
  obtain ⟨P, α, hP, hPb, hα⟩ :=
    (DCAG.PseudoCoherence.isPseudoCoherentIn_of_boundedAbove_finite_homology N
      ⟨b, fun i hi ↦ N.isZero_of_isLE b i hi⟩ hN).exists_finiteFree_representative_le b
      fun i hi ↦ N.isZero_of_isLE b i hi
  have hge : (Q.obj P).IsGE a := TStructure.t.isGE_of_iso (asIso α).symm a
  have : P.IsGE a := (isGE_Q_obj_iff P a).1 hge
  let T := P.truncGE a
  have hTfin (i : ℤ) : Module.Finite R (T.X i) := by
    have := (hP i).1
    have : Epi ((P.πTruncGE a).f i) := inferInstanceAs
      (Epi ((HomologicalComplex.πTruncGE P (ComplexShape.embeddingUpIntGE a)).f i))
    exact Module.Finite.of_surjective ((P.πTruncGE a).f i).hom
      ((ModuleCat.epi_iff_surjective _).1 this)
  let eT : Q.obj T ≅ N := (asIso (Q.map (P.πTruncGE a))).symm ≪≫ asIso α
  have hJT (i : ℤ) (r : R) (hr : r ∈ J) (y : T.homology i) : r • y = 0 := by
    let e : T.homology i ≅ (homologyFunctor (ModuleCat.{u} R) i).obj N :=
      ((homologyFunctorFactors (ModuleCat.{u} R) i).app T).symm ≪≫
        (homologyFunctor (ModuleCat.{u} R) i).mapIso eT
    apply e.toLinearEquiv.injective
    rw [map_smul, map_zero]
    exact hJ i r hr _
  obtain ⟨L, π, n, hπ, -, hL⟩ := T.exists_quasiIso_isTorsionBySet_pow J a b
    fun i r hr x hx ↦ T.exists_d_eq_smul_of_smul_homology_eq_zero i r (hJT i r hr) x hx
  refine ⟨n, fun A _ _ φ hφ hker ↦ ?_⟩
  have := ModuleCat.full_restrictScalars_of_surjective hφ
  obtain ⟨K, ⟨e⟩⟩ := CochainComplex.exists_iso_mapHomologicalComplex_of_forall_essImage
    (ModuleCat.restrictScalars φ) L fun i ↦
      ModuleCat.exists_restrictScalars_iso_of_surjective hφ (L.X i) (by rw [hker]; exact hL i)
  exact ⟨Q.obj K, ⟨(ModuleCat.restrictScalars φ).mapDerivedCategoryFactors.app K ≪≫ Q.mapIso e ≪≫
    (asIso (Q.map π)).symm ≪≫ eT⟩⟩

end DerivedCategory
