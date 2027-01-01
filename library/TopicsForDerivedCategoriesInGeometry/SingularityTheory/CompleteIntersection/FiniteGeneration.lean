/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.DirectSum.FiniteOfCommute
public import Preliminaries.CommutativeAlgebra.KrullDimension.FiniteTypeNeTop
public import Preliminaries.CommutativeAlgebra.Regular.ConormalModule
public import Preliminaries.DerivedCategories.Modules.RestrictScalarsExt
public import Preliminaries.MoreOnAlgebra.Perfect.FiniteTotalHom
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.HypersurfaceExactSequence
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.OperatorRestriction

/-!
# Finite generation of Ext over a complete intersection

Let `k` be a field, `B` a regular `k`-algebra of finite type, `f₁, …, f_c` a regular sequence and
`R = B / (f₁, …, f_c)`.  This file proves [Lan26l, Theorem 4.7]: there are classes
$\chi_1, …, \chi_c$ in $\operatorname{Ext}^2_{R \otimes_k R}(R, R)$ such that for all complexes `M`,
`N` of `R`-modules with bounded and finite cohomology the graded module
$\bigoplus_n \operatorname{Ext}^n_R(M, N)$ is finitely generated over `R[t₁, …, t_c]`, where `t_i`
acts by $\chi_i$.

## Main results

* `DCAG.CompleteIntersection.exists_finset_span_ext_eq_top`: the Ext groups over a complete
  intersection are finitely generated over the polynomial ring in the cohomology operators (Theorem
  4.7).
* `DCAG.CompleteIntersection.exists_finite_mvPolynomial_ext`: its ungraded form.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Theorem 4.7.
-/

@[expose] public section

open CategoryTheory MvPolynomial RingTheory.Sequence

open DerivedCategory (derivedCategoryBBounded_restrictScalars exists_forall_lt_subsingleton_ext
  restrictExt restrictExt_apply)

open Algebra.Extension (apply_mem_ker conormalBasis conormalBasis_coord_conormalClass conormalClass
  conormalClass_eq ofSurjectiveHom_toAlgHom_apply span_conormalClass)

open scoped TensorProduct nonZeroDivisors

universe u

noncomputable section

namespace DCAG.CompleteIntersection

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

-- the linear structure over a ring `S` with an algebra `S → R`, below the one over `R`
attribute [local instance low] ModuleCat.Algebra.instLinear

/-! ### The operators and restriction of scalars -/

section Restriction

variable {k S R : Type u} [CommRing k] [CommRing S] [CommRing R] [Algebra k S] [Algebra k R]
  [Algebra S R] [IsScalarTower k S R] {P : Algebra.Extension.{u} k S}
  {P' : Algebra.Extension.{u} k R} [Module.Projective k P.Ring] [Module.Projective k P'.Ring]
  [Module.Projective k S] [Module.Projective k R] (g : P.Hom P') (ν' : P.Cotangent →ₗ[S] S)
  (ν : P'.Cotangent →ₗ[R] R)
  (h : ∀ c : P.Cotangent, ν (Algebra.Extension.Cotangent.map g c) = algebraMap S R (ν' c))
  (M N : DerivedCategory (ModuleCat.{u} R))

/-- The diagram chase in the proof of `restrictExt_diagonalExtSMul`. -/
private lemma restrictExt_diagonalExtSMul_diagram {𝒟 : Type*} [Category* 𝒟] {A B C E F G H I : 𝒟}
    (x : A ⟶ B) (y : B ⟶ C) (z : C ⟶ E) (c : E ⟶ F) (c₂ : B ⟶ G) (y' : G ⟶ H) (c' : C ⟶ H)
    (cn : H ⟶ I) (s : I ⟶ F) (x' : A ⟶ G) (w : G ⟶ I) (w₁ : x ≫ c₂ = x') (w₂ : y ≫ c' = c₂ ≫ y')
    (w₃ : z ≫ c = c' ≫ cn ≫ s) (w₄ : w = y' ≫ cn) : (x ≫ y ≫ z) ≫ c = x' ≫ w ≫ s := by
  simp only [Category.assoc, w₃, reassoc_of% w₂, ← w₁, w₄]

include g h in
/-- Restriction of scalars $\operatorname{Ext}^n_R(M, N) \to \operatorname{Ext}^n_S(M, N)$ is
compatible with the operators of linear maps `ν'` and `ν` with `ν ∘ ι = q ∘ ν'`. -/
lemma restrictExt_diagonalExtSMul (n : ℤ) (u : M ⟶ N⟦n⟧) :
    restrictExt S M N (n + 2) (diagonalExtSMul M N n (conormalExtClass P' ν) u) =
      diagonalExtSMul _ _ n (conormalExtClass P ν') (restrictExt S M N n u) := by
  let D := (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory
  let χ := diagonalExtOperator (conormalExtClass P' ν) M
  have h₁ : D.map χ ≫ (D.commShiftIso (2 : ℤ)).hom.app M =
      diagonalExtOperator (conormalExtClass P ν') (D.obj M) :=
    map_diagonalExtOperator_conormalExtClass g ν' ν h M
  have h₂ : D.map (u⟦(2 : ℤ)⟧') ≫ (D.commShiftIso (2 : ℤ)).hom.app (N⟦n⟧) =
      (D.commShiftIso (2 : ℤ)).hom.app M ≫ (D.map u)⟦(2 : ℤ)⟧' :=
    (D.commShiftIso (2 : ℤ)).hom.naturality u
  have h₃ := D.map_shiftFunctorAdd'_inv_app_comp_commShiftIso_hom_app n 2 (n + 2) rfl N
  have h₄ : (D.map u ≫ (D.commShiftIso n).hom.app N)⟦(2 : ℤ)⟧' =
      (D.map u)⟦(2 : ℤ)⟧' ≫ ((D.commShiftIso n).hom.app N)⟦(2 : ℤ)⟧' := Functor.map_comp _ _ _
  have h₅ : D.map (diagonalExtSMul M N n (conormalExtClass P' ν) u) = D.map χ ≫
      D.map (u⟦(2 : ℤ)⟧') ≫ D.map ((shiftFunctorAdd' _ n 2 (n + 2) rfl).inv.app N) :=
    (D.map_comp _ _).trans (congrArg (_ ≫ ·) (D.map_comp _ _))
  exact (congrArg (· ≫ (D.commShiftIso (n + 2)).hom.app N) h₅).trans
    (restrictExt_diagonalExtSMul_diagram _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄)

end Restriction

/-! ### The action of a subring of scalars -/

/-- For an `S`-algebra `R`, the actions of `S` and `R` on the morphisms of `D(R)` are compatible. -/
instance instIsScalarTowerHomDerivedCategory (S : Type u) {R : Type u} [CommRing S] [CommRing R]
    [Algebra S R] (M N : DerivedCategory (ModuleCat.{u} R)) : IsScalarTower S R (M ⟶ N) :=
  ⟨fun s r u ↦ (congrArg (· • u) (Algebra.smul_def s r)).trans
    ((mul_smul _ _ _).trans (DerivedCategory.smul_eq_algebraMap_smul s (r • u)).symm)⟩

/-- For an `S`-algebra `R`, the actions of `S` and `R` on the total Ext module are compatible. -/
instance instIsScalarTowerDirectSumHom (S : Type u) {R : Type u} [CommRing S] [CommRing R]
    [Algebra S R]
    (M N : DerivedCategory (ModuleCat.{u} R)) :
    IsScalarTower S R (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)) :=
  DFinsupp.isScalarTower

/-! ### Finite generation along a homomorphism `S → R` -/

section Step

variable {k S R : Type u} [CommRing k] [CommRing S] [CommRing R] [Algebra k S] [Algebra k R]
  [Algebra S R] [IsScalarTower k S R] {P₀ : Algebra.Extension.{u} k S}
  {P : Algebra.Extension.{u} k R} [Module.Projective k P₀.Ring] [Module.Projective k P.Ring]
  [Module.Projective k S] [Module.Projective k R] (g : P₀.Hom P)
  {n : ℕ} (ν' : Fin n → P₀.Cotangent →ₗ[S] S) (ν : Fin (n + 1) → P.Cotangent →ₗ[R] R)
  (M N : DerivedCategory (ModuleCat.{u} R))

variable {ν' ν} in
/-- If `ν ∘ ι = q ∘ ν'` for the map `ι` of conormal modules, restriction of scalars
$\operatorname{Ext}_R(M, N) \to \operatorname{Ext}_S(M, N)$ intertwines the operators of `ν` and
`ν'`. -/
private lemma lmap_restrictExt_diagonalExtEnd {i : Fin n}
    (h : ∀ c, ν (Fin.castSucc i) (Algebra.Extension.Cotangent.map g c) = algebraMap S R (ν' i c))
    (v : DirectSum ℤ fun m ↦ (M ⟶ N⟦m⟧)) :
    DirectSum.lmap (restrictExt S M N)
        ((diagonalExtEnd M N (conormalExtClass P (ν (Fin.castSucc i)))).restrictScalars S v) =
      diagonalExtEnd ((ModuleCat.restrictScalars (algebraMap S R)).mapDerivedCategory.obj M)
        ((ModuleCat.restrictScalars (algebraMap S R)).mapDerivedCategory.obj N)
        (conormalExtClass P₀ (ν' i)) (DirectSum.lmap (restrictExt S M N) v) := by
  let D := (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory
  induction v using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | of m x =>
    have h₁ : (diagonalExtEnd M N (conormalExtClass P (ν (Fin.castSucc i)))).restrictScalars S
        (DirectSum.of (fun m ↦ (M ⟶ N⟦m⟧)) m x) = DirectSum.of (fun m ↦ (M ⟶ N⟦m⟧)) (m + 2)
          (diagonalExtSMul M N m (conormalExtClass P (ν (Fin.castSucc i))) x) :=
      diagonalExtEnd_of M N _ m x
    have h₂ : diagonalExtEnd (D.obj M) (D.obj N) (conormalExtClass P₀ (ν' i))
          (DirectSum.of (fun m ↦ (D.obj M ⟶ (D.obj N)⟦m⟧)) m (restrictExt S M N m x)) =
        DirectSum.of (fun m ↦ (D.obj M ⟶ (D.obj N)⟦m⟧)) (m + 2)
          (diagonalExtSMul _ _ m (conormalExtClass P₀ (ν' i)) (restrictExt S M N m x)) :=
      diagonalExtEnd_of (D.obj M) (D.obj N) _ m _
    have h₃ := restrictExt_diagonalExtSMul g (ν' i) (ν (Fin.castSucc i)) h M N m x
    rw [h₁, DirectSum.lmap_of, DirectSum.lmap_of, h₃]
    exact h₂.symm

omit [Algebra k S] [IsScalarTower k S R] [Module.Projective k S] [Module.Projective k R] in
/-- If the kernel of $\operatorname{Ext}^{m + 2}_R(M, N) \to \operatorname{Ext}^{m + 2}_S(M, N)$ is
contained, for every `m`, in the image of the operator of a class `ξ` of degree two, then every
homogeneous element of the kernel of $\operatorname{Ext}_R(M, N) \to \operatorname{Ext}_S(M, N)$ is
the image of a homogeneous element under the operator of `ξ`. -/
private lemma exists_diagonalExtEnd_of_eq_of_restrictExt_eq_zero
    (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2)
    (hker : ∀ (m : ℤ) (x : M ⟶ N⟦m + 2⟧), restrictExt S M N (m + 2) x = 0 →
      ∃ y : M ⟶ N⟦m⟧, diagonalExtSMul M N m ξ y = x)
    (m : ℤ) (x : M ⟶ N⟦m⟧) (hx : restrictExt S M N m x = 0) :
    ∃ y : M ⟶ N⟦m - 2⟧, diagonalExtEnd M N ξ (DirectSum.of (fun m ↦ (M ⟶ N⟦m⟧)) (m - 2) y) =
      DirectSum.of (fun m ↦ (M ⟶ N⟦m⟧)) m x := by
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by lia⟩
  obtain ⟨y, hy⟩ := hker l x hx
  have hl : l + 2 - 2 = l := by lia
  rw [hl]
  exact ⟨y, (diagonalExtEnd_of M N _ l y).trans (congrArg _ hy)⟩

/-- Let `S → R` be a homomorphism of `k`-algebras with `S` Noetherian and `ν' i`, `ν i` linear maps
on conormal modules with `ν i ∘ ι = q ∘ ν' i` for `i < n`.
Suppose that $\operatorname{Ext}^m_R(M, N) = 0$ for all sufficiently small `m`.  If the kernel of
$\operatorname{Ext}_R(M, N) \to \operatorname{Ext}_S(M, N)$ is contained in the image of the
operator of `ν n`, and $\operatorname{Ext}_S(M, N)$ is finite over the polynomial ring on the
operators of the `ν' i`, then finitely many homogeneous elements generate $\operatorname{Ext}_R(M,
N)$ over the polynomial ring on the operators of the `ν i`. -/
private theorem finite_ext_succ [IsNoetherianRing S]
    (h : ∀ i c, ν (Fin.castSucc i) (Algebra.Extension.Cotangent.map g c) =
      algebraMap S R (ν' i c))
    (hker : ∀ (m : ℤ) (x : M ⟶ N⟦m + 2⟧), restrictExt S M N (m + 2) x = 0 →
      ∃ y : M ⟶ N⟦m⟧, diagonalExtSMul M N m (conormalExtClass P (ν (Fin.last n))) y = x)
    (hlow : ∃ n₀ : ℤ, ∀ m < n₀, Subsingleton (M ⟶ N⟦m⟧))
    (hfin :
      letI := extModuleOfClasses (fun i ↦ conormalExtClass P₀ (ν' i))
        ((ModuleCat.restrictScalars (algebraMap S R)).mapDerivedCategory.obj M)
        ((ModuleCat.restrictScalars (algebraMap S R)).mapDerivedCategory.obj N)
      Module.Finite (MvPolynomial (Fin n) S) (DirectSum ℤ fun m ↦
        ((ModuleCat.restrictScalars (algebraMap S R)).mapDerivedCategory.obj M ⟶
          ((ModuleCat.restrictScalars (algebraMap S R)).mapDerivedCategory.obj N)⟦m⟧))) :
    letI := extModuleOfClasses (fun i ↦ conormalExtClass P (ν i)) M N
    ∃ E : Finset (Σ m : ℤ, (M ⟶ N⟦m⟧)), Submodule.span (MvPolynomial (Fin (n + 1)) R)
      ((fun e ↦ DirectSum.of (fun m ↦ (M ⟶ N⟦m⟧)) e.1 e.2) ''
        (E : Set (Σ m : ℤ, (M ⟶ N⟦m⟧)))) = ⊤ := by
  let D := (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory
  let e : Option (Fin n) → Fin (n + 1) := fun o ↦ o.elim (Fin.last n) Fin.castSucc
  let T' : Fin (n + 1) → Module.End R (DirectSum ℤ fun m ↦ (M ⟶ N⟦m⟧)) :=
    fun i ↦ diagonalExtEnd M N (conormalExtClass P (ν i))
  let T : Option (Fin n) → Module.End S (DirectSum ℤ fun m ↦ (M ⟶ N⟦m⟧)) :=
    fun o ↦ (T' (e o)).restrictScalars S
  have hT' : ∀ i j, Commute (T' i) (T' j) := fun i j ↦ commute_diagonalExtEnd M N _ _
  have hT : ∀ i j, Commute (T i) (T j) := fun i j ↦
    LinearMap.ext fun v ↦ congrArg (fun F ↦ F v) (hT' (e i) (e j))
  let S' : Fin n → Module.End S (DirectSum ℤ fun m ↦ (D.obj M ⟶ (D.obj N)⟦m⟧)) :=
    fun i ↦ diagonalExtEnd (D.obj M) (D.obj N) (conormalExtClass P₀ (ν' i))
  have hS' : ∀ i j, Commute (S' i) (S' j) := fun i j ↦ commute_diagonalExtEnd _ _ _ _
  obtain ⟨n₀, hn₀⟩ := hlow
  refine (DirectSum.exists_finset_span_eq_top_of_ker_le_range T hT (fun o m x ↦ ?_) S' hS'
    (fun i m y ↦ ?_) (restrictExt S M N) (fun i v ↦ ?_) (fun m x hx ↦ ?_) n₀ hn₀ hfin).imp
      fun E hE ↦ span_moduleOfCommute_eq_top_of_isScalarTower T hT T' hT' e (fun _ _ ↦ rfl) _ hE
  · exact ⟨_, diagonalExtEnd_of M N _ m x⟩
  · exact ⟨_, diagonalExtEnd_of (D.obj M) (D.obj N) _ m y⟩
  · exact lmap_restrictExt_diagonalExtEnd g M N (h i) v
  · exact exists_diagonalExtEnd_of_eq_of_restrictExt_eq_zero M N _ hker m x hx

end Step

/-! ### The kernel of restriction to a hypersurface -/

section Kernel

variable {k S R : Type u} [CommRing k] [CommRing S] [CommRing R] [Algebra k S] [Algebra k R]
  [Algebra S R] [IsScalarTower k S R] {P : Algebra.Extension.{u} k R}
  [Module.Projective k P.Ring] [Module.Projective k S] [Module.Projective k R]

/-- Let `S → R` be surjective with kernel generated by a nonzerodivisor `s`, let `g` be a morphism
from an extension `P` of `R` to `S → R`, and let `ν` be a linear map on the conormal module of `P`
which factors through a linear map `ν'` on the conormal module of `S → R` sending the class of `s`
to `1`.  Then every element of the kernel of
$\operatorname{Ext}_R(M, N) \to \operatorname{Ext}_S(M, N)$ is in the image of the operator of
`ν`. -/
lemma exists_diagonalExtSMul_eq (hS : Function.Surjective (IsScalarTower.toAlgHom k S R))
    (g : P.Hom (.ofSurjective _ hS)) {s : S} (hs : s ∈ S⁰)
    (hker : (Algebra.Extension.ofSurjective _ hS).ker = Ideal.span {s})
    (hsker : s ∈ (Algebra.Extension.ofSurjective _ hS).ker)
    (ν' : (Algebra.Extension.ofSurjective _ hS).Cotangent →ₗ[R] R)
    (hν' : ν' (Algebra.Extension.Cotangent.mk ⟨s, hsker⟩) = 1)
    (M N : DerivedCategory (ModuleCat.{u} R)) (m : ℤ) (x : M ⟶ N⟦m + 2⟧)
    (hx : restrictExt S M N (m + 2) x = 0) :
    ∃ y : M ⟶ N⟦m⟧, diagonalExtSMul M N m
      (conormalExtClass P (ν' ∘ₗ Algebra.Extension.Cotangent.map g)) y = x := by
  have : Module.Projective k (Algebra.Extension.ofSurjective _ hS).Ring :=
    inferInstanceAs (Module.Projective k S)
  rw [conormalExtClass_comp_map]
  exact (exact_diagonalExtSMul_shiftedHomMap _ hs hker hsker ν' hν' M N m x).1
    ((restrictExt_apply S M N (m + 2) x).symm.trans hx)

end Kernel

/-! ### The induction -/

/-- A module generated by the images of the elements of a finite set is finite. -/
private lemma finite_of_exists_finset_span_eq_top {P V α : Type*} [Semiring P] [AddCommMonoid V]
    [Module P V] {f : α → V} (h : ∃ E : Finset α, Submodule.span P (f '' (E : Set α)) = ⊤) :
    Module.Finite P V := by
  classical
  obtain ⟨E, hE⟩ := h
  exact ⟨E.image f, by rw [Finset.coe_image, hE]⟩

section Induction

variable {k B : Type u} [Field k] [CommRing B] [Algebra k B]

/-- Let `B` be a regular ring of finite Krull dimension and `φ : B → R` an isomorphism of
`k`-algebras.  For `M`, `N` with bounded and finite cohomology and any family of classes `χ i`,
finitely many homogeneous elements generate $\bigoplus_n \operatorname{Ext}^n_R(M, N)$ over the
polynomial ring `R[t_i]` on the operators of the `χ i`. -/
private lemma finite_ext_of_ker_eq_bot [IsRegularRing B] (hB : ringKrullDim B ≠ ⊤) {R : Type u}
    [CommRing R] [Algebra k R] (φ : B →ₐ[k] R) (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = ⊥) {ι : Type*}
    (χ : ι → Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2)
    {M N : DerivedCategory (ModuleCat.{u} R)}
    (hM : DerivedCategoryB.derivedCategoryBBounded
      (fun X : ModuleCat.{u} R ↦ Module.Finite R X) M)
    (hN : DerivedCategoryB.derivedCategoryBBounded
      (fun X : ModuleCat.{u} R ↦ Module.Finite R X) N) :
    letI := extModuleOfClasses χ M N
    ∃ E : Finset (Σ m : ℤ, (M ⟶ N⟦m⟧)), Submodule.span (MvPolynomial ι R)
      ((fun e ↦ DirectSum.of (fun m ↦ (M ⟶ N⟦m⟧)) e.1 e.2) ''
        (E : Set (Σ m : ℤ, (M ⟶ N⟦m⟧)))) = ⊤ := by
  let e : B ≃+* R := .ofBijective φ ⟨(RingHom.injective_iff_ker_eq_bot _).2 hker, hφ⟩
  have : IsRegularRing R := .of_ringEquiv e
  let := extModuleOfClasses χ M N
  have : IsScalarTower R (MvPolynomial ι R) (DirectSum ℤ fun m ↦ (M ⟶ N⟦m⟧)) :=
    isScalarTower_moduleOfCommute _ _
  have := DCAG.Perfect.finite_directSum_hom_of_isRegularRing
    (ringKrullDim_eq_of_ringEquiv e ▸ hB) hM hN
  have : Module.Finite (MvPolynomial ι R) (DirectSum ℤ fun m ↦ (M ⟶ N⟦m⟧)) :=
    Module.Finite.of_restrictScalars_finite R _ _
  exact DirectSum.exists_finset_span_of_eq Module.Finite.fg_top fun _ _ _ ↦ Submodule.mem_top

section Quotient

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra k S] [Algebra k R] [Algebra S R]
  [IsScalarTower k S R] {ψ : B →ₐ[k] S} (hψ : Function.Surjective ψ) {φ : B →ₐ[k] R}
  (hφ : Function.Surjective φ) (hS : Function.Surjective (IsScalarTower.toAlgHom k S R))
  (hcomp : ∀ b, algebraMap S R (ψ b) = φ b)

variable {n : ℕ} {f : Fin (n + 1) → B}
  (hker₀ : (Algebra.Extension.ofSurjective ψ hψ).ker =
    Ideal.span (Set.range fun i : Fin n ↦ f i.castSucc))
  (hker : (Algebra.Extension.ofSurjective φ hφ).ker = Ideal.span (Set.range f))

include hψ hcomp hker in
/-- The kernel of `S = B / (f₁, …, f_n) → R = B / (f₁, …, f_{n+1})` is generated by the class of
`f_{n+1}`. -/
private lemma ker_eq_span_singleton (hzero : ∀ i : Fin n, ψ (f i.castSucc) = 0) :
    (Algebra.Extension.ofSurjective (IsScalarTower.toAlgHom k S R) hS).ker =
      Ideal.span {ψ (f (Fin.last n))} := by
  have hφ₀ : ∀ b, φ b = 0 ↔ b ∈ Ideal.span (Set.range f) := fun b ↦ by rw [← hker]; rfl
  refine le_antisymm (fun s hs ↦ ?_) ?_
  · obtain ⟨b, rfl⟩ := hψ s
    have hb : b ∈ Ideal.span (Set.range f) := (hφ₀ b).1 ((hcomp b).symm.trans hs)
    have h := Ideal.mem_map_of_mem ψ hb
    rw [Ideal.map_span] at h
    refine Ideal.span_le.2 ?_ h
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    induction i using Fin.lastCases with
    | last => exact Ideal.subset_span rfl
    | cast i => exact (hzero i).symm ▸ Ideal.zero_mem _
  · exact Ideal.span_le.2 (Set.singleton_subset_iff.2
      ((hcomp _).trans ((hφ₀ _).2 (Ideal.subset_span ⟨_, rfl⟩))))

omit [IsScalarTower k S R] in
/-- Let `S = B / (f₁, …, f_n)` and `R = B / (f₁, …, f_{n+1})`.  If the linear maps `ν' i` and `ν i`
on the conormal modules of `B → S` and `B → R` are dual to the classes of the generators, then `ν i
∘ ι = q ∘ ν' i` for `i ≤ n`, where `q : S → R` and `ι` is the natural map of conormal modules. -/
lemma dual_cotangentMap_ofSurjectiveHom
    {ν' : Fin n → (Algebra.Extension.ofSurjective ψ hψ).Cotangent →ₗ[S] S}
    (hν' : ∀ i j, ν' i (conormalClass hker₀ j) = if j = i then 1 else 0)
    {ν : Fin (n + 1) → (Algebra.Extension.ofSurjective φ hφ).Cotangent →ₗ[R] R}
    (hν : ∀ i j, ν i (conormalClass hker j) = if j = i then 1 else 0) (i : Fin n)
    (c : (Algebra.Extension.ofSurjective ψ hψ).Cotangent) :
    ν i.castSucc (Algebra.Extension.Cotangent.map (Algebra.Extension.ofSurjectiveHom hψ hφ
      (AlgHom.id k B) fun b ↦ (hcomp b).symm) c) = algebraMap S R (ν' i c) := by
  refine LinearMap.congr_fun (f := (ν i.castSucc).restrictScalars S ∘ₗ
    Algebra.Extension.Cotangent.map (Algebra.Extension.ofSurjectiveHom hψ hφ (AlgHom.id k B)
      fun b ↦ (hcomp b).symm)) (g := Algebra.linearMap S R ∘ₗ ν' i)
    (LinearMap.ext_on (span_conormalClass hker₀) ?_) c
  rintro _ ⟨j, rfl⟩
  refine (hν i.castSucc j.castSucc).trans (Eq.trans ?_ (congrArg (algebraMap S R) (hν' i j)).symm)
  by_cases h : j = i <;> simp [h]

/-- Let `S = B / (f₁, …, f_n)` and `R = B / (f₁, …, f_{n+1})`.  If the linear maps `ν i` on the
conormal module of `B → R` are dual to the classes of the generators and `ν₁` on that of `S → R`
sends the class of `f_{n+1}` to `1`, then `ν (n + 1)` is `ν₁` after the natural map of conormal
modules. -/
private lemma dual_last_eq_comp_cotangentMap (hzero : ∀ i : Fin n, ψ (f i.castSucc) = 0)
    {ν : Fin (n + 1) → (Algebra.Extension.ofSurjective φ hφ).Cotangent →ₗ[R] R}
    (hν : ∀ i j, ν i (conormalClass hker j) = if j = i then 1 else 0)
    {ν₁ : (Algebra.Extension.ofSurjective (IsScalarTower.toAlgHom k S R) hS).Cotangent →ₗ[R] R}
    {hs : ψ (f (Fin.last n)) ∈
      (Algebra.Extension.ofSurjective (IsScalarTower.toAlgHom k S R) hS).ker}
    (hν₁ : ν₁ (Algebra.Extension.Cotangent.mk ⟨_, hs⟩) = 1) :
    ν (Fin.last n) = ν₁ ∘ₗ Algebra.Extension.Cotangent.map
      (Algebra.Extension.ofSurjectiveHom hφ hS ψ hcomp) := by
  let g₁ := Algebra.Extension.ofSurjectiveHom hφ hS ψ hcomp
  refine LinearMap.ext_on (span_conormalClass hker) ?_
  rintro _ ⟨j, rfl⟩
  refine (hν _ j).trans ?_
  induction j using Fin.lastCases with
  | last =>
    have h : Algebra.Extension.Cotangent.map g₁ (conormalClass hker (Fin.last n)) =
        Algebra.Extension.Cotangent.mk ⟨_, hs⟩ :=
      (congrArg (Algebra.Extension.Cotangent.map g₁) (conormalClass_eq hker _)).trans <|
        (Algebra.Extension.Cotangent.map_mk g₁ _).trans <|
        congrArg Algebra.Extension.Cotangent.mk (Subtype.ext
          (ofSurjectiveHom_toAlgHom_apply hφ hS ψ hcomp _))
    exact (ite_eq_left rfl).trans ((congrArg ν₁ h).trans hν₁).symm
  | cast j =>
    have h : Algebra.Extension.Cotangent.map g₁ (conormalClass hker j.castSucc) = 0 :=
      (congrArg (Algebra.Extension.Cotangent.map g₁) (conormalClass_eq hker _)).trans <|
        (Algebra.Extension.Cotangent.map_mk g₁ _).trans <|
        (congrArg Algebra.Extension.Cotangent.mk (Subtype.ext
          ((ofSurjectiveHom_toAlgHom_apply hφ hS ψ hcomp _).trans (hzero j)))).trans (map_zero _)
    exact (ite_eq_right (Fin.castSucc_ne_last j)).trans
      ((congrArg ν₁ h).trans (map_zero ν₁)).symm

include hS hcomp in
/-- Let `S = B / (f₁, …, f_n)` and `R = B / (f₁, …, f_{n+1})`, with `f₁, …, f_n` weakly regular and
`f_{n+1}` a nonzerodivisor in `S`.  If $\bigoplus_m \operatorname{Ext}^m_S(M, N)$ is finite over
`S[t₁, …, t_n]` for the operators of every family dual to the classes of `f₁, …, f_n`, then finitely
many homogeneous elements generate $\bigoplus_m \operatorname{Ext}^m_R(M, N)$ over
`R[t₁, …, t_{n+1}]` for the operators of a family `ν` dual to the classes of `f₁, …, f_{n+1}`. -/
private lemma finite_ext_succ_of_quotient [IsNoetherianRing S]
    (hf₀ : IsWeaklyRegular B (List.ofFn fun i : Fin n ↦ f i.castSucc))
    (hs : ψ (f (Fin.last n)) ∈ S⁰)
    (ν : Fin (n + 1) → (Algebra.Extension.ofSurjective φ hφ).Cotangent →ₗ[R] R)
    (hν : ∀ i j, ν i (conormalClass hker j) = if j = i then 1 else 0)
    {M N : DerivedCategory (ModuleCat.{u} R)}
    (hM : DerivedCategoryB.derivedCategoryBBounded
      (fun X : ModuleCat.{u} R ↦ Module.Finite R X) M)
    (hN : DerivedCategoryB.derivedCategoryBBounded
      (fun X : ModuleCat.{u} R ↦ Module.Finite R X) N)
    (ih : ∀ ν' : Fin n → (Algebra.Extension.ofSurjective ψ hψ).Cotangent →ₗ[S] S,
      (∀ i j, ν' i (conormalClass hker₀ j) = if j = i then 1 else 0) →
      letI := extModuleOfClasses (fun i ↦ conormalExtClass _ (ν' i))
        ((ModuleCat.restrictScalars (algebraMap S R)).mapDerivedCategory.obj M)
        ((ModuleCat.restrictScalars (algebraMap S R)).mapDerivedCategory.obj N)
      Module.Finite (MvPolynomial (Fin n) S) (DirectSum ℤ fun m ↦
        ((ModuleCat.restrictScalars (algebraMap S R)).mapDerivedCategory.obj M ⟶
          ((ModuleCat.restrictScalars (algebraMap S R)).mapDerivedCategory.obj N)⟦m⟧))) :
    letI := extModuleOfClasses (fun i ↦ conormalExtClass _ (ν i)) M N
    ∃ E : Finset (Σ m : ℤ, (M ⟶ N⟦m⟧)), Submodule.span (MvPolynomial (Fin (n + 1)) R)
      ((fun e ↦ DirectSum.of (fun m ↦ (M ⟶ N⟦m⟧)) e.1 e.2) ''
        (E : Set (Σ m : ℤ, (M ⟶ N⟦m⟧)))) = ⊤ := by
  have hν' := conormalBasis_coord_conormalClass hker₀ hf₀
  have hzero : ∀ i : Fin n, ψ (f i.castSucc) = 0 := apply_mem_ker hker₀
  have hker₁ := ker_eq_span_singleton hψ hφ hS hcomp hker hzero
  have hsker := hker₁.symm.le (Ideal.mem_span_singleton_self _)
  obtain ⟨ν₁, hν₁⟩ := Algebra.Extension.Cotangent.exists_apply_mk_eq_one hs hker₁ hsker
  refine finite_ext_succ (Algebra.Extension.ofSurjectiveHom hψ hφ (AlgHom.id k B) fun b ↦
    (hcomp b).symm) (fun i ↦ (conormalBasis hker₀ hf₀).coord i) ν M N (fun i c ↦ ?_)
    (fun m x hx ↦ ?_) (exists_forall_lt_subsingleton_ext hM.1.2 hN.1.1) (ih _ hν')
  · exact dual_cotangentMap_ofSurjectiveHom hψ hφ hcomp hker₀ hker hν' hν i c
  · rw [dual_last_eq_comp_cotangentMap hφ hS hcomp hker hzero hν hν₁]
    exact exists_diagonalExtSMul_eq hS _ hs hker₁ hsker ν₁ hν₁ M N m x hx

end Quotient

/-- Let `B` be a regular `k`-algebra of finite Krull dimension, `f₁, …, f_c` a weakly regular
sequence in `B` and `φ : B → R` a surjection with kernel `I = (f₁, …, f_c)`.  Let
`ν i : I / I² → R` be linear maps sending the class of `f_j` to `1` if `j = i` and to `0`
otherwise.  For `M`, `N` with bounded and finite cohomology, finitely many homogeneous elements
generate $\bigoplus_n \operatorname{Ext}^n_R(M, N)$ over `R[t₁, …, t_c]`, where `t_i` acts by the
class $\nu_i[2] \circ \theta_{R/B}$. -/
theorem finite_ext_of_isWeaklyRegular [IsRegularRing B] (hB : ringKrullDim B ≠ ⊤) {c : ℕ} :
    ∀ (f : Fin c → B) (_ : IsWeaklyRegular B (List.ofFn f)) {R : Type u} [CommRing R]
      [Algebra k R] (φ : B →ₐ[k] R) (hφ : Function.Surjective φ)
      (hker : (Algebra.Extension.ofSurjective φ hφ).ker = Ideal.span (Set.range f))
      (ν : Fin c → (Algebra.Extension.ofSurjective φ hφ).Cotangent →ₗ[R] R)
      (_ : ∀ i j, ν i (conormalClass hker j) = if j = i then 1 else 0)
      {M N : DerivedCategory (ModuleCat.{u} R)}
      (_ : DerivedCategoryB.derivedCategoryBBounded
        (fun X : ModuleCat.{u} R ↦ Module.Finite R X) M)
      (_ : DerivedCategoryB.derivedCategoryBBounded
        (fun X : ModuleCat.{u} R ↦ Module.Finite R X) N),
      letI := extModuleOfClasses (fun i ↦ conormalExtClass _ (ν i)) M N
      ∃ E : Finset (Σ m : ℤ, (M ⟶ N⟦m⟧)), Submodule.span (MvPolynomial (Fin c) R)
        ((fun e ↦ DirectSum.of (fun m ↦ (M ⟶ N⟦m⟧)) e.1 e.2) ''
          (E : Set (Σ m : ℤ, (M ⟶ N⟦m⟧)))) = ⊤ := by
  induction c with
  | zero =>
    intro f _ R _ _ φ hφ hker ν _ M N hM hN
    refine finite_ext_of_ker_eq_bot hB φ hφ (hker.trans ?_) _ hM hN
    rw [Set.range_eq_empty, Ideal.span_empty]
  | succ n ih =>
    intro f hf R _ _ φ hφ hker ν hν M N hM hN
    have hs := hf.mk_last_mem_nonZeroDivisors
    let f₀ : Fin n → B := fun i ↦ f i.castSucc
    let J := Ideal.span (Set.range f₀)
    have hJ : ∀ b ∈ J, φ b = 0 := fun b hb ↦
      (hker.symm.le (Ideal.span_mono (Set.range_comp_subset_range _ _) hb) :)
    let ψ : B →ₐ[k] B ⧸ J := Ideal.Quotient.mkₐ k J
    have hψ : Function.Surjective ψ := Ideal.Quotient.mk_surjective
    let q : B ⧸ J →ₐ[k] R := Ideal.Quotient.liftₐ J φ hJ
    let : Algebra (B ⧸ J) R := q.toRingHom.toAlgebra
    have hcomp : ∀ b, algebraMap (B ⧸ J) R (ψ b) = φ b := fun _ ↦ rfl
    have hS : Function.Surjective (IsScalarTower.toAlgHom k (B ⧸ J) R) := fun r ↦
      (hφ r).imp' ψ fun b hb ↦ (hcomp b).trans hb
    have hker₀ : (Algebra.Extension.ofSurjective ψ hψ).ker = J := Ideal.mk_ker (I := J)
    have : Module.Finite (B ⧸ J) R := .of_surjective (Algebra.linearMap (B ⧸ J) R) hS
    exact finite_ext_succ_of_quotient hψ hφ hS hcomp hker₀ hker hf.ofFn_castSucc hs ν hν hM hN
      fun ν' hν' ↦
        letI := extModuleOfClasses (fun i ↦ conormalExtClass _ (ν' i))
          ((ModuleCat.restrictScalars (algebraMap (B ⧸ J) R)).mapDerivedCategory.obj M)
          ((ModuleCat.restrictScalars (algebraMap (B ⧸ J) R)).mapDerivedCategory.obj N)
        finite_of_exists_finset_span_eq_top (ih f₀ hf.ofFn_castSucc ψ hψ hker₀ ν' hν'
          (derivedCategoryBBounded_restrictScalars _ hM)
            (derivedCategoryBBounded_restrictScalars _ hN))

/-- **Theorem 4.7** (`thm:finite_generation`).  Let `B` be a regular `k`-algebra of finite type,
`f₁, …, f_c` a regular sequence in `B` and `R = B / (f₁, …, f_c)`.  There are classes $\chi_1, …,
\chi_c$ in $\operatorname{Ext}^2_{R \otimes_k R}(R, R)$ such that for all complexes `M`, `N` of
`R`-modules with bounded and finitely generated cohomology, $\bigoplus_n \operatorname{Ext}^n_R(M,
N)$ is a graded module over the polynomial ring `R[t₁, …, t_c]`, whose variables have degree two,
and finitely many homogeneous elements generate it.  Here `t_i` acts by $\chi_i \otimes^{\mathbf
L}_R -$, that is by $u \mapsto u[2] \circ (\chi_i \otimes^{\mathbf L}_R M)$.

Source statement: "Let $B$ be a regular finite type $k$-algebra.  Suppose $f_1,\ldots,f_c$ is a
regular sequence in $B$.  Set $R:=B/(f_1,\ldots,f_c)$.  There exist
$\chi_1,\ldots,\chi_c\in\operatorname{Ext}^2_{R\otimes_k R}(R,R)$ such that for all
$M,N\in D^b_{\operatorname{coh}}(R)$, the graded module
$\oplus_{n\in\mathbb{Z}}\operatorname{Ext}^n_R(M,N)$ is finitely generated over the polynomial ring
$R[t_1,\ldots,t_c]$ where each formal variable $t_i$ has degree two and acts via
$\chi_i\otimes_R^{\mathbf{L}}-$."

Here `k` is a field, as in the source; `R` is given by a surjection `φ : B → R` with kernel
`(f₁, …, f_c)`; and the sequence may be weakly regular, that is
`R = 0` is allowed.  `Ext` is written as morphisms `M ⟶ N⟦n⟧` of the derived category.  The first
part of the conclusion says that a homogeneous polynomial of degree `e` sends elements of degree `n`
to elements of degree `e + n`. -/
@[paper Lan26l "thm:finite_generation"]
theorem exists_finset_span_ext_eq_top [Algebra.FiniteType k B] [IsRegularRing B] {fs : List B}
    (hfs : IsWeaklyRegular B fs) {R : Type u} [CommRing R] [Algebra k R]
    (φ : B →ₐ[k] R) (hφ : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.ofList fs) :
    ∃ χ : Fin fs.length → Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2,
      ∀ M N : DerivedCategory (ModuleCat.{u} R),
        DerivedCategoryB.derivedCategoryBBounded
          (fun X : ModuleCat.{u} R ↦ Module.Finite R X) M →
        DerivedCategoryB.derivedCategoryBBounded
          (fun X : ModuleCat.{u} R ↦ Module.Finite R X) N →
        letI := extModuleOfClasses χ M N
        SetLike.GradedSMul (fun e : ℤ ↦ weightedHomogeneousSubmodule R
            (fun _ : Fin fs.length ↦ (2 : ℤ)) e)
          (fun n ↦ LinearMap.range (DirectSum.lof R ℤ (fun n ↦ (M ⟶ N⟦n⟧)) n)) ∧
        ∃ E : Finset (Σ m : ℤ, (M ⟶ N⟦m⟧)), Submodule.span (MvPolynomial (Fin fs.length) R)
          ((fun e ↦ DirectSum.of (fun m ↦ (M ⟶ N⟦m⟧)) e.1 e.2) ''
            (E : Set (Σ m : ℤ, (M ⟶ N⟦m⟧)))) = ⊤ := by
  have hl : List.ofFn fs.get = fs := List.ofFn_get fs
  have hker' : (Algebra.Extension.ofSurjective φ hφ).ker = Ideal.span (Set.range fs.get) :=
    hker.trans ((congrArg Ideal.ofList hl).symm.trans (Ideal.ofList_ofFn fs.get))
  have hreg : IsWeaklyRegular B (List.ofFn fs.get) := hl.symm ▸ hfs
  exact ⟨fun i ↦ conormalExtClass _ ((conormalBasis hker' hreg).coord i), fun M N hM hN ↦
    ⟨gradedSMul_extModuleOfClasses _ M N, finite_ext_of_isWeaklyRegular
      (ringKrullDim_ne_top_of_finiteType (κ := k)) fs.get hreg φ hφ hker' _
      (conormalBasis_coord_conormalClass hker' hreg) hM hN⟩⟩

/-- Let `B` be a regular `k`-algebra of finite type, `f₁, …, f_c` a weakly regular sequence in `B`
and `R = B / (f₁, …, f_c)`.  There are classes $\chi_1, …, \chi_c$ in
$\operatorname{Ext}^2_{R \otimes_k R}(R, R)$ through which $\bigoplus_n \operatorname{Ext}^n_R(M,
N)$ is a finite module over `R[t₁, …, t_c]`, for all `M` and `N` with bounded and finite cohomology:
the ungraded form of Theorem 4.7. -/
theorem exists_finite_mvPolynomial_ext [Algebra.FiniteType k B] [IsRegularRing B] {fs : List B}
    (hfs : IsWeaklyRegular B fs) {R : Type u} [CommRing R] [Algebra k R]
    (φ : B →ₐ[k] R) (hφ : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.ofList fs) :
    ∃ χ : Fin fs.length → Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2,
      ∀ M N : DerivedCategory (ModuleCat.{u} R),
        DerivedCategoryB.derivedCategoryBBounded
          (fun X : ModuleCat.{u} R ↦ Module.Finite R X) M →
        DerivedCategoryB.derivedCategoryBBounded
          (fun X : ModuleCat.{u} R ↦ Module.Finite R X) N →
        letI := extModuleOfClasses χ M N
        Module.Finite (MvPolynomial (Fin fs.length) R) (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)) := by
  obtain ⟨χ, h⟩ := exists_finset_span_ext_eq_top hfs φ hφ hker
  refine ⟨χ, fun M N hM hN ↦ ?_⟩
  let := extModuleOfClasses χ M N
  exact finite_of_exists_finset_span_eq_top (h M N hM hN).2

end Induction

end DCAG.CompleteIntersection
