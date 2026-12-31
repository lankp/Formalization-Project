/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EulerCharAdditivity/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import SchemeTheory.Varieties.EulerChar.EulerCharacteristic
import SchemeTheory.Schemes.ModuleGlobalSections

/-!
# Additivity of the Euler characteristic along a short exact sequence

A short exact sequence `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` of modules on a scheme over a field `k` has a long
exact sequence of cohomology over `k`. If all cohomology is finite-dimensional and vanishes in high
degrees, then the alternating sum of the dimensions for `ℱ₂` is the sum of those for `ℱ₁` and `ℱ₃`.

## Main definitions

* `AlgebraicGeometry.cohomologyOverFieldMap`: the map `Hⁿ(X, ℱ) ⟶ Hⁿ(X, 𝒢)` induced by a morphism
  `ℱ ⟶ 𝒢`.
* `AlgebraicGeometry.cohomologyOverFieldZeroEquivSections`: the bijection `H⁰(X, ℱ) ≃ Γ(ℱ, ⊤)`.
* `AlgebraicGeometry.cohomologyOverFieldZeroIsoSections`: the same as an isomorphism of `k`-vector
  spaces.

## Main results

* `Module.finsum_alternating_finrank_add_of_exact`: additivity of the alternating sum of dimensions
  along a long exact sequence of finite-dimensional vector spaces.
* `AlgebraicGeometry.exists_cohomologyOverField_longExactSequence`: the long exact sequence of
  cohomology over a field.
* `AlgebraicGeometry.finsum_alternating_finrank_cohomologyOverField_add_of_shortExact`: additivity
  of the alternating sum of the dimensions of cohomology.
* `AlgebraicGeometry.finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections`: `H⁰(X, 𝒪_X)`
  and the ring of global functions have the same dimension.

## References

* [Stacks Project, Tag 08AA](https://stacks.math.columbia.edu/tag/08AA)
* [Stacks Project, Tag 0BEJ](https://stacks.math.columbia.edu/tag/0BEJ)
* [Stacks Project, Tag 010Q](https://stacks.math.columbia.edu/tag/010Q)
-/

public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

/-! ### Long exact sequences of vector spaces -/

namespace Module

variable {k : Type*} [Field k]

/-- The alternating sum of the numbers `vᵢ + vᵢ₊₁` for `i ≤ N` is `v₀ + (-1)ᴺ vₙ`, where
`n = N + 1`. -/
private lemma alternating_sum_consecutive (N : ℕ) (v : ℕ → ℤ) :
    (∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * (v i + v (i + 1))) =
      v 0 + (-1 : ℤ) ^ N * v (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- The alternating sum over `ℕ` of a family vanishing from `N` on is the sum over `i ≤ N`. -/
private lemma finsum_alternating_eq_sum_range (N : ℕ) (v : ℕ → ℤ) (hv : ∀ i, N ≤ i → v i = 0) :
    (∑ᶠ i : ℕ, (-1 : ℤ) ^ i * v i) = ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * v i := by
  refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
  by_contra hn
  have hni : N ≤ i := by
    simp only [Finset.coe_range, Set.mem_Iio] at hn
    lia
  simp [hv i hni] at hi

/-- For an exact sequence of linear maps `A ⟶ B ⟶ C ⟶ A' ⟶ B'` one has
`dim A - dim B + dim C = dim ker (A ⟶ B) + dim ker (A' ⟶ B')`. -/
private lemma finrank_sub_add_eq_finrank_ker_add {A B C A' B' : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    [AddCommGroup A'] [Module k A'] [AddCommGroup B'] [Module k B']
    [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C]
    {a : A →ₗ[k] B} {b : B →ₗ[k] C} {d : C →ₗ[k] A'} {a' : A' →ₗ[k] B'}
    (hab : Function.Exact a b) (hbd : Function.Exact b d) (hda : Function.Exact d a') :
    (finrank k A : ℤ) - finrank k B + finrank k C =
      finrank k (LinearMap.ker a) + finrank k (LinearMap.ker a') := by
  have ha := a.finrank_range_add_finrank_ker
  have hb := b.finrank_range_add_finrank_ker
  have hd := d.finrank_range_add_finrank_ker
  rw [hab.linearMap_ker_eq] at hb
  rw [hbd.linearMap_ker_eq] at hd
  rw [hda.linearMap_ker_eq]
  lia

/-- **Additivity of the alternating sum of dimensions along a long exact sequence.** Let
`0 ⟶ A₀ ⟶ B₀ ⟶ C₀ ⟶ A₁ ⟶ B₁ ⟶ C₁ ⟶ ⋯` be an exact sequence of finite-dimensional `k`-vector
spaces in which every term with index at least `N` vanishes. Then
`∑ᵢ (-1)ⁱ dim Bᵢ = ∑ᵢ (-1)ⁱ dim Aᵢ + ∑ᵢ (-1)ⁱ dim Cᵢ`. -/
theorem finsum_alternating_finrank_add_of_exact {A B C : ℕ → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)]
    [∀ i, FiniteDimensional k (A i)] [∀ i, FiniteDimensional k (B i)]
    [∀ i, FiniteDimensional k (C i)]
    (a : ∀ i, A i →ₗ[k] B i) (b : ∀ i, B i →ₗ[k] C i) (d : ∀ i, C i →ₗ[k] A (i + 1))
    (hab : ∀ i, Function.Exact (a i) (b i)) (hbc : ∀ i, Function.Exact (b i) (d i))
    (hca : ∀ i, Function.Exact (d i) (a (i + 1))) (hinj : Function.Injective (a 0)) (N : ℕ)
    (hA : ∀ i, N ≤ i → finrank k (A i) = 0) (hB : ∀ i, N ≤ i → finrank k (B i) = 0)
    (hC : ∀ i, N ≤ i → finrank k (C i) = 0) :
    (∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (finrank k (B i) : ℤ)) =
      (∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (finrank k (A i) : ℤ)) +
        ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (finrank k (C i) : ℤ) := by
  have hker0 : finrank k (LinearMap.ker (a 0)) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
  have hkerN : finrank k (LinearMap.ker (a (N + 1))) = 0 := by
    have h := (a (N + 1)).finrank_range_add_finrank_ker
    have hv := hA (N + 1) (by lia)
    lia
  have hsum := alternating_sum_consecutive N fun i ↦ (finrank k (LinearMap.ker (a i)) : ℤ)
  simp_rw [← fun i ↦ finrank_sub_add_eq_finrank_ker_add (hab i) (hbc i) (hca i), hker0, hkerN,
    mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  rw [finsum_alternating_eq_sum_range N _ fun i hi ↦ by simp [hB i hi],
    finsum_alternating_eq_sum_range N _ fun i hi ↦ by simp [hA i hi],
    finsum_alternating_eq_sum_range N _ fun i hi ↦ by simp [hC i hi]]
  push_cast at hsum
  linarith

end Module

/-! ### The long exact sequence of cohomology over a field -/

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- Restriction of scalars along the structure morphism, from the global functions on `X` to `k`. -/
private def restrictToBase : ModuleCat.{u} Γ(X, ⊤) ⥤ ModuleCat.{u} k :=
  ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom

/-- The map `Hⁿ(X, ℱ) ⟶ Hⁿ(X, 𝒢)` of `k`-vector spaces induced by a morphism `ℱ ⟶ 𝒢` of modules on
a scheme over `k`. -/
@[expose] def cohomologyOverFieldMap {F G : X.Modules} (φ : F ⟶ G) (n : ℕ) :
    cohomologyOverField k f F n ⟶ cohomologyOverField k f G n :=
  (ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom).map
    (((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived n).map φ)

/-- The identity of a module induces the identity on cohomology. -/
theorem cohomologyOverFieldMap_id (F : X.Modules) (n : ℕ) :
    cohomologyOverFieldMap k f (𝟙 F) n = 𝟙 (cohomologyOverField k f F n) :=
  (congrArg (restrictToBase k f).map (((moduleGlobalSections X).rightDerived n).map_id F)).trans
    ((restrictToBase k f).map_id _)

/-- The map on cohomology induced by a composite is the composite of the induced maps. -/
theorem cohomologyOverFieldMap_comp {F G H : X.Modules} (φ : F ⟶ G) (ψ : G ⟶ H) (n : ℕ) :
    cohomologyOverFieldMap k f (φ ≫ ψ) n =
      cohomologyOverFieldMap k f φ n ≫ cohomologyOverFieldMap k f ψ n :=
  (congrArg (restrictToBase k f).map
      (((moduleGlobalSections X).rightDerived n).map_comp φ ψ)).trans
    ((restrictToBase k f).map_comp _ _)

/-- Restriction of scalars carries an exact short complex to an exact pair of `k`-linear maps. -/
private lemma function_exact_restrictToBase {S : ShortComplex (ModuleCat.{u} Γ(X, ⊤))}
    (h : S.Exact) :
    Function.Exact ((restrictToBase k f).map S.f) ((restrictToBase k f).map S.g) :=
  fun x ↦ (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h x

/-- Restriction of scalars carries an injective map to an injective map. -/
private lemma injective_restrictToBase {M N : ModuleCat.{u} Γ(X, ⊤)} (φ : M ⟶ N)
    (h : Function.Injective φ) : Function.Injective ((restrictToBase k f).map φ) :=
  fun _ _ hab ↦ h hab

/-- **The long exact sequence of cohomology over a field.** For a short exact sequence
`0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` of modules on a scheme `X` over `k` there are `k`-linear connecting maps
`Hⁿ(X, ℱ₃) ⟶ Hⁿ⁺¹(X, ℱ₁)` for which the sequence
`0 ⟶ H⁰(X, ℱ₁) ⟶ H⁰(X, ℱ₂) ⟶ H⁰(X, ℱ₃) ⟶ H¹(X, ℱ₁) ⟶ H¹(X, ℱ₂) ⟶ ⋯` is exact. -/
theorem exists_cohomologyOverField_longExactSequence {S : ShortComplex X.Modules}
    (hS : S.ShortExact) :
    ∃ d : ∀ n : ℕ, cohomologyOverField k f S.X₃ n ⟶ cohomologyOverField k f S.X₁ (n + 1),
      Function.Injective (cohomologyOverFieldMap k f S.f 0) ∧
        (∀ n, Function.Exact (cohomologyOverFieldMap k f S.f n)
          (cohomologyOverFieldMap k f S.g n)) ∧
        (∀ n, Function.Exact (cohomologyOverFieldMap k f S.g n) (d n)) ∧
        ∀ n, Function.Exact (d n) (cohomologyOverFieldMap k f S.f (n + 1)) := by
  let E := DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives
    (moduleGlobalSections X)
  refine ⟨fun n ↦ (restrictToBase k f).map (E.δ hS n), ?_, ?_, ?_, ?_⟩
  · have hmono : Mono ((E.functor 0).map S.f) := E.mono_map_f hS
    exact injective_restrictToBase k f _ ((ModuleCat.mono_iff_injective _).1 hmono)
  · exact fun n ↦ function_exact_restrictToBase k f (E.exact_map hS n)
  · exact fun n ↦ function_exact_restrictToBase k f (E.exact_δ₁ hS n)
  · exact fun n ↦ function_exact_restrictToBase k f (E.exact_δ₂ hS n)

/-! ### Additivity -/

/-- **Additivity of the alternating sum of the dimensions of cohomology.** For a short exact
sequence of modules on a scheme over `k` whose cohomology is finite-dimensional in all degrees and
vanishes in the degrees at least `N`, the alternating sum for the middle module is the sum of those
for the outer two. -/
theorem finsum_alternating_finrank_cohomologyOverField_add_of_shortExact
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (hfin₁ : ∀ n, FiniteDimensional k (cohomologyOverField k f S.X₁ n))
    (hfin₂ : ∀ n, FiniteDimensional k (cohomologyOverField k f S.X₂ n))
    (hfin₃ : ∀ n, FiniteDimensional k (cohomologyOverField k f S.X₃ n)) (N : ℕ)
    (hvan₁ : ∀ n, N ≤ n → IsZero (cohomologyOverField k f S.X₁ n))
    (hvan₂ : ∀ n, N ≤ n → IsZero (cohomologyOverField k f S.X₂ n))
    (hvan₃ : ∀ n, N ≤ n → IsZero (cohomologyOverField k f S.X₃ n)) :
    (∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k (cohomologyOverField k f S.X₂ n) : ℤ)) =
      (∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k (cohomologyOverField k f S.X₁ n) : ℤ)) +
        ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k (cohomologyOverField k f S.X₃ n) : ℤ) := by
  obtain ⟨d, hinj, hab, hbc, hca⟩ := exists_cohomologyOverField_longExactSequence k f hS
  have hzero {F : X.Modules} {n : ℕ} (h : IsZero (cohomologyOverField k f F n)) :
      Module.finrank k (cohomologyOverField k f F n) = 0 :=
    have := ModuleCat.subsingleton_of_isZero h
    Module.finrank_zero_of_subsingleton
  exact Module.finsum_alternating_finrank_add_of_exact
    (fun n ↦ (cohomologyOverFieldMap k f S.f n).hom)
    (fun n ↦ (cohomologyOverFieldMap k f S.g n).hom) (fun n ↦ (d n).hom) hab hbc hca hinj N
    (fun n hn ↦ hzero (hvan₁ n hn)) (fun n hn ↦ hzero (hvan₂ n hn))
    fun n hn ↦ hzero (hvan₃ n hn)

/-! ### Degree-zero cohomology is global sections -/

/-- The isomorphism of `H⁰(X, ℱ)` with the global sections of `ℱ`, over `k`. -/
private def cohomologyOverFieldZeroIso (F : X.Modules) :
    cohomologyOverField k f F 0 ≅ (restrictToBase k f).obj ((moduleGlobalSections X).obj F) :=
  (restrictToBase k f).mapIso ((moduleGlobalSections X).rightDerivedZeroIsoSelf.app F)

/-- The isomorphism `cohomologyOverFieldZeroIso` is natural in the module. -/
private theorem cohomologyOverFieldZeroIso_naturality {F G : X.Modules} (φ : F ⟶ G) :
    cohomologyOverFieldMap k f φ 0 ≫ (cohomologyOverFieldZeroIso k f G).hom
      = (cohomologyOverFieldZeroIso k f F).hom ≫ (restrictToBase k f).map
        ((moduleGlobalSections X).map φ) :=
  ((restrictToBase k f).map_comp (((moduleGlobalSections X).rightDerived 0).map φ)
      ((moduleGlobalSections X).rightDerivedZeroIsoSelf.app G).hom).symm.trans
    ((congrArg (restrictToBase k f).map
        (NatTrans.naturality (moduleGlobalSections X).rightDerivedZeroIsoSelf.hom φ)).trans
      ((restrictToBase k f).map_comp _ _))

/-- The bijection `H⁰(X, ℱ) ≃ Γ(ℱ, ⊤)` of cohomology in degree zero with the global sections. -/
def cohomologyOverFieldZeroEquivSections (F : X.Modules) :
    (cohomologyOverField k f F 0 : Type u) ≃ Γ(F, ⊤) where
  toFun a := (cohomologyOverFieldZeroIso k f F).hom a
  invFun b := (cohomologyOverFieldZeroIso k f F).inv b
  left_inv a := (cohomologyOverFieldZeroIso k f F).hom_inv_id_apply a
  right_inv b := (cohomologyOverFieldZeroIso k f F).inv_hom_id_apply b

/-- Under the bijections with global sections, the map `H⁰(X, φ)` is the map of `φ` on global
sections. -/
theorem cohomologyOverFieldZeroEquivSections_cohomologyOverFieldMap {F G : X.Modules}
    (φ : F ⟶ G) (a : cohomologyOverField k f F 0) :
    cohomologyOverFieldZeroEquivSections k f G (cohomologyOverFieldMap k f φ 0 a)
      = φ.app ⊤ (cohomologyOverFieldZeroEquivSections k f F a) :=
  DFunLike.congr_fun
    (congrArg ConcreteCategory.hom (cohomologyOverFieldZeroIso_naturality k f φ)) a

/-- The isomorphism of `k`-vector spaces of `H⁰(X, ℱ)` with the global sections of `ℱ`, on which `k`
acts through the map on global sections of the structure morphism. -/
def cohomologyOverFieldZeroIsoSections (F : X.Modules) :
    cohomologyOverField k f F 0 ≅
      (ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom).obj
        ((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).obj F) :=
  (show f.appLE ⊤ ⊤ (by simp) = f.appTop from f.appLE_eq_app) ▸ (ModuleCat.restrictScalars
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom).mapIso
    ((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerivedZeroIsoSelf.app F)

/-- The dimension of `H⁰(X, 𝒪_X)` is the dimension of the ring of global functions, as an algebra
over `k` through the structure morphism. -/
theorem finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections :
    letI : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
    Module.finrank k (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) 0) =
      Module.finrank k Γ(X, ⊤) :=
  let : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  (cohomologyOverFieldZeroIsoSections k f
    (SheafOfModules.unit X.ringCatSheaf)).toLinearEquiv.finrank_eq

/- Irreducible because its body is a right derived functor, whose unfolding reaches chosen injective
resolutions. -/
attribute [irreducible] cohomologyOverFieldMap

end AlgebraicGeometry
