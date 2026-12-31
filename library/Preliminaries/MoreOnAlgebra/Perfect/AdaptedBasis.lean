/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Bases adapted to the differentials of a complex

A family `βᵢ` in each term `Cⁱ` of a complex and a family `ηᵢ` in each `Cⁱ` are *adapted* if
`d βᵢ₋₁`, `βᵢ` and `ηᵢ` together are a basis of `Cⁱ`. Then `C` is quasi-isomorphic to a complex
whose terms are free on the `ηᵢ`. Over a field such families exist, and `ηᵢ` has `dim Hⁱ(C)`
elements. A basis over the residue field at a prime lifts to a neighbourhood of the prime.

## Main results

* `DCAG.Perfect.finrank_homology_add_finrank_range`: `dim Hʲ + rk dʲ⁻¹ + rk dʲ = dim Cʲ`.
* `DCAG.Perfect.exists_adapted_families`: adapted families over a field.
* `DCAG.Perfect.exists_quasiIso_of_adapted_bases`: the complex on the families `ηᵢ`.
* `DCAG.Perfect.exists_away_bijective_linearCombination`: bases near a prime.
-/

public section

open CategoryTheory Limits TensorProduct

universe u v w

/-- A complex concentrated in degrees `[a, b]` is zero outside `[a, b]`. -/
lemma CochainComplex.isZero_X_of_notMem_Icc {C : Type*} [Category* C] [HasZeroMorphisms C]
    (P : CochainComplex C ℤ) (a b : ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b] {i : ℤ}
    (hi : i ∉ Set.Icc a b) : IsZero (P.X i) := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hi
  exact hi.elim (P.isZero_of_isStrictlyGE a i ·) (P.isZero_of_isStrictlyLE b i ·)

namespace DCAG.Perfect

/-! ### Bases near a prime -/

/-- The map `kⁱ → V` of a family is bijective if and only if the family is a basis. -/
private lemma bijective_linearCombination_iff {k V ι : Type*} [Ring k] [AddCommGroup V] [Module k V]
    (v : ι → V) :
    Function.Bijective (Finsupp.linearCombination k v) ↔
      LinearIndependent k v ∧ Submodule.span k (Set.range v) = ⊤ := by
  rw [Function.Bijective, ← LinearMap.range_eq_top, Finsupp.range_linearCombination]; rfl

section
variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The map `Rⁱ → M` of a family is bijective over a localization `A` of `R` if and only if the
family is a basis over `A`. -/
private lemma bijective_map_linearCombination_iff {ι : Type*} (e : ι → M) (S : Submonoid R)
    (A : Type*)
    [CommRing A] [Algebra R A] [IsLocalization S A] :
    Function.Bijective (IsLocalizedModule.map S (LocalizedModule.mkLinearMap S (ι →₀ R))
        (LocalizedModule.mkLinearMap S M) (Finsupp.linearCombination R e)) ↔
      Function.Bijective (Finsupp.linearCombination A fun i ↦ (1 : A) ⊗ₜ[R] e i) := by
  let l : (ι →₀ R) →ₗ[R] M := Finsupp.linearCombination R e
  let f : (ι →₀ R) →ₗ[R] (ι →₀ A) := Finsupp.mapRange.linearMap (Algebra.linearMap R A)
  let g : M →ₗ[R] A ⊗[R] M := TensorProduct.mk R A M 1
  have hl : IsLocalizedModule.map S f g l =
      (Finsupp.linearCombination A fun i ↦ (1 : A) ⊗ₜ[R] e i).restrictScalars R := by
    refine IsLocalizedModule.linearMap_ext S f g ?_
    rw [IsLocalizedModule.map_comp]
    ext i
    simp [l, f, g]
  have h := congrArg DFunLike.coe (IsLocalizedModule.map_iso_commute S f g l)
  rw [hl] at h
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, LinearMap.coe_restrictScalars] at h
  rw [← (IsLocalizedModule.iso S f).bijective.of_comp_iff, h,
    Function.Bijective.of_comp_iff' (IsLocalizedModule.iso S g).bijective]

variable (p : Ideal R) [p.IsPrime] [Module.FinitePresentation R M]

/-- A map from a finite to a finitely presented module that is bijective at the prime `p` is
bijective after inverting an element outside `p`. -/
private lemma exists_away_bijective_map {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Finite R N] (l : N →ₗ[R] M)
    (h : Function.Bijective (IsLocalizedModule.map p.primeCompl
      (LocalizedModule.mkLinearMap p.primeCompl N) (LocalizedModule.mkLinearMap p.primeCompl M)
      l)) :
    ∃ g ∉ p, ∀ t, g ∣ t → Function.Bijective (IsLocalizedModule.map (.powers t)
      (LocalizedModule.mkLinearMap (.powers t) N) (LocalizedModule.mkLinearMap (.powers t) M) l) :=
  exists_bijective_map_powers p.primeCompl _ _ l h

variable [Module.Flat (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] M)]

/-- Let `M` be a finitely presented module that is flat at the prime `p`. A family in `M` that is a
basis over the residue field at `p` is a basis over the local ring at `p`. -/
private lemma bijective_linearCombination_atPrime {ι : Type*} (e : ι → M)
    (h : Function.Bijective
      (Finsupp.linearCombination p.ResidueField fun i ↦ (1 : p.ResidueField) ⊗ₜ[R] e i)) :
    Function.Bijective (Finsupp.linearCombination (Localization.AtPrime p)
      fun i ↦ (1 : Localization.AtPrime p) ⊗ₜ[R] e i) := by
  let c := AlgebraTensorModule.cancelBaseChange R (Localization.AtPrime p) p.ResidueField
    p.ResidueField M
  have hc : c ∘ (Finsupp.linearCombination p.ResidueField fun i ↦ (1 : p.ResidueField) ⊗ₜ
      ((1 : Localization.AtPrime p) ⊗ₜ[R] e i)) =
      Finsupp.linearCombination p.ResidueField fun i ↦ (1 : p.ResidueField) ⊗ₜ[R] e i := by
    ext x
    simp [Finsupp.linearCombination_apply, Finsupp.sum, c]
  have h' := (Function.Bijective.of_comp_iff' c.bijective _).1 (hc ▸ h)
  rw [bijective_linearCombination_iff] at h' ⊢
  have := h'.1.finite
  have hl := (Module.IsLocalRing.linearCombination_bijective_of_flat (R := Localization.AtPrime p)
    (fun i : ULift.{u} ι ↦ (1 : Localization.AtPrime p) ⊗ₜ[R] e i.down)
    ((bijective_linearCombination_iff _).2 ⟨h'.1.comp _ ULift.down_injective, ?_⟩))
  · rw [bijective_linearCombination_iff] at hl
    refine ⟨hl.1.comp ULift.up ULift.up_injective, ?_⟩
    exact (congrArg _ (ULift.down_surjective.range_comp
      fun i : ι ↦ (1 : Localization.AtPrime p) ⊗ₜ[R] e i).symm).trans hl.2
  · exact (congrArg _ (ULift.down_surjective.range_comp _)).trans h'.2

/-- Let `M` be a finitely presented module that is flat at the prime `p`. A family in `M` that is a
basis over the residue field at `p` is a basis after inverting an element outside `p`. -/
lemma exists_away_bijective_linearCombination {ι : Type*} [Finite ι] (e : ι → M)
    (h : Function.Bijective
      (Finsupp.linearCombination p.ResidueField fun i ↦ (1 : p.ResidueField) ⊗ₜ[R] e i)) :
    ∃ g ∉ p, ∀ t, g ∣ t → Function.Bijective (Finsupp.linearCombination (Localization.Away t)
      fun i ↦ (1 : Localization.Away t) ⊗ₜ[R] e i) := by
  have hb := (bijective_map_linearCombination_iff e p.primeCompl (Localization.AtPrime p)).2
    (bijective_linearCombination_atPrime p e h)
  obtain ⟨r, hr, H⟩ := exists_away_bijective_map p _ hb
  exact ⟨r, hr, fun t ht ↦ (bijective_map_linearCombination_iff e (.powers t) _).1 (H t ht)⟩
end

/-! ### Adapted families over a field -/

section Field

/-- From a family with values in a finite-dimensional space one can choose a finite basis of its
span. -/
private lemma exists_fin_linearIndependent {k V M : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] (v : M → V) : ∃ (n : ℕ) (a : Fin n → M), LinearIndependent k (v ∘ a) ∧
      Submodule.span k (Set.range (v ∘ a)) = Submodule.span k (Set.range v) := by
  obtain ⟨κ, a, -, hs, hli⟩ := exists_linearIndependent' k v
  have := hli.finite
  have := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, a ∘ e, hli.comp e e.injective, ?_⟩
  rw [← hs, ← Function.comp_assoc, e.surjective.range_comp]

variable {k : Type u} [Field k]

/-- A family whose image under `f` is a basis of the image of `f` has as many elements as the rank
of `f`. -/
private lemma eq_finrank_range_of_linearIndependent {V W M : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) {ι : M → V}
    (hι : Submodule.span k (Set.range ι) = ⊤) {m : ℕ} {β : Fin m → M}
    (hβ : LinearIndependent k ((f ∘ ι) ∘ β)) (hs : Submodule.span k (Set.range ((f ∘ ι) ∘ β)) =
      Submodule.span k (Set.range (f ∘ ι))) : m = Module.finrank k f.range := by
  have := finrank_span_eq_card hβ
  rw [hs, Set.range_comp, Fintype.card_fin] at this
  rw [← this, LinearMap.range_eq_map, ← hι, Submodule.map_span]

/-- A family that spans `V` modulo the span of `v` spans `V` together with `v`. -/
private lemma span_range_sumElim_eq_top {V M κ κ' : Type*} [AddCommGroup V] [Module k V] {ι : M → V}
    (hι : Submodule.span k (Set.range ι) = ⊤) (v : κ → V) (η : κ' → M)
    (h : Submodule.span k (Set.range (((Submodule.span k (Set.range v)).mkQ ∘ ι) ∘ η)) =
      Submodule.span k (Set.range ((Submodule.span k (Set.range v)).mkQ ∘ ι))) :
    Submodule.span k (Set.range (Sum.elim v (ι ∘ η))) = ⊤ := by
  rw [Set.Sum.elim_range, Submodule.span_union, ← Submodule.map_mkQ_eq_top, Submodule.map_span,
    ← Set.range_comp, ← Function.comp_assoc]
  refine h.trans ?_
  rw [Set.range_comp, ← Submodule.map_span, hι, Submodule.map_top, Submodule.range_mkQ]

/-- The dimension of a term of a complex of finite-dimensional vector spaces is that of the homology
plus the ranks of the two differentials. -/
theorem finrank_homology_add_finrank_range (C : CochainComplex (ModuleCat.{v} k) ℤ)
    (i j l : ℤ) (hij : i + 1 = j) (hjl : j + 1 = l) [Module.Finite k (C.X j)] :
    Module.finrank k (C.homology j) + Module.finrank k (C.d i j).hom.range +
      Module.finrank k (C.d j l).hom.range = Module.finrank k (C.X j) := by
  let T := C.sc' i j l
  have : Module.Finite k T.X₂ := ‹Module.Finite k (C.X j)›
  have h₁ : Module.finrank k (C.homology j) =
      Module.finrank k (LinearMap.ker T.g.hom ⧸ LinearMap.range T.moduleCatToCycles) :=
    (ShortComplex.homologyMapIso (C.isoSc' i j l (by simp [← hij]) (by simp [hjl])) ≪≫
      T.moduleCatHomologyIso).toLinearEquiv.finrank_eq
  have h₂ : (T.moduleCatToCycles.range).map (LinearMap.ker T.g.hom).subtype = T.f.hom.range :=
    (LinearMap.range_comp _ _).symm
  have h₃ := (T.moduleCatToCycles.range).finrank_quotient_add_finrank
  have h₄ := T.g.hom.finrank_range_add_finrank_ker
  have h₅ := Submodule.finrank_map_subtype_eq (LinearMap.ker T.g.hom) T.moduleCatToCycles.range
  rw [h₂] at h₅
  change _ + Module.finrank k T.f.hom.range + Module.finrank k T.g.hom.range = Module.finrank k T.X₂
  lia

/-- If the families `βᵢ` give bases of the images of the differentials, then `d βᵢ` and `βᵢ₊₁` are
completed to a basis of the term of degree `i + 1` by as many elements as its homology has
dimensions. -/
private theorem exists_adapted_family (V : CochainComplex (ModuleCat.{v} k) ℤ)
    [∀ i, Module.Finite k (V.X i)] {M : ℤ → Type w} (ι : ∀ i, M i → V.X i)
    (hι : ∀ i, Submodule.span k (Set.range (ι i)) = ⊤) {m : ℤ → ℕ} {β : ∀ i, Fin (m i) → M i}
    (hβ : ∀ i, LinearIndependent k ((V.d i (i + 1) ∘ ι i) ∘ β i))
    (hsβ : ∀ i, Submodule.span k (Set.range ((V.d i (i + 1) ∘ ι i) ∘ β i)) =
      Submodule.span k (Set.range (V.d i (i + 1) ∘ ι i))) (i : ℤ) :
    ∃ η : Fin (Module.finrank k (V.homology (i + 1))) → M (i + 1),
      Function.Bijective (Finsupp.linearCombination k (Sum.elim (Sum.elim
        (V.d i (i + 1) ∘ ι i ∘ β i) (ι (i + 1) ∘ β (i + 1))) (ι (i + 1) ∘ η))) := by
  set j := i + 1
  have hker (a : Fin (m i)) : (V.d i j (ι i (β i a))) ∈ LinearMap.ker (V.d j (j + 1)).hom :=
    ConcreteCategory.congr_hom (V.d_comp_d i j (j + 1)) (ι i (β i a))
  have h₀ : LinearIndependent k (Sum.elim (V.d i j ∘ ι i ∘ β i) (ι j ∘ β j)) :=
    LinearIndependent.sumElim_of_quotient (M' := LinearMap.ker (V.d j (j + 1)).hom)
      (f := fun a ↦ ⟨_, hker a⟩) (.of_comp (Submodule.subtype _) (hβ i)) _
      (.of_comp ((LinearMap.ker (V.d j (j + 1)).hom).liftQ (V.d j (j + 1)).hom le_rfl) (hβ j))
  let N := Submodule.span k (Set.range (Sum.elim (V.d i j ∘ ι i ∘ β i) (ι j ∘ β j)))
  obtain ⟨n, η, hη, hsη⟩ := exists_fin_linearIndependent (k := k) (N.mkQ ∘ ι j)
  have h₁ := LinearIndependent.sumElim_of_quotient (M' := N)
    (f := fun a ↦ ⟨_, Submodule.subset_span ⟨a, rfl⟩⟩) (.of_comp N.subtype h₀) _ hη
  have h₂ := span_range_sumElim_eq_top (hι j) _ η hsη
  obtain rfl : n = Module.finrank k (V.homology j) := by
    have e := Module.finrank_eq_card_basis (Module.Basis.mk h₁ h₂.ge)
    simp only [Fintype.card_sum, Fintype.card_fin] at e
    have a₁ : m i = Module.finrank k (V.d i j).hom.range :=
      eq_finrank_range_of_linearIndependent _ (hι i) (hβ i) (hsβ i)
    have a₂ := eq_finrank_range_of_linearIndependent (V.d j (j + 1)).hom (hι j) (hβ j) (hsβ j)
    have a₃ := finrank_homology_add_finrank_range V i j (j + 1) rfl rfl
    lia
  exact ⟨η, (bijective_linearCombination_iff _).2 ⟨h₁, h₂⟩⟩

/-- The terms of a complex of finite-dimensional vector spaces have bases adapted to the
differentials, whose elements are images under given maps with spanning images. -/
theorem exists_adapted_families (V : CochainComplex (ModuleCat.{v} k) ℤ)
    [∀ i, Module.Finite k (V.X i)]
    {M : ℤ → Type w} (ι : ∀ i, M i → V.X i) (hι : ∀ i, Submodule.span k (Set.range (ι i)) = ⊤) :
    ∃ (m : ℤ → ℕ) (β : ∀ i, Fin (m i) → M i)
      (η : ∀ i, Fin (Module.finrank k (V.homology i)) → M i), ∀ i j, i + 1 = j →
        Function.Bijective (Finsupp.linearCombination k
          (Sum.elim (Sum.elim (V.d i j ∘ ι i ∘ β i) (ι j ∘ β j)) (ι j ∘ η j))) := by
  suffices ∃ (m : ℤ → ℕ) (β : ∀ i, Fin (m i) → M i), ∀ i j, i + 1 = j →
      ∃ η : Fin (Module.finrank k (V.homology j)) → M j,
        Function.Bijective (Finsupp.linearCombination k
          (Sum.elim (Sum.elim (V.d i j ∘ ι i ∘ β i) (ι j ∘ β j)) (ι j ∘ η))) by
    obtain ⟨m, β, h⟩ := this
    choose η hη using fun j ↦ h (j - 1) j (by lia)
    refine ⟨m, β, η, fun i j hij ↦ ?_⟩
    obtain rfl : i = j - 1 := by lia
    exact hη j
  choose m β hβ hsβ using fun i ↦ exists_fin_linearIndependent (k := k) (V.d i (i + 1) ∘ ι i)
  exact ⟨m, β, fun i j hij ↦ hij ▸ exists_adapted_family V ι hι hβ hsβ i⟩

end Field

/-! ### The complex on the remaining basis elements -/

variable {S : Type u} [Ring S]

/-- A surjective map of complexes is a quasi-isomorphism if every cycle in its kernel is the
boundary of an element of its kernel. -/
private lemma quasiIso_of_surjective_of_exact_ker {C Q : CochainComplex (ModuleCat.{v} S) ℤ}
    (π : C ⟶ Q)
    (hπ : ∀ i, Function.Surjective (π.f i))
    (h : ∀ i j, i + 1 = j → ∀ x : C.X j, π.f j x = 0 → C.d j (j + 1) x = 0 →
      ∃ y : C.X i, π.f i y = 0 ∧ C.d i j y = x) : QuasiIso π := by
  have (i : ℤ) : Epi (π.f i) := (ModuleCat.epi_iff_surjective _).2 (hπ i)
  have : Epi π := HomologicalComplex.epi_of_epi_f _ inferInstance
  let T := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
  have hT : T.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π) }
  have hi (i : ℤ) := hT.map_of_exact (HomologicalComplex.eval _ _ i)
  have hinj (i : ℤ) := (ModuleCat.mono_iff_injective _).1 (hi i).mono_f
  have hex (i : ℤ) := (ShortComplex.moduleCat_exact_iff _).1 (hi i).exact
  have hK : T.X₁.Acyclic := fun j ↦ by
    rw [T.X₁.exactAt_iff' (j - 1) j (j + 1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hd (i j) (y : T.X₁.X i) : T.f.f j (T.X₁.d i j y) = C.d i j (T.f.f i y) :=
      (ConcreteCategory.congr_hom (T.f.comm i j) y).symm
    obtain ⟨y, hy, hyx⟩ := h (j - 1) j (by lia) (T.f.f j x)
      (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom T.zero j) x)
      ((hd _ _ _).symm.trans ((congrArg _ hx).trans (map_zero _)))
    obtain ⟨z, rfl⟩ := hex (j - 1) y hy
    exact ⟨z, hinj j ((hd _ _ z).trans hyx)⟩
  refine ⟨fun i ↦ ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Mono (HomologicalComplex.homologyMap π i) :=
    (hT.homology_exact₂ i).mono_g ((hK i).isZero_homology.eq_of_src _ _)
  have : Epi (HomologicalComplex.homologyMap π i) :=
    (hT.homology_exact₃ i (i + 1) rfl).epi_f ((hK (i + 1)).isZero_homology.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Let `pᵢ : Cᵢ → Nᵢ` be surjective maps whose kernels form an exact subcomplex. Then the `Nᵢ` form
a complex and `p` is a quasi-isomorphism onto it. -/
private lemma exists_quasiIso_of_surjective (C : CochainComplex (ModuleCat.{v} S) ℤ)
    (N : ℤ → ModuleCat.{v} S) (p : ∀ i, C.X i ⟶ N i) (hp : ∀ i, Function.Surjective (p i))
    (h₁ : ∀ i x, p i x = 0 → p (i + 1) (C.d i (i + 1) x) = 0)
    (h₂ : ∀ i j, i + 1 = j → ∀ x : C.X j, p j x = 0 → C.d j (j + 1) x = 0 →
      ∃ y : C.X i, p i y = 0 ∧ C.d i j y = x) :
    ∃ (Q : CochainComplex (ModuleCat.{v} S) ℤ) (π : C ⟶ Q), QuasiIso π ∧ Q.X = N := by
  have hq (i : ℤ) : ∃ q : N i ⟶ N (i + 1), p i ≫ q = C.d i (i + 1) ≫ p (i + 1) := by
    refine ⟨ModuleCat.ofHom ((LinearMap.ker (p i).hom).liftQ (C.d i (i + 1) ≫ p (i + 1)).hom
      (fun x hx ↦ h₁ i x hx) ∘ₗ ((p i).hom.quotKerEquivOfSurjective (hp i)).symm.toLinearMap), ?_⟩
    ext x
    have : ((p i).hom.quotKerEquivOfSurjective (hp i)).symm (p i x) = Submodule.Quotient.mk x :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    simp [this]
  choose q hq using hq
  have (i : ℤ) : Epi (p i) := (ModuleCat.epi_iff_surjective _).2 (hp i)
  have hqq (i : ℤ) : q i ≫ q (i + 1) = 0 := by
    rw [← cancel_epi (p i), reassoc_of% (hq i), hq, C.d_comp_d_assoc, zero_comp, comp_zero]
  let Q := CochainComplex.of N q hqq
  let π : C ⟶ Q := { f := p, comm' := by
                        rintro i _ rfl
                        dsimp only [Q]
                        rw [CochainComplex.of_d]
                        exact hq i }
  exact ⟨Q, π, quasiIso_of_surjective_of_exact_ker π hp h₂, rfl⟩

section
variable {M : Type*} [AddCommGroup M] [Module S M]

/-- The projection of a free module onto the span of a part of its basis. -/
private lemma exists_proj {ι : Type*} {κ : Type} [Finite κ] (e : ι → M) (η : κ → M)
    (h : Function.Bijective (Finsupp.linearCombination S (Sum.elim e η))) :
    ∃ p : M →ₗ[S] ULift.{v} (κ → S), Function.Surjective p ∧ (∀ i, p (e i) = 0) ∧
      ∀ x, p x = 0 → x ∈ Submodule.span S (Set.range e) := by
  let l := LinearEquiv.ofBijective _ h
  let q : (ι ⊕ κ →₀ S) →ₗ[S] ULift.{v} (κ → S) :=
    ULift.moduleEquiv.symm.toLinearMap ∘ₗ (Finsupp.linearEquivFunOnFinite S S κ).toLinearMap ∘ₗ
      Finsupp.lcomapDomain Sum.inr Sum.inr_injective
  have hq (x : ι ⊕ κ →₀ S) (i : κ) : (q x).down i = x (Sum.inr i) := rfl
  refine ⟨q ∘ₗ l.symm.toLinearMap, ?_, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · refine Function.Surjective.comp (g := q) (fun y ↦ ?_) l.symm.surjective
    refine ⟨((Finsupp.linearEquivFunOnFinite S S κ).symm y.down).embDomain .inr, ?_⟩
    ext i
    exact (hq _ i).trans (Finsupp.embDomain_apply_self .inr _ i)
  · have : l.symm (e i) = Finsupp.single (Sum.inl i) 1 := by
      rw [LinearEquiv.symm_apply_eq]
      simp [l]
    ext j
    simp [this, hq]
  · obtain ⟨x, rfl⟩ := l.surjective x
    replace hx (i : κ) : x (Sum.inr i) = 0 := by
      rw [← hq x i]
      simpa using congrArg (fun y : ULift.{v} (κ → S) ↦ y.down i) hx
    change Finsupp.linearCombination S _ x ∈ _
    rw [Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    rcases i with i | i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · exact absurd (hx i) (Finsupp.mem_support_iff.1 hi)
end

/-- A complex whose terms have bases adapted to the differentials is quasi-isomorphic to the complex
of the free modules on the remaining basis elements. -/
theorem exists_quasiIso_of_adapted_bases (C : CochainComplex (ModuleCat.{max v u} S) ℤ)
    {m n : ℤ → ℕ}
    (β : ∀ i, Fin (m i) → C.X i) (η : ∀ i, Fin (n i) → C.X i)
    (h : ∀ i j, i + 1 = j → Function.Bijective (Finsupp.linearCombination S
      (Sum.elim (Sum.elim (C.d i j ∘ β i) (β j)) (η j)))) :
    ∃ (Q : CochainComplex (ModuleCat.{max v u} S) ℤ) (π : C ⟶ Q), QuasiIso π ∧
      Q.X = fun i ↦ ModuleCat.of S (ULift.{v} (Fin (n i) → S)) := by
  have hp (j : ℤ) := exists_proj.{u, v} _ _ (h (j - 1) j (by lia))
  choose p hs h₀ hker using hp
  have h₁ (i j : ℤ) (hij : i + 1 = j) (s) : p j (C.d i j (β i s)) = 0 := by
    obtain rfl : i = j - 1 := by lia
    exact h₀ j (Sum.inl s)
  have h₂ (i j : ℤ) (hij : i + 1 = j) (x : C.X j) (hx : p j x = 0) :
      ∃ (a : Fin (m i) → S) (b : Fin (m j) → S),
        x = ∑ s, a s • C.d i j (β i s) + ∑ s, b s • β j s := by
    obtain rfl : i = j - 1 := by lia
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).1 (hker j x hx)
    exact ⟨_, _, by rw [← hc, Fintype.sum_sum_type]; rfl⟩
  have hdd (i j l : ℤ) (x : C.X i) : C.d j l (C.d i j x) = 0 :=
    ConcreteCategory.congr_hom (C.d_comp_d i j l) x
  refine exists_quasiIso_of_surjective C _ (fun i ↦ ModuleCat.ofHom (p i)) hs ?_ ?_
  · intro i x hx
    obtain ⟨a, b, rfl⟩ := h₂ (i - 1) i (by lia) x hx
    simp [hdd, h₁ i (i + 1) rfl]
  · intro i j hij x hx hdx
    obtain ⟨a, b, rfl⟩ := h₂ i j hij x hx
    have hb : b = 0 := by
      have hl := (h j (j + 1) rfl).1
      refine Fintype.linearIndependent_iff.1 ((show LinearIndependent S _ from hl).comp
        (Sum.inl ∘ Sum.inl) (Sum.inl_injective.comp Sum.inl_injective)) b ?_ |> funext
      simpa [hdd] using hdx
    refine ⟨∑ s, a s • β i s, ?_, by simp [hb]⟩
    have h₃ (s : Fin (m i)) : p i (β i s) = 0 := h₀ i (Sum.inr s)
    simp [h₃]

end DCAG.Perfect
