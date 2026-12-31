/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeRegularImmersion/FibreInput.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CommutativeAlgebra.RegularImmersion.SpreadingOut
public import Preliminaries.CommutativeAlgebra.Smooth.RegularRing
public import Preliminaries.CommutativeAlgebra.SyntomicLocus.Algebra
import SchemeTheory.Divisors.Localization

/-!
# Regular sequences on the fibre of a smooth algebra

## Main results

* `DCAG.RingTheory.SpreadingOut.exists_isRegular_fibre_of_smooth_of_syntomic`: let `A ⟶ B` be
  smooth, `A ⟶ C` syntomic, `I` the kernel of a surjection `B ⟶ C` of `A`-algebras, and `q ⊇ I` a
  prime of `B` over `p`. Some elements of `I` form a regular sequence in `B_q / p B_q` that
  generates the image of `I`.

## References

* [Stacks Project, Lemma 31.22.8 (Tag 063W)](https://stacks.math.columbia.edu/tag/063W)
* [Stacks Project, Lemma 37.24.4 (Tag 067T)](https://stacks.math.columbia.edu/tag/067T)
* [Stacks Project, Lemma 10.135.6 (Tag 00SF)](https://stacks.math.columbia.edu/tag/00SF)
* [Stacks Project, Lemma 10.135.3 (Tag 00SH)](https://stacks.math.columbia.edu/tag/00SH)
* [Stacks Project, Lemma 10.138.3 (Tag 07NF)](https://stacks.math.columbia.edu/tag/07NF)
* [Stacks Project, Lemma 10.114.1 (Tag 00TT)](https://stacks.math.columbia.edu/tag/00TT)
* [Stacks Project, Lemma 37.22.2 (Tag 01UG)](https://stacks.math.columbia.edu/tag/01UG)
-/

@[expose] public section

namespace DCAG.RingTheory.SpreadingOut

open RingTheory.Sequence IsLocalRing

open scoped TensorProduct Pointwise

universe u

/-! ### Membership in a quotient, and lifting from the fibre -/

/-- If every element of `R` becomes the image of an element of `B` after multiplication by the image
of an element of `q.primeCompl`, then every element of `I R` becomes the image of an element of `I`.
-/
private lemma exists_mem_of_mem_map {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
    (q : Ideal B) [q.IsPrime] (I : Ideal B)
    (hfrac : ∀ c : R, ∃ s ∈ q.primeCompl, ∃ b : B, algebraMap B R s * c = algebraMap B R b)
    {x : R} (hx : x ∈ I.map (algebraMap B R)) :
    ∃ s ∈ q.primeCompl, ∃ b ∈ I, algebraMap B R b = algebraMap B R s * x := by
  rw [Ideal.map, Ideal.span] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨1, q.primeCompl.one_mem, b, hb, by rw [map_one, one_mul]⟩
  | zero => exact ⟨1, q.primeCompl.one_mem, 0, I.zero_mem, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨s₁, hs₁, b₁, hb₁, h₁⟩ := hy
    obtain ⟨s₂, hs₂, b₂, hb₂, h₂⟩ := hz
    refine ⟨s₁ * s₂, q.primeCompl.mul_mem hs₁ hs₂, s₂ * b₁ + s₁ * b₂,
      I.add_mem (I.mul_mem_left _ hb₁) (I.mul_mem_left _ hb₂), ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, h₁, h₂]
    ring
  | smul c y _ hy =>
    obtain ⟨s, hs, b, hb, h⟩ := hy
    obtain ⟨t, ht, d, hd⟩ := hfrac c
    refine ⟨t * s, q.primeCompl.mul_mem ht hs, d * b, I.mul_mem_left _ hb, ?_⟩
    rw [map_mul, map_mul, h, smul_eq_mul, ← hd]
    ring

/-! ### The fibre of a smooth algebra is a regular local ring -/

/-- If `B` is a smooth `A`-algebra and `q` a prime of `B` over `p`, then `B_q/pB_q` is a regular
local ring ([Stacks, Tag 00TT], [Stacks, Tag 07NF]). The ideal `pB_q` is a separate argument. -/
private lemma isRegularLocalRing_quotient_of_smooth {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.Smooth A B] (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime]
    (hpq : q.comap (algebraMap A B) = p) (K : Ideal (Localization.AtPrime q))
    (hK : p.map (algebraMap A (Localization.AtPrime q)) = K) :
    IsRegularLocalRing (Localization.AtPrime q ⧸ K) := by
  subst hK
  obtain ⟨Q, hQp, hQ⟩ := Ideal.Fiber.exists_comap_includeRight_eq q p hpq
  have := hQp
  subst hQ
  have : IsRegularRing (p.Fiber B) := Algebra.isRegularRing_of_smooth p.ResidueField (p.Fiber B)
  let _ := Localization.AtPrime.algebraOfLiesOver p
    (Q.comap (Algebra.TensorProduct.includeRight : B →ₐ[A] p.Fiber B))
  exact IsRegularLocalRing.of_ringEquiv (Ideal.Fiber.localizationAlgEquivQuotient p Q).toRingEquiv

/-- The image of an extended ideal in a quotient of the extension is the ideal extended directly
to the quotient. -/
private lemma map_map_mk_eq_map {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (J : Ideal R) (K : Ideal S) :
    (J.map (algebraMap R S)).map (Ideal.Quotient.mk K) = J.map (algebraMap R (S ⧸ K)) := by
  rw [Ideal.map_map, ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_eq]

/-! ### Upgrading an isomorphism to the residue field -/

/-- A `P`-algebra isomorphism between two `κ(P)`-algebras compatible with `P` is an isomorphism of
`κ(P)`-algebras, the residue map `P → κ(P)` being surjective. -/
private noncomputable def algEquivResidueField {P : Type*} [CommRing P] [IsLocalRing P]
    {X Y : Type*} [CommRing X] [CommRing Y] [Algebra P X] [Algebra P Y]
    [Algebra (ResidueField P) X] [Algebra (ResidueField P) Y]
    [IsScalarTower P (ResidueField P) X] [IsScalarTower P (ResidueField P) Y]
    (e : X ≃ₐ[P] Y) : X ≃ₐ[ResidueField P] Y :=
  AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun c ↦ by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective c
    rw [← IsLocalRing.ResidueField.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply P (ResidueField P) X,
      ← IsScalarTower.algebraMap_apply P (ResidueField P) Y]
    exact e.commutes x

/-! ### The fibre of a syntomic quotient -/

/-- For an algebra `T` over a local ring `P` and an ideal `J` of `T`, the closed fibre of `T/J` is
the quotient of the closed fibre of `T` by the image of `J`. -/
private noncomputable def closedFibreQuotientEquiv {P T : Type*} [CommRing P] [IsLocalRing P]
    [CommRing T] [Algebra P T] (J : Ideal T) :
    (ResidueField P ⊗[P] (T ⧸ J)) ≃ₐ[P] ((T ⧸ (maximalIdeal P).map (algebraMap P T)) ⧸
      J.map (Ideal.Quotient.mkₐ P ((maximalIdeal P).map (algebraMap P T)))) :=
  let e : ((T ⧸ J) ⧸ (maximalIdeal P).map (algebraMap P (T ⧸ J))) ≃ₐ[P]
      (P ⧸ maximalIdeal P) ⊗[P] (T ⧸ J) :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor _ (maximalIdeal P)).restrictScalars P
  e.symm.trans ((Ideal.quotientEquivAlgOfEq P (map_map_mk_eq_map _ _).symm).trans
    (DoubleQuot.quotQuotEquivCommₐ P J ((maximalIdeal P).map (algebraMap P T))))

section Fibre

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (p : Ideal A) [p.IsPrime]
  (q : Ideal B) [q.IsPrime] (hpq : q.comap (algebraMap A B) = p) (I : Ideal B) (hIq : I ≤ q)
  (P : Type u) [CommRing P] [IsLocalRing P] [Algebra A P] [IsLocalization.AtPrime P p]
  (T : Type u) [CommRing T] [Algebra A T] [Algebra B T] [IsScalarTower A B T]
  [IsLocalization.AtPrime T q] [Algebra P T] [IsScalarTower A P T]

include hpq hIq

/-- Let `B ⧸ I` be syntomic over `A`, let `P` be a local model of `A_p` and `T` one of `B_q`. Then
the closed fibre of `T/IT` over `P` is a complete intersection ([Stacks, Tag 00SF]). -/
private lemma isCompleteIntersection_closedFibre_quotient [Algebra.Syntomic A (B ⧸ I)] :
    IsCompleteIntersection (ResidueField P)
      (ResidueField P ⊗[P] (T ⧸ I.map (algebraMap B T))) := by
  classical
  have : q.LiesOver p := ⟨hpq.symm⟩
  have hq'p : (q.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hIq)
  have hq'q : (q.map (Ideal.Quotient.mk I)).LiesOver q :=
    ⟨.trans (by simpa [← RingHom.ker_eq_comap_bot] using hIq)
      (Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective _).symm⟩
  have : (q.map (Ideal.Quotient.mk I)).LiesOver p :=
    Ideal.LiesOver.trans (q.map (Ideal.Quotient.mk I)) q p
  have : IsLocalization (q.map (Ideal.Quotient.mk I)).primeCompl (T ⧸ I.map (algebraMap B T)) :=
    Ideal.algebraMapSubmonoid_primeCompl_of_liesOver_surjective
      (q.map (Ideal.Quotient.mk I)) q Ideal.Quotient.mk_surjective ▸ inferInstance
  have : IsScalarTower A (B ⧸ I) (T ⧸ I.map (algebraMap B T)) :=
    .of_algebraMap_eq fun a ↦
      congrArg (Ideal.Quotient.mk _) (IsScalarTower.algebraMap_apply A B T a)
  exact (DCAG.SyntomicLocus.isCompleteIntersection_closedFibre_iff p
    (q.map (Ideal.Quotient.mk I)) P _).mpr
      (IsCompleteIntersection.fiber_congr ((q.map (Ideal.Quotient.mk I)).over_def p).symm
        (Algebra.Syntomic.flat_localization_and_isCompleteIntersection_fiber
          (q.map (Ideal.Quotient.mk I))).2)

/-- The extensions of `I ⊆ q` and of the maximal ideal of `A_p` to `B_q` generate a proper ideal. -/
private lemma map_sup_map_maximalIdeal_ne_top :
    I.map (algebraMap B T) ⊔ (maximalIdeal P).map (algebraMap P T) ≠ ⊤ := by
  have : IsLocalRing T := IsLocalization.AtPrime.isLocalRing T q
  refine ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top
    (sup_le (Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      (IsLocalization.AtPrime.to_map_mem_maximal_iff T q x).mpr (hIq hx)) ?_)
  rw [map_maximalIdeal_eq_map_of_isLocalization p]
  refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
  rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply A B T]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff T q _).mpr (hpq.symm ▸ ha :)

/-- Let `I ⊆ q` be an ideal of `B` with `B ⧸ I` syntomic over `A`, let `p = A ∩ q`, let `P` be a
local model of `A_p` and `T` one of `B_q`, and let `T/𝔪_P T` be a regular local ring. Then the ideal
cut out by `I` in `T/𝔪_P T` is generated by a regular sequence ([Stacks, Tag 00SF]). -/
private lemma exists_isRegular_ofList_eq_map_maximalIdeal [Algebra.EssFiniteType A B]
    [Algebra.Syntomic A (B ⧸ I)]
    (hregT : IsRegularLocalRing (T ⧸ (maximalIdeal P).map (algebraMap P T))) :
    ∃ rs : List (T ⧸ (maximalIdeal P).map (algebraMap P T)),
      IsRegular (T ⧸ (maximalIdeal P).map (algebraMap P T)) rs ∧
        Ideal.ofList rs = I.map (algebraMap B (T ⧸ (maximalIdeal P).map (algebraMap P T))) := by
  let _ : Algebra (ResidueField P) (T ⧸ (maximalIdeal P).map (algebraMap P T)) :=
    inferInstanceAs (Algebra (P ⧸ maximalIdeal P) _)
  have : IsScalarTower P (ResidueField P) (T ⧸ (maximalIdeal P).map (algebraMap P T)) :=
    inferInstanceAs (IsScalarTower P (P ⧸ maximalIdeal P) _)
  have : Algebra.EssFiniteType B T := Algebra.EssFiniteType.of_isLocalization T q.primeCompl
  have : Algebra.EssFiniteType A T := Algebra.EssFiniteType.comp A B T
  have : Algebra.EssFiniteType P T := Algebra.EssFiniteType.of_comp A P T
  have : Algebra.EssFiniteType (ResidueField P) (T ⧸ (maximalIdeal P).map (algebraMap P T)) :=
    inferInstanceAs (Algebra.EssFiniteType (P ⧸ maximalIdeal P) _)
  let J := (I.map (algebraMap B T)).map
    (Ideal.Quotient.mkₐ P ((maximalIdeal P).map (algebraMap P T)))
  have hci : IsCompleteIntersection (ResidueField P)
      ((T ⧸ (maximalIdeal P).map (algebraMap P T)) ⧸ J) :=
    (isCompleteIntersection_closedFibre_quotient p q hpq I hIq P T).of_algEquiv
      (algEquivResidueField (closedFibreQuotientEquiv _))
  have : Nontrivial ((T ⧸ (maximalIdeal P).map (algebraMap P T)) ⧸ J) :=
    Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
      map_sup_map_maximalIdeal_ne_top p q hpq I hIq P T <| (Ideal.eq_top_iff_one _).mpr <|
        Ideal.mem_quotient_iff_mem_sup.mp (htop ▸ Submodule.mem_top : Ideal.Quotient.mk _ 1 ∈ J)
  have : IsLocalRing ((T ⧸ (maximalIdeal P).map (algebraMap P T)) ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have h := ((IsCompleteIntersection.tfae.{u, u, u} (ResidueField P) _).out 1 2).mp hci
  obtain ⟨rs, hreg, hker⟩ := h _ inferInstance inferInstance inferInstance inferInstance
    (Ideal.Quotient.mkₐ (ResidueField P) J) Ideal.Quotient.mk_surjective
  exact ⟨rs, hreg, hker.trans (Ideal.mk_ker.trans (map_map_mk_eq_map _ _))⟩

end Fibre

/-- The conclusion of `exists_isRegular_ofList_eq_map_maximalIdeal` for an ideal equal to `𝔪_P T`.
-/
private lemma exists_isRegular_ofList_eq_map_of_ideal_eq {B T : Type*} [CommRing B] [CommRing T]
    [Algebra B T] (I : Ideal B) {K K' : Ideal T} (h : K = K')
    (hex : ∃ rs : List (T ⧸ K), IsRegular (T ⧸ K) rs ∧
      Ideal.ofList rs = I.map (algebraMap B (T ⧸ K))) :
    ∃ rs : List (T ⧸ K'), IsRegular (T ⧸ K') rs ∧
      Ideal.ofList rs = I.map (algebraMap B (T ⧸ K')) := by
  subst h
  exact hex

/-! ### Lifting a regular sequence from the fibre -/

/-- Let `T` be a localization of `B` at `q`, let `K` be an ideal of `T` and let the ideal cut out by
`I` in `T/K` be generated by a regular sequence. Then there are `f_1, …, f_r ∈ I` whose images in
`T/K` form a regular sequence and which generate `I T` modulo `K`. -/
private lemma exists_isRegular_map_le_sup {B T : Type u} [CommRing B] [CommRing T] [Algebra B T]
    (q : Ideal B) [q.IsPrime] [IsLocalization.AtPrime T q] (I : Ideal B) (K : Ideal T)
    (hex : ∃ rs : List (T ⧸ K), IsRegular (T ⧸ K) rs ∧
      Ideal.ofList rs = I.map (algebraMap B (T ⧸ K))) :
    ∃ (r : ℕ) (f : Fin r → B), (∀ i, f i ∈ I) ∧
      IsRegular (T ⧸ K) (List.ofFn fun i ↦ algebraMap B T (f i)) ∧
      I.map (algebraMap B T) ≤ (Ideal.span (Set.range f)).map (algebraMap B T) ⊔ K := by
  obtain ⟨rs, hreg, hrs⟩ := hex
  have hfrac (c : T ⧸ K) :
      ∃ s ∈ q.primeCompl, ∃ b : B, algebraMap B (T ⧸ K) s * c = algebraMap B (T ⧸ K) b := by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj q.primeCompl t
    exact ⟨s, s.2, b, (mul_comm _ _).trans
      ((map_mul (Ideal.Quotient.mk K) _ _).symm.trans (congrArg (Ideal.Quotient.mk K) hbs))⟩
  have key (i : Fin rs.length) : ∃ s ∈ q.primeCompl, ∃ b ∈ I,
      algebraMap B (T ⧸ K) b = algebraMap B (T ⧸ K) s * rs.get i :=
    exists_mem_of_mem_map q I hfrac (hrs ▸ Ideal.subset_span (List.get_mem rs i))
  choose s hs f hf hfeq using key
  have hunit (i) : IsUnit (algebraMap B (T ⧸ K) (s i)) :=
    (IsLocalization.map_units (M := q.primeCompl) T ⟨s i, hs i⟩).map (algebraMap T (T ⧸ K))
  refine ⟨rs.length, f, hf, ?_, Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_⟩
  · rw [← DCAG.AlgebraicGeometry.isRegular_map_algebraMap_iff (T ⧸ K), List.map_ofFn]
    refine DCAG.AlgebraicGeometry.isRegular_of_forall₂_unit_mul (rs := rs)
      (List.forall₂_iff_get.mpr ⟨by simp, fun i h₁ h₂ ↦ ⟨(hunit ⟨i, h₂⟩).unit, ?_⟩⟩) hreg
    rw [List.get_ofFn]
    exact hfeq ⟨i, h₂⟩
  · rw [Ideal.mem_comap, ← Ideal.mem_quotient_iff_mem_sup, map_map_mk_eq_map]
    have hle : Ideal.ofList rs ≤ (Ideal.span (Set.range f)).map (algebraMap B (T ⧸ K)) := by
      refine Ideal.span_le.mpr fun y hy ↦ ?_
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hy
      refine (Ideal.unit_mul_mem_iff_mem _ (hunit i)).mp ?_
      rw [← hfeq i]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
    exact hle (hrs ▸ Ideal.mem_map_of_mem _ hx)

/-! ### The fibre of a syntomic quotient of a smooth algebra -/

/-- Let `A → B` be smooth, `A → C` syntomic, `φ : B → C` a surjection of `A`-algebras and `q` a
prime of `B` containing `I = ker φ`, over `p = A ∩ q`. Then there are `f_1, …, f_r ∈ I` whose images
in `B_q/pB_q` form a regular sequence and which generate `I B_q` modulo `p B_q`. -/
theorem exists_isRegular_fibre_of_smooth_of_syntomic
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra.Smooth A B] [Algebra.Syntomic A C]
    (φ : B →ₐ[A] C) (hφ : Function.Surjective φ)
    (q : Ideal B) [q.IsPrime] (hq : RingHom.ker φ ≤ q) :
    ∃ (r : ℕ) (f : Fin r → B),
      (∀ i, f i ∈ RingHom.ker φ) ∧ (∀ i, f i ∈ q) ∧
      IsRegular
        (Localization.AtPrime q ⧸
          (q.comap (algebraMap A B)).map (algebraMap A (Localization.AtPrime q)))
        (List.ofFn fun i ↦ algebraMap B (Localization.AtPrime q) (f i)) ∧
      (RingHom.ker φ).map (algebraMap B (Localization.AtPrime q)) ≤
        (Ideal.span (Set.range f)).map (algebraMap B (Localization.AtPrime q)) ⊔
          (q.comap (algebraMap A B)).map (algebraMap A (Localization.AtPrime q)) := by
  have : Algebra.Syntomic A (B ⧸ RingHom.ker φ) :=
    DCAG.SyntomicLocus.Algebra.Syntomic.of_algEquiv
      (Ideal.quotientKerAlgEquivOfSurjective hφ).symm
  set p := q.comap (algebraMap A B)
  have : q.LiesOver p := ⟨rfl⟩
  let _ : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver p q
  have hK := map_maximalIdeal_eq_map_of_isLocalization (T := Localization.AtPrime q)
    (P := Localization.AtPrime p) p
  obtain ⟨r, f, hf, hreg, hle⟩ := exists_isRegular_map_le_sup q (RingHom.ker φ) _
    (exists_isRegular_ofList_eq_map_of_ideal_eq (RingHom.ker φ) hK
      (exists_isRegular_ofList_eq_map_maximalIdeal p q rfl (RingHom.ker φ) hq
        (Localization.AtPrime p) (Localization.AtPrime q)
        (isRegularLocalRing_quotient_of_smooth p q rfl _ hK.symm)))
  exact ⟨r, f, hf, fun i ↦ hq (hf i), hreg, hle⟩

end DCAG.RingTheory.SpreadingOut

end
