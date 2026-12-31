/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularImmersion/Algebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Quasiregular
public import Preliminaries.CommutativeAlgebra.Sequence.Regular.Basic
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.SpreadToStandardOpen
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.RegularIsQuasiRegular
public import Preliminaries.CommutativeAlgebra.Flat.RegularSequenceOverBase
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Preliminaries.MoreOnAlgebra.FlatQuotient

/-!
# Relative quasi-regular sequences

## Main results

* `DCAG.RingTheory.RelativeQuasiRegular.isRegular_localization_and_flat_quotients`: a quasi-regular
  sequence in a flat `R`-algebra of finite presentation whose quotient is flat over `R` is regular
  in the local rings, with flat partial quotients.

## References

* [Stacks Project, Tag 063U](https://stacks.math.columbia.edu/tag/063U)
* [Stacks Project, Tag 0CEP](https://stacks.math.columbia.edu/tag/0CEP)
* [Stacks Project, Tag 061S](https://stacks.math.columbia.edu/tag/061S)
* [Stacks Project, Tag 0470](https://stacks.math.columbia.edu/tag/0470)
-/

@[expose] public section

open scoped TensorProduct

namespace DCAG.RingTheory.RelativeQuasiRegular

open RingTheory.Sequence

universe u v

/-- A quasi-regular sequence in `S` whose quotient is flat over `R` has quasi-regular image in the
closed fibre of a flat `S`-algebra `T` over a localization `P` of `R`. -/
private theorem isQuasiRegular_fibre
    {R S P T : Type*} [CommRing R] [CommRing S] [CommRing P] [CommRing T]
    [Algebra R S] [Algebra R P] [Algebra R T] [Algebra P T] [Algebra S T]
    [IsScalarTower R S T] [IsScalarTower R P T] [IsLocalRing P] [Module.Flat S T]
    (U : Submonoid R) [IsLocalization U P] {r : ℕ} (f : Fin r → S)
    (hqr : IsQuasiRegular S (List.ofFn f))
    (hflat : Module.Flat R (S ⧸ Ideal.span (Set.range f))) :
    IsQuasiRegular (T ⧸ (IsLocalRing.maximalIdeal P).map (algebraMap P T))
      (List.ofFn fun i ↦ Ideal.Quotient.mk ((IsLocalRing.maximalIdeal P).map (algebraMap P T))
        (algebraMap S T (f i))) := by
  let K := P ⧸ IsLocalRing.maximalIdeal P
  have h₀ : IsQuasiRegular (S ⊗[R] K) (List.ofFn (KoszulH1.fp (A := R) (A' := K) f)) :=
    (Koszul.quasiRegular_and_h1Regular_baseChange_of_quotient_flat (A := R) (A' := K) f hflat).1
      hqr
  -- `S ⊗ K = K ⊗ S → K ⊗ T` is flat, and the closed fibre is `K ⊗ T`
  let e₁ : S ⊗[R] K ≃ₐ[R] K ⊗[R] S := Algebra.TensorProduct.comm R S K
  let g : K ⊗[R] S →ₐ[K] K ⊗[R] T :=
    Algebra.TensorProduct.lTensor K (IsScalarTower.toAlgHom R S T)
  have hg : g.Flat := (show (IsScalarTower.toAlgHom R S T).Flat from
    (RingHom.flat_algebraMap_iff.mpr ‹Module.Flat S T›)).lTensor K
  let e₂ := Koszul.localizationFiberEquiv (T := T) U (IsLocalRing.maximalIdeal P)
  have h := Koszul.isQuasiRegular_map_of_flat e₂.symm.toRingHom
    (RingHom.Flat.of_bijective e₂.symm.bijective) <|
      Koszul.isQuasiRegular_map_of_flat g.toRingHom hg <|
        Koszul.isQuasiRegular_map_of_flat e₁.toRingHom (RingHom.Flat.of_bijective e₁.bijective) h₀
  have hfe (i : Fin r) : e₂.symm (g (e₁ (KoszulH1.fp (A := R) (A' := K) f i))) =
      Ideal.Quotient.mk _ (algebraMap S T (f i)) := by
    rw [← Koszul.localizationFiberEquiv_symm_tmul_one (U := U)]
    simp [KoszulH1.fp, KoszulH1.inclLeft, e₁, g, e₂]
  rw [List.map_ofFn, List.map_ofFn, List.map_ofFn] at h
  rwa [show (fun i ↦ Ideal.Quotient.mk _ (algebraMap S T (f i))) = _ from
    funext fun i ↦ (hfe i).symm]

/-- A quasi-regular sequence in `S` whose quotient is flat over `R` has regular image in the closed
fibre of a local `R`-algebra `T` over a localization `P` of `R`. -/
theorem isRegular_fibre
    {R S P T : Type*} [CommRing R] [CommRing S] [CommRing P] [CommRing T]
    [Algebra R S] [Algebra R P] [Algebra R T] [Algebra P T] [Algebra S T]
    [IsScalarTower R S T] [IsScalarTower R P T]
    [IsLocalRing P] [IsLocalRing T] [IsLocalHom (algebraMap P T)]
    [Module.Flat S T] [Algebra.EssFiniteType R T]
    (U : Submonoid R) [IsLocalization U P]
    {r : ℕ} (f : Fin r → S)
    (hf : ∀ i, algebraMap S T (f i) ∈ IsLocalRing.maximalIdeal T)
    (hqr : IsQuasiRegular S (List.ofFn f))
    (hflat : Module.Flat R (S ⧸ Ideal.span (Set.range f))) :
    IsRegular (T ⧸ (IsLocalRing.maximalIdeal P).map (algebraMap P T))
      (List.ofFn fun i ↦ algebraMap S T (f i)) := by
  let m := IsLocalRing.maximalIdeal P
  let D := T ⧸ m.map (algebraMap P T)
  let : Field (P ⧸ m) := Ideal.Quotient.field m
  have : IsNoetherianRing ((P ⧸ m) ⊗[R] T) := Algebra.EssFiniteType.isNoetherianRing (P ⧸ m) _
  have : IsNoetherianRing D :=
    isNoetherianRing_of_ringEquiv _ (Koszul.localizationFiberEquiv (T := T) U m).symm
  have : Nontrivial D := Ideal.Quotient.nontrivial_iff.mpr
    (IsLocalRing.map_maximalIdeal_lt_top (algebraMap P T)).ne
  have : IsLocalRing D := .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk (m.map (algebraMap P T))) :=
    .of_surjective _ Ideal.Quotient.mk_surjective
  have hmem (i) : Ideal.Quotient.mk (m.map (algebraMap P T)) (algebraMap S T (f i)) ∈
      IsLocalRing.maximalIdeal D :=
    IsLocalRing.map_maximalIdeal_le (Ideal.Quotient.mk (m.map (algebraMap P T)))
      (Ideal.mem_map_of_mem _ (hf i))
  have hreg := ((Koszul.regular_koszulRegular_h1Regular_quasiRegular_tfae (M := D) _ hmem).2.out
    4 1).mp (isQuasiRegular_fibre U f hqr hflat)
  have hc := (AddEquiv.refl D).isRegular_congr (R := T) (S := D)
    (as := List.ofFn fun i ↦ algebraMap S T (f i))
    (bs := (List.ofFn fun i ↦ algebraMap S T (f i)).map (algebraMap T D))
    (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr
      (fun t _ x ↦ (algebraMap_smul D t x).symm)))
  exact hc.mpr (by rw [List.map_ofFn]; exact hreg)

/-- Let `R → S` be flat and of finite presentation, let `f₁, …, f_r` be a quasi-regular sequence in
`S` whose quotient is flat over `R`, and let `Q` be a prime of `S` that contains it. Then
`f₁, …, f_r` is a regular sequence in `S_Q`, and the quotients `S_Q/(f₁, …, f_i)` are flat over
`R`. -/
theorem isRegular_localization_and_flat_quotients
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [Algebra.FinitePresentation R S]
    {r : ℕ} (f : Fin r → S)
    (hqr : IsQuasiRegular S (List.ofFn f))
    (hflat : Module.Flat R (S ⧸ Ideal.span (Set.range f)))
    (Q : Ideal S) [Q.IsPrime] (hf : ∀ i, f i ∈ Q) :
    IsRegular (Localization.AtPrime Q)
        (List.ofFn fun i ↦ algebraMap S (Localization.AtPrime Q) (f i)) ∧
      ∀ i : ℕ, Module.Flat R
        (Localization.AtPrime Q ⧸
          Ideal.ofList
            ((List.ofFn fun j ↦ algebraMap S (Localization.AtPrime Q) (f j)).take i)) := by
  classical
  let T := Localization.AtPrime Q
  let p := Q.comap (algebraMap R S)
  have : p.IsPrime := Ideal.comap_isPrime _ _
  have : Q.LiesOver p := ⟨rfl⟩
  let P := Localization.AtPrime p
  let : Algebra P T := Localization.AtPrime.algebraOfLiesOver p Q
  have : IsLocalHom (algebraMap P T) :=
    Localization.isLocalHom_localRingHom p Q (algebraMap R S) rfl
  have : Module.Flat P T :=
    (Module.flat_iff_of_isLocalization P p.primeCompl T).mpr inferInstance
  have hreg := isRegular_fibre (P := P) (T := T) p.primeCompl f
    (fun i ↦ (IsLocalization.AtPrime.to_map_mem_maximal_iff T Q (f i)).mpr (hf i)) hqr hflat
  have hess : (algebraMap P T).EssentiallyOfFinitePresentation :=
    Koszul.essentiallyOfFinitePresentation_localization (S := S) p.primeCompl Q.primeCompl
      (by rintro _ ⟨x, hx, rfl⟩; exact hx)
  have he (J : Ideal T) : J • (⊤ : Submodule T T) = J :=
    (Ideal.smul_eq_mul J ⊤).trans (Ideal.mul_top J)
  have hreg' : IsRegular
      (T ⧸ ((IsLocalRing.maximalIdeal P).map (algebraMap P T) • (⊤ : Submodule T T)))
      (List.ofFn fun i ↦ algebraMap S T (f i)) := by
    rwa [he]
  obtain ⟨h1, h2⟩ := Module.Flat.isRegular_and_flat_quotient_ofList_smul_of_isRegular_maximalIdeal
    (R := P) (S := T) (M := T) hess _ hreg'
  refine ⟨h1, fun i ↦ ?_⟩
  have := h2 i
  rw [he] at this
  exact .trans R P _

end DCAG.RingTheory.RelativeQuasiRegular
