/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyRegular/FormalSmoothness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.RingHom.Flat
public import Preliminaries.MoreOnAlgebra.Topological
import Mathlib.RingTheory.LocalRing.Quotient
import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotPow
import Preliminaries.CommutativeAlgebra.AdicCompletion.Quotient
import Preliminaries.CommutativeAlgebra.Flat.AdicFiltration
import Preliminaries.CommutativeAlgebra.LocalRing.AdicCompleteRingEquiv
import Preliminaries.MoreOnAlgebra.GeometricallyRegular.AdicLifting
import Preliminaries.MoreOnAlgebra.GeometricallyRegular.FormallySmoothFlat
import Preliminaries.MoreOnAlgebra.GeometricallyRegular.FormallySmoothLift
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Formally smooth lifts and completed base change

## Main results

* `exists_completeLocal_formallySmooth_lift_with_baseChange`: let `A → A' → B` be local
  homomorphisms of Noetherian local rings, with `A` and `B` complete, `A` and `A'` of the same
  residue field and `B` formally smooth on the special fibre; then `B` receives a formally smooth
  complete local `A`-algebra `C` with the same special fibre, and the completion of `C ⊗ A'` maps
  onto `B`

## Implementation notes

The special fibre of `A' → B` is `ResidueField A' ⊗[A'] B`, and the completed tensor product is the
`AdicCompletion` for the extension of the maximal ideal of `A'`.

## References

* [Stacks Project, Tag 07NS](https://stacks.math.columbia.edu/tag/07NS)
-/

public section

open IsLocalRing
open scoped TensorProduct

universe u v w

/-! ### Completions -/

/-- Let `I` be a finitely generated ideal of `R` such that `R ⧸ I` is a Noetherian complete local
ring.  Then the `I`-adic completion of `R` is a Noetherian complete local ring. -/
private theorem adicCompletion_noetherian_completeLocal {R : Type*} [CommRing R] (I : Ideal R)
    (hI : I.FG) [IsNoetherianRing (R ⧸ I)] [IsLocalRing (R ⧸ I)]
    [IsAdicComplete (maximalIdeal (R ⧸ I)) (R ⧸ I)] :
    ∃ (_ : IsNoetherianRing (AdicCompletion I R)) (_ : IsLocalRing (AdicCompletion I R)),
      IsAdicComplete (maximalIdeal (AdicCompletion I R)) (AdicCompletion I R) := by
  let D := AdicCompletion I R
  let K := I.map (algebraMap R D)
  have : IsNoetherianRing D :=
    (isNoetherianRing_and_isAdicComplete_adicCompletion R I inferInstance hI).1
  have : IsAdicComplete K D := AdicCompletion.isAdicComplete_self I hI
  let e : D ⧸ K ≃+* R ⧸ I :=
    (Ideal.quotEquivOfEq (AdicCompletion.ker_evalOneₐ_eq_map I hI).symm).trans
      (RingHom.quotientKerEquivOfSurjective (AdicCompletion.evalOneₐ_surjective I))
  have : IsLocalRing (D ⧸ K) := e.symm.isLocalRing
  have : IsLocalHom (Ideal.Quotient.mk K) :=
    isLocalHom_of_le_jacobson_bot K (IsAdicComplete.le_jacobson_bot K)
  have : IsLocalRing D := RingHom.domain_isLocalRing (Ideal.Quotient.mk K)
  have : IsAdicComplete (maximalIdeal (D ⧸ K)) (D ⧸ K) :=
    isAdicComplete_maximalIdeal_of_ringEquiv e.symm
  refine ⟨inferInstance, inferInstance, .of_quotient K (maximalIdeal D) ?_⟩
  refine (IsAdicComplete.map_algebraMap_iff (S := D ⧸ K) (maximalIdeal D) (D ⧸ K)).mp ?_
  rwa [Ideal.Quotient.algebraMap_eq,
    map_maximalIdeal_of_surjective (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective]

/-- Let `S` be complete for the extension of a finitely generated ideal `I` of `R`.  If `R → S` is
surjective modulo `I`, then it extends to a surjection from the `I`-adic completion of `R`. -/
private theorem exists_surjective_comp_algebraMap_eq {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (hI : I.FG) (f : R →+* S) [IsAdicComplete (I.map f) S]
    (hf : Function.Surjective ((Ideal.Quotient.mk (I.map f)).comp f)) :
    ∃ q : AdicCompletion I R →+* S,
      q.comp (algebraMap R (AdicCompletion I R)) = f ∧ Function.Surjective q := by
  obtain ⟨q, hq⟩ := AdicCompletion.exists_comp_algebraMap_eq I (I.map f) f Ideal.le_comap_map
  let K := I.map (algebraMap R (AdicCompletion I R))
  have hK : K.map q = I.map f := by rw [Ideal.map_map, hq]
  have : IsAdicComplete K (AdicCompletion I R) := AdicCompletion.isAdicComplete_self I hI
  have : IsHausdorff (K.map q) S := hK.symm ▸ inferInstance
  refine ⟨q, hq, surjective_of_mk_map_comp_surjective (I := K) q ?_⟩
  rw [hK]
  exact fun y ↦ (hf y).elim fun r hr ↦ ⟨algebraMap R _ r,
    (congrArg (Ideal.Quotient.mk (I.map f)) (RingHom.congr_fun hq r)).trans hr⟩

/-- Let `q` extend `f : R → S` to the `I`-adic completion.  If only elements of `I` have their image
in `I S`, then only elements of the extension of `I` have. -/
private theorem mem_map_of_apply_mem_map {R S : Type*} [CommRing R] [CommRing S] {I : Ideal R}
    (hI : I.FG) {f : R →+* S} {q : AdicCompletion I R →+* S}
    (hq : q.comp (algebraMap R (AdicCompletion I R)) = f) (hf : ∀ r, f r ∈ I.map f → r ∈ I)
    {d : AdicCompletion I R} (hd : q d ∈ I.map f) :
    d ∈ I.map (algebraMap R (AdicCompletion I R)) := by
  let K := I.map (algebraMap R (AdicCompletion I R))
  have hmap : K.map q = I.map f := by rw [Ideal.map_map, hq]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ I d)
  have hz : d - algebraMap R _ r ∈ K := by
    rw [show K = _ from (AdicCompletion.ker_evalOneₐ_eq_map I hI).symm, RingHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr hr.symm
  have hzq : q d - f r ∈ I.map f := by
    have h := Ideal.mem_map_of_mem q hz
    rwa [hmap, map_sub, show q (algebraMap R _ r) = f r from RingHom.congr_fun hq r] at h
  have hr : r ∈ I := hf r (by simpa only [sub_sub_cancel] using sub_mem hd hzq)
  simpa only [sub_add_cancel] using add_mem hz (Ideal.mem_map_of_mem (algebraMap R _) hr)

/-- The quotients of an `R`-algebra `S` by the powers of an ideal of `R` are those of its
completion. -/
private theorem exists_quotient_completion_linearEquiv {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (I : Ideal R) (hI : I.FG) (n : ℕ) :
    let D := AdicCompletion (I.map (algebraMap R S)) S
    Nonempty ((D ⧸ (I ^ n • (⊤ : Submodule R D))) ≃ₗ[R ⧸ I ^ n]
      (S ⧸ (I ^ n • (⊤ : Submodule R S)))) := by
  let J := I.map (algebraMap R S)
  let D := AdicCompletion J S
  have hD : ((J ^ n • (⊤ : Submodule S D)).restrictScalars R) =
      I ^ n • (⊤ : Submodule R D) := by
    rw [← Ideal.map_pow, Submodule.restrictScalars_map_smul_eq,
      Submodule.restrictScalars_top]
  have hS : ((J ^ n • (⊤ : Submodule S S)).restrictScalars R) =
      I ^ n • (⊤ : Submodule R S) := by
    rw [← Ideal.map_pow, Submodule.restrictScalars_map_smul_eq,
      Submodule.restrictScalars_top]
  let eD := (Submodule.quotEquivOfEq _ _ hD.symm).trans
    (Submodule.Quotient.restrictScalarsEquiv R (J ^ n • (⊤ : Submodule S D)))
  let eS := (Submodule.quotEquivOfEq _ _ hS.symm).trans
    (Submodule.Quotient.restrictScalarsEquiv R (J ^ n • (⊤ : Submodule S S)))
  let e := eD.trans (((AdicCompletion.quotPowSMulTopEquiv (hI.map _) S n).restrictScalars R).trans
    eS.symm)
  exact ⟨e.extendScalarsOfSurjective Ideal.Quotient.mk_surjective⟩

/-- Let `S` be a flat algebra over a Noetherian ring `R`, and `I` an ideal of `R`.  If the `I`-adic
completion of `S` is a Noetherian local ring, then it is flat over `R`. -/
@[ega "0 7.6.13" "special case"]
private theorem flat_adicCompletion_of_isNoetherian_local {R S : Type*} [CommRing R]
    [IsNoetherianRing R] [CommRing S] [Algebra R S] [Module.Flat R S] (I : Ideal R)
    [IsNoetherianRing (AdicCompletion (I.map (algebraMap R S)) S)]
    [IsLocalRing (AdicCompletion (I.map (algebraMap R S)) S)] :
    Module.Flat R (AdicCompletion (I.map (algebraMap R S)) S) := by
  let D := AdicCompletion (I.map (algebraMap R S)) S
  have hflat (n : ℕ) : Module.Flat (R ⧸ I ^ (n + 1))
      (D ⧸ (I ^ (n + 1) • (⊤ : Submodule R D))) := by
    obtain ⟨e⟩ := exists_quotient_completion_linearEquiv (S := S) I
      I.fg_of_isNoetherianRing (n + 1)
    have : Module.Flat (R ⧸ I ^ (n + 1))
        (S ⧸ (I ^ (n + 1) • (⊤ : Submodule R S))) :=
      Module.Flat.of_linearEquiv
        ((TensorProduct.quotTensorEquivQuotSMul S (I ^ (n + 1))).symm.extendScalarsOfSurjective
          Ideal.Quotient.mk_surjective)
    exact Module.Flat.of_linearEquiv e
  have hK : I.map (algebraMap R D) ≤ maximalIdeal D := by
    have hcomp : IsAdicComplete (I.map (algebraMap R D)) D := by
      rw [show algebraMap R D = (algebraMap S D).comp (algebraMap R S) from
        (IsScalarTower.algebraMap_eq R S D), ← Ideal.map_map]
      exact AdicCompletion.isAdicComplete_self _ (I.fg_of_isNoetherianRing.map _)
    exact (IsAdicComplete.le_jacobson_bot _).trans
      (jacobson_eq_maximalIdeal (R := D) (I := ⊥) bot_ne_top).le
  have : IsLocalization.AtPrime D (maximalIdeal D) :=
    IsLocalization.of_le_isUnit fun x hx ↦ not_not.mp hx
  have : IsLocalizedModule.AtPrime (maximalIdeal D) (LinearMap.id : D →ₗ[D] D) :=
    isLocalizedModule_id _ D D
  exact Module.Flat.of_flat_quotient_pow I D hflat (maximalIdeal D) hK D LinearMap.id

/-- For an algebra `T` over `R` the submodule `I T` is the extension of the ideal `I`. -/
private theorem mem_smul_top_iff_mem_map {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
    {I : Ideal R} {x : T} : x ∈ I • (⊤ : Submodule R T) ↔ x ∈ I.map (algebraMap R T) := by
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]

open Module.Flat in
/-- Let `R` be a local ring, `S` a Noetherian local `R`-algebra and `B` a flat `R`-algebra.  A
homomorphism `S → B` over `R` is injective if only elements of `m_R S` have their image in `m_R B`.
-/
private theorem injective_of_flat_of_comap_maximalIdeal_le
    {R S B : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)]
    [CommRing B] [Algebra R B] [Module.Flat R B] (q : S →ₐ[R] B)
    (hq : ∀ s, q s ∈ (maximalIdeal R).map (algebraMap R B) →
      s ∈ (maximalIdeal R).map (algebraMap R S)) :
    Function.Injective q := by
  refine
    (injective_and_flat_quotient_range_of_injective_mapQ
      (S := S) q.toLinearMap ((injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_)).1
  obtain ⟨s, rfl⟩ := Submodule.mkQ_surjective _ z
  refine (Submodule.Quotient.mk_eq_zero _).mpr (mem_smul_top_iff_mem_map.mpr (hq s ?_))
  exact mem_smul_top_iff_mem_map.mp ((Submodule.Quotient.mk_eq_zero _).mp hz)

/-- A ring which is isomorphic to a quotient of a Noetherian complete local ring by a proper ideal
is a Noetherian complete local ring. -/
private theorem noetherian_completeLocal_of_quotient_equiv {B Q : Type*} [CommRing B]
    [IsNoetherianRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] [CommRing Q]
    {L : Ideal B} (hL : L ≤ maximalIdeal B) (e : B ⧸ L ≃+* Q) :
    ∃ (_ : IsNoetherianRing Q) (_ : IsLocalRing Q), IsAdicComplete (maximalIdeal Q) Q := by
  let p : B →+* Q := e.toRingHom.comp (Ideal.Quotient.mk L)
  have hp : Function.Surjective p := e.surjective.comp Ideal.Quotient.mk_surjective
  have : Nontrivial (B ⧸ L) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hL)
  have : Nontrivial Q := e.symm.toRingHom.domain_nontrivial
  have : IsLocalRing Q := .of_surjective' p hp
  exact ⟨isNoetherianRing_of_surjective B Q p hp, inferInstance,
    isAdicComplete_maximalIdeal_of_surjective p hp⟩

/-- Let `B` be a Noetherian complete local algebra over a Noetherian local ring `R`, and `T` a flat
`R`-algebra with a homomorphism `t : T → B` which is bijective modulo the maximal ideal of `R`.
Then the completion `D` of `T` for the extension of this ideal is a Noetherian complete local ring
which is flat over `R`, and `t` extends to a surjection `D → B`.  It is bijective if `B` is flat
over `R`. -/
private theorem exists_adicCompletion_surjective {R T B : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [CommRing T] [Algebra R T] [Module.Flat R T] [CommRing B] [IsNoetherianRing B]
    [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] [Algebra R B] [IsLocalHom (algebraMap R B)]
    (t : T →ₐ[R] B)
    (e : T ⧸ (maximalIdeal R).map (algebraMap R T) ≃+* B ⧸ (maximalIdeal R).map (algebraMap R B))
    (he : ∀ x, e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (t x)) :
    let D := AdicCompletion ((maximalIdeal R).map (algebraMap R T)) T
    ∃ (q : D →+* B) (_ : IsNoetherianRing D) (_ : IsLocalRing D), q.comp (algebraMap T D) = t ∧
      IsAdicComplete (maximalIdeal D) D ∧ Module.Flat R D ∧ Function.Surjective q ∧
      (Module.Flat R B → Function.Bijective q) := by
  intro D
  let J := (maximalIdeal R).map (algebraMap R T)
  let L := (maximalIdeal R).map (algebraMap R B)
  have hJL : J.map t.toRingHom = L := by rw [Ideal.map_map, t.toRingHom_eq_coe, t.comp_algebraMap]
  have hL : L ≤ maximalIdeal B := map_maximalIdeal_le (algebraMap R B)
  obtain ⟨_, _, _⟩ := noetherian_completeLocal_of_quotient_equiv hL e.symm
  have hJ : J.FG := (maximalIdeal R).fg_of_isNoetherianRing.map _
  obtain ⟨_, _, hD⟩ := adicCompletion_noetherian_completeLocal J hJ
  have : IsAdicComplete (J.map t.toRingHom) B := hJL.symm ▸
    isAdicComplete_of_le_of_fg_of_isAdicComplete hL inferInstance L.fg_of_isNoetherianRing
  obtain ⟨q, hqt, hq⟩ := exists_surjective_comp_algebraMap_eq J hJ t.toRingHom (by
    rw [hJL]
    refine fun z ↦ (Ideal.Quotient.mk_surjective (e.symm z)).imp fun x hx ↦ (he x).symm.trans ?_
    rw [hx, e.apply_symm_apply])
  have hqR (r : R) : q (algebraMap R D r) = algebraMap R B r :=
    (congrArg q (IsScalarTower.algebraMap_apply R T D r)).trans
      ((RingHom.congr_fun hqt _).trans (t.commutes r))
  let q' : D →ₐ[R] B := { q with commutes' := hqR }
  have : IsLocalHom (q'.toRingHom.comp (algebraMap R D)) := q'.comp_algebraMap ▸ inferInstance
  have : IsLocalHom (algebraMap R D) := isLocalHom_of_comp _ q'.toRingHom
  refine ⟨q, inferInstance, inferInstance, hqt, hD,
    flat_adicCompletion_of_isNoetherian_local (S := T) (maximalIdeal R), hq, fun _ ↦
      ⟨injective_of_flat_of_comap_maximalIdeal_le q' fun d hd ↦ ?_, hq⟩⟩
  rw [IsScalarTower.algebraMap_eq R T D, ← Ideal.map_map]
  refine mem_map_of_apply_mem_map hJ hqt (fun x hx ↦ ?_) (hJL ▸ hd)
  rw [hJL] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp (e.injective ((he x).trans
    ((Ideal.Quotient.eq_zero_iff_mem.mpr hx).trans (map_zero e).symm)))

/-! ### Special fibres -/

/-- An isomorphism of the special fibres of `A → C` and `A' → B` over the homomorphism of the
residue fields gives a surjection from `C` to `B` modulo the maximal ideal of `A'`. -/
private theorem exists_quotient_map_of_specialFiber_equiv {A A' B C : Type*} [CommRing A]
    [IsLocalRing A] [CommRing A'] [IsLocalRing A'] [CommRing B] [CommRing C] [Algebra A C]
    [Algebra A' B] (f : A →+* A') [IsLocalHom f]
    (e : ResidueField A ⊗[A] C ≃+* ResidueField A' ⊗[A'] B)
    (he : ∀ x : ResidueField A, e (x ⊗ₜ 1) = ResidueField.map f x ⊗ₜ 1) :
    ∃ ψ : C →+* B ⧸ (maximalIdeal A').map (algebraMap A' B), Function.Surjective ψ ∧
      ψ.comp (algebraMap A C) = (Ideal.Quotient.mk _).comp ((algebraMap A' B).comp f) ∧
      ∀ (y : C) (b : B), ψ y = Ideal.Quotient.mk _ b → e (1 ⊗ₜ y) = 1 ⊗ₜ b := by
  let eB : B ⧸ (maximalIdeal A').map (algebraMap A' B) ≃+* ResidueField A' ⊗[A'] B :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (maximalIdeal A')).toRingEquiv
  have heB (b : B) : eB (Ideal.Quotient.mk _ b) = 1 ⊗ₜ b :=
    Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk B (maximalIdeal A') b
  let i : C →ₐ[A] ResidueField A ⊗[A] C := Algebra.TensorProduct.includeRight
  refine ⟨eB.symm.toRingHom.comp (e.toRingHom.comp i.toRingHom), ?_, RingHom.ext fun r ↦ ?_,
    fun y b h ↦ ?_⟩
  · exact eB.symm.surjective.comp
      (e.surjective.comp (Algebra.TensorProduct.includeRight_surjective C residue_surjective))
  · refine eB.symm_apply_eq.mpr (Eq.trans ?_ (heB _).symm)
    have hi : i (algebraMap A C r) = residue A r ⊗ₜ 1 := i.commutes r
    refine (congrArg e hi).trans ((he _).trans ?_)
    rw [ResidueField.map_residue]
    exact ((Algebra.TensorProduct.includeRight : B →ₐ[A'] ResidueField A' ⊗[A'] B).commutes _).symm
  · exact (eB.symm_apply_eq.mp h).trans (heB b)

/-- Base change along a local homomorphism `A → A'` which is bijective on residue fields does not
change the special fibre. -/
private theorem exists_tensorProduct_quotient_equiv {A A' C : Type*} [CommRing A] [IsLocalRing A]
    [CommRing A'] [IsLocalRing A'] [CommRing C] (f : A →+* A') [IsLocalHom f]
    (hf : Function.Bijective (ResidueField.map f)) [Algebra A C] :
    letI : Algebra A A' := f.toAlgebra
    ∃ e : (C ⊗[A] A') ⧸ (maximalIdeal A').map
        (Algebra.TensorProduct.includeRight (R := A) (A := C) (B := A')).toRingHom ≃+*
          ResidueField A ⊗[A] C,
      ∀ y : C, e (Ideal.Quotient.mk _ (y ⊗ₜ[A] (1 : A'))) = 1 ⊗ₜ[A] y := by
  let : Algebra A A' := f.toAlgebra
  let : Algebra A (ResidueField A') := ((residue A').comp f).toAlgebra
  let ek : ResidueField A ≃ₐ[A] ResidueField A' :=
    { __ := RingEquiv.ofBijective (ResidueField.map f) hf
      commutes' := ResidueField.map_residue f }
  let e₁ := Algebra.TensorProduct.tensorQuotientEquiv (R := A) A A' C (maximalIdeal A')
  let e₂ := Algebra.TensorProduct.congr (AlgEquiv.refl : C ≃ₐ[A] C) ek.symm
  let e₃ := Algebra.TensorProduct.comm A C (ResidueField A)
  refine ⟨e₁.symm.toRingEquiv.trans (e₂.toRingEquiv.trans e₃.toRingEquiv), ?_⟩
  intro y
  change e₃ (e₂ (e₁.symm (Ideal.Quotient.mk _ (y ⊗ₜ[A] (1 : A'))))) = _
  rw [Algebra.TensorProduct.tensorQuotientEquiv_symm_apply_tmul]
  change ek.symm 1 ⊗ₜ[A] y = (1 : ResidueField A) ⊗ₜ[A] y
  rw [map_one]

/-- A homomorphism `t : T → B` over a local ring `R` which agrees with an isomorphism modulo the
maximal ideal on the image of a homomorphism `C → T` which is surjective modulo this ideal agrees
with it everywhere. -/
private theorem quotient_equiv_apply_mk {R C T B : Type*} [CommRing R] [CommRing C] [CommRing T]
    [CommRing B] [Algebra R T] [Algebra R B] {I : Ideal R} (s : C →+* T) (t : T →ₐ[R] B)
    (e : T ⧸ I.map (algebraMap R T) ≃+* B ⧸ I.map (algebraMap R B))
    (hs : Function.Surjective ((Ideal.Quotient.mk (I.map (algebraMap R T))).comp s))
    (he : ∀ y, e (Ideal.Quotient.mk _ (s y)) = Ideal.Quotient.mk _ (t (s y))) (x : T) :
    e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (t x) := by
  obtain ⟨y, hy⟩ := hs (Ideal.Quotient.mk _ x)
  have h : t (s y - x) ∈ I.map (algebraMap R B) := by
    have hle : I.map (algebraMap R T) ≤ (I.map (algebraMap R B)).comap t.toRingHom := by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, t.toRingHom_eq_coe, t.comp_algebraMap]
    exact hle (Ideal.Quotient.eq.mp hy)
  rw [← hy]
  exact (he y).trans (Ideal.Quotient.eq.mpr (map_sub t (s y) x ▸ h))

/-- Let `C → B` be over `A → A'`, bijective on the special fibres, and `A → A'` bijective on residue
fields.  Then `C ⊗ A' → B` is bijective modulo the maximal ideal of `A'`, and `C → B` is surjective
modulo this ideal. -/
private theorem exists_specialFiber_tensorProduct_equiv {A A' B C : Type*} [CommRing A]
    [IsLocalRing A] [CommRing A'] [IsLocalRing A'] [CommRing B] [CommRing C] [Algebra A C]
    [Algebra A' B] (f : A →+* A') [IsLocalHom f] (hf : Function.Bijective (ResidueField.map f))
    (c : C →+* B) (hc : c.comp (algebraMap A C) = (algebraMap A' B).comp f)
    (e : ResidueField A ⊗[A] C ≃+* ResidueField A' ⊗[A'] B) (he : ∀ y, e (1 ⊗ₜ y) = 1 ⊗ₜ c y) :
    letI : Algebra A A' := f.toAlgebra
    letI : Algebra A' (C ⊗[A] A') := Algebra.TensorProduct.rightAlgebra
    ∃ t : C ⊗[A] A' →ₐ[A'] B, (∀ y, t (y ⊗ₜ 1) = c y) ∧
      ∃ e : (C ⊗[A] A') ⧸ (maximalIdeal A').map (algebraMap A' (C ⊗[A] A')) ≃+*
          B ⧸ (maximalIdeal A').map (algebraMap A' B),
        (∀ x, e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (t x)) ∧
        Function.Surjective
          ((Ideal.Quotient.mk ((maximalIdeal A').map (algebraMap A' B))).comp c) := by
  let : Algebra A A' := f.toAlgebra
  let : Algebra A' (C ⊗[A] A') := Algebra.TensorProduct.rightAlgebra
  let : Algebra A B := ((algebraMap A' B).comp f).toAlgebra
  let t₀ : C ⊗[A] A' →ₐ[A] B := Algebra.TensorProduct.lift
    { c with commutes' := RingHom.congr_fun hc }
    { algebraMap A' B with commutes' := fun _ ↦ rfl } fun _ _ ↦ Commute.all _ _
  let t : C ⊗[A] A' →ₐ[A'] B :=
    { t₀ with commutes' := fun r ↦ (show t₀ (1 ⊗ₜ r) = _ by simp [t₀]) }
  have ht (y : C) : t (y ⊗ₜ 1) = c y := show t₀ (y ⊗ₜ 1) = _ by simp [t₀]
  obtain ⟨eT, heT⟩ := exists_tensorProduct_quotient_equiv (C := C) f hf
  let eB : B ⧸ (maximalIdeal A').map (algebraMap A' B) ≃+* ResidueField A' ⊗[A'] B :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (maximalIdeal A')).toRingEquiv
  let e₀ := (eT.trans e).trans eB.symm
  have he₀ (y : C) : e₀ (Ideal.Quotient.mk _ (y ⊗ₜ 1)) = Ideal.Quotient.mk _ (t (y ⊗ₜ 1)) := by
    refine eB.symm_apply_eq.mpr ((congrArg e (heT y)).trans ((he y).trans ?_))
    rw [ht]
    exact (Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk B (maximalIdeal A') _).symm
  have hs : Function.Surjective ((Ideal.Quotient.mk ((maximalIdeal A').map
      (algebraMap A' (C ⊗[A] A')))).comp (algebraMap C (C ⊗[A] A'))) := fun z ↦
    (Algebra.TensorProduct.includeRight_surjective C residue_surjective (eT z)).imp fun y hy ↦
      eT.injective ((heT y).trans hy)
  exact ⟨t, ht, e₀, quotient_equiv_apply_mk (algebraMap C _) t e₀ hs he₀, fun z ↦
    (hs (e₀.symm z)).imp fun y hy ↦ (congrArg (Ideal.Quotient.mk _) (ht y)).symm.trans
      ((he₀ y).symm.trans (e₀.symm_apply_eq.mp hy.symm).symm)⟩

/-! ### Surjectivity and finiteness -/

/-- Let `C → B` be a homomorphism of Noetherian local rings over a surjection `A → A'`, with `C`
complete.  If it is surjective modulo the maximal ideal of `A'`, then it is surjective. -/
private theorem surjective_of_surjective_base_of_surjective_specialFiber {A A' B C : Type*}
    [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A'] [CommRing B] [IsNoetherianRing B]
    [IsLocalRing B] [CommRing C] [IsNoetherianRing C] [IsLocalRing C]
    [IsAdicComplete (maximalIdeal C) C] (f : A →+* A') (g : A' →+* B) [IsLocalHom g] (a : A →+* C)
    [IsLocalHom a] (c : C →+* B) (hc : c.comp a = g.comp f) (hf : Function.Surjective f)
    (hψ : Function.Surjective ((Ideal.Quotient.mk ((maximalIdeal A').map g)).comp c)) :
    Function.Surjective c := by
  let I := (maximalIdeal A).map a
  have : IsAdicComplete I C := isAdicComplete_of_le_of_fg_of_isAdicComplete
    (map_maximalIdeal_le a) inferInstance I.fg_of_isNoetherianRing
  have hmap : I.map c = (maximalIdeal A').map g := by
    rw [Ideal.map_map, hc, ← Ideal.map_map, map_maximalIdeal_of_surjective f hf]
  have : IsHausdorff (I.map c) B := by
    rw [hmap]
    exact IsHausdorff.of_isLocalRing _ B (map_maximalIdeal_lt_top g).ne
  refine surjective_of_mk_map_comp_surjective (I := I) c ?_
  rwa [hmap]

/-- A module which is complete for a positive power of an ideal is complete for the ideal. -/
private theorem isAdicComplete_of_pow {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) (k : ℕ) (hk : 1 ≤ k) [IsAdicComplete (I ^ k) M] :
    IsAdicComplete I M where
  haus' x hx := IsHausdorff.haus' (I := I ^ k) x (fun n ↦ by
    simpa only [pow_mul] using hx (k * n))
  prec' f hf := by
    obtain ⟨l, hl⟩ := IsPrecomplete.prec' (I := I ^ k) (fun n ↦ f (k * n))
      (fun {m n} hmn ↦ by simpa only [pow_mul] using hf (Nat.mul_le_mul_left k hmn))
    refine ⟨l, fun n ↦ ?_⟩
    have hn : n ≤ k * n := by simpa using Nat.mul_le_mul_right n hk
    have hln : f (k * n) ≡ l [SMOD I ^ (k * n) • (⊤ : Submodule R M)] := by
      simpa only [pow_mul] using hl n
    exact (hf hn).trans (hln.mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right hn)))

/-- A finite algebra over a Noetherian complete local ring is complete for each ideal of which a
power lies in the extension of the maximal ideal. -/
private theorem isAdicComplete_of_finite_of_pow_le {R S : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] [CommRing S] [Algebra R S]
    [Module.Finite R S] (J : Ideal S) {k : ℕ} (hk : J ^ k ≤ (maximalIdeal R).map (algebraMap R S)) :
    IsAdicComplete J S := by
  have : IsNoetherianRing S := IsNoetherianRing.of_finite R S
  have : IsAdicComplete (maximalIdeal R) S :=
    isAdicComplete_of_iInf_smul_eq_bot (maximalIdeal R)
      (IsHausdorff.iInf_pow_smul (inferInstance : IsHausdorff (maximalIdeal R) S))
  have hc : IsAdicComplete ((maximalIdeal R).map (algebraMap R S)) S :=
    (IsAdicComplete.map_algebraMap_iff (S := S) (maximalIdeal R) S).mpr inferInstance
  have : IsAdicComplete (J ^ (k + 1)) S :=
    isAdicComplete_of_le_of_fg_of_isAdicComplete
      ((Ideal.pow_le_pow_right (Nat.le_succ k)).trans hk) hc
      (J ^ (k + 1)).fg_of_isNoetherianRing
  exact isAdicComplete_of_pow J (k + 1) (by lia)

/-- For a finite homomorphism `A → A'` of local rings a power of the maximal ideal of `A'` lies in
the extension of that of `A`. -/
private theorem exists_maximalIdeal_pow_le_map {A A' : Type*} [CommRing A] [IsLocalRing A]
    [CommRing A'] [IsLocalRing A'] [Algebra A A'] [Module.Finite A A'] :
    ∃ k, maximalIdeal A' ^ k ≤ (maximalIdeal A).map (algebraMap A A') := by
  have : IsArtinianRing (ResidueField A ⊗[A] A') := IsArtinianRing.of_finite (ResidueField A) _
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor A' (maximalIdeal A)
  have : IsArtinianRing (A' ⧸ (maximalIdeal A).map (algebraMap A A')) :=
    e.symm.surjective.isArtinianRing (H := this)
  exact exists_maximalIdeal_pow_le_of_isArtinianRing_quotient _

/-- Let `C → B` be a homomorphism of Noetherian local rings over a finite homomorphism `A → A'` of
local rings, with `C` complete.  If it is surjective modulo the maximal ideal of `A'`, then it is
finite. -/
private theorem finite_of_finite_base_of_surjective_specialFiber {A A' B C : Type*} [CommRing A]
    [IsLocalRing A] [CommRing A'] [IsLocalRing A'] [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    [CommRing C] [IsNoetherianRing C] [IsLocalRing C] [IsAdicComplete (maximalIdeal C) C]
    (f : A →+* A') (g : A' →+* B) [IsLocalHom g] (a : A →+* C) [IsLocalHom a] (c : C →+* B)
    (hc : c.comp a = g.comp f) (hf : f.Finite)
    (hψ : Function.Surjective ((Ideal.Quotient.mk ((maximalIdeal A').map g)).comp c)) :
    c.Finite := by
  let : Algebra A A' := f.toAlgebra
  let : Algebra A C := a.toAlgebra
  let : Algebra A B := (g.comp f).toAlgebra
  have : Module.Finite A A' := hf
  let i : A' →+* C ⊗[A] A' := Algebra.TensorProduct.includeRight.toRingHom
  let t : C ⊗[A] A' →ₐ[A] B := Algebra.TensorProduct.lift
    { c with commutes' := RingHom.congr_fun hc } { g with commutes' := fun _ ↦ rfl }
    fun _ _ ↦ Commute.all _ _
  have htC (y : C) : t (algebraMap C _ y) = c y := by simp [t]
  have htA' : t.toRingHom.comp i = g := RingHom.ext fun x ↦ by simp [t, i]
  let J := (maximalIdeal A').map i
  obtain ⟨k, hk⟩ := exists_maximalIdeal_pow_le_map (A := A) (A' := A')
  have hbase : i.comp f = (algebraMap C _).comp a :=
    RingHom.ext fun r ↦ (Algebra.TensorProduct.tmul_one_eq_one_tmul r).symm
  have hpow : J ^ k ≤ (maximalIdeal C).map (algebraMap C _) := by
    rw [← Ideal.map_pow]
    refine (Ideal.map_mono hk).trans ?_
    rw [Ideal.map_map, show i.comp (algebraMap A A') = _ from hbase, ← Ideal.map_map]
    exact Ideal.map_mono (map_maximalIdeal_le a)
  have : IsAdicComplete J (C ⊗[A] A') := isAdicComplete_of_finite_of_pow_le J hpow
  have hJ : J.map t.toRingHom = (maximalIdeal A').map g := by rw [Ideal.map_map, htA']
  have : IsHausdorff (J.map t.toRingHom) B :=
    hJ.symm ▸ IsHausdorff.of_isLocalRing _ B (map_maximalIdeal_lt_top g).ne
  have ht : Function.Surjective t.toRingHom := by
    refine surjective_of_mk_map_comp_surjective (I := J) t.toRingHom ?_
    rw [hJ]
    exact fun z ↦ (hψ z).elim fun y hy ↦
      ⟨algebraMap C _ y, (congrArg (Ideal.Quotient.mk _) (htC y)).trans hy⟩
  rw [← show t.toRingHom.comp (algebraMap C _) = c from RingHom.ext htC]
  exact (RingHom.Finite.of_surjective _ ht).comp (RingHom.finite_algebraMap.mpr inferInstance)

/-! ### The lift -/

/-- Let the residue field of `A` be isomorphic to `k'`, and `F` a Noetherian complete local algebra
over `k'` which is formally smooth for the topology of the maximal ideal.  Then `F` is the special
fibre of a formally smooth complete local `A`-algebra. -/
private theorem exists_completeLocal_lift_of_bijective {A : Type u} {k' : Type v} {F : Type w}
    [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [Field k']
    [CommRing F] [IsNoetherianRing F] [IsLocalRing F] [IsAdicComplete (maximalIdeal F) F]
    [Algebra k' F] (φ : ResidueField A →+* k') (hφ : Function.Bijective φ)
    (hF : RingHom.FormallySmoothNAdic.{max u w} (algebraMap k' F) (maximalIdeal F)) :
    ∃ (C : Type (max u w)) (_ : CommRing C) (_ : IsNoetherianRing C) (_ : IsLocalRing C)
      (_ : IsAdicComplete (maximalIdeal C) C) (a : A →+* C) (_ : IsLocalHom a),
      RingHom.FormallySmoothNAdic.{max u w} a (maximalIdeal C) ∧
        letI : Algebra A C := a.toAlgebra
        ∃ e : ResidueField A ⊗[A] C ≃+* F, ∀ x, e (x ⊗ₜ 1) = algebraMap k' F (φ x) := by
  let : Algebra (ResidueField A) F := ((algebraMap k' F).comp φ).toAlgebra
  obtain ⟨C, _, _, _, _, a, _, ha, ⟨e⟩⟩ :=
    exists_completeLocal_formallySmooth_lift (A := A) (B := F) (hF.comp_of_bijective hφ)
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, a, inferInstance, ha,
    e.toRingEquiv, e.commutes⟩

/-- Let `A → A' → B` be local homomorphisms of local rings, with `A` and `B` Noetherian and
complete, such that `A` and `A'` have the same residue field, and let the special fibre of `B` be
formally smooth.  Then there is a formally smooth complete local `A`-algebra `C` with the same
special fibre and a local homomorphism to `B`. -/
private theorem exists_completeLocal_lift_with_local_map
    {A : Type u} {A' : Type v} {B : Type w}
    [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A]
    [CommRing A'] [IsLocalRing A']
    [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B]
    (f : A →+* A') [IsLocalHom f]
    (g : A' →+* B) [IsLocalHom g]
    (hf : Function.Bijective (ResidueField.map f))
    (hB : letI : Algebra A' B := g.toAlgebra
      RingHom.FormallySmoothNAdic.{max u v w}
        (algebraMap (ResidueField A') (ResidueField A' ⊗[A'] B))
        (maximalIdeal (ResidueField A' ⊗[A'] B))) :
    ∃ (C : Type (max u v w)) (_ : CommRing C) (_ : IsNoetherianRing C)
      (_ : IsLocalRing C) (_ : IsAdicComplete (maximalIdeal C) C)
      (a : A →+* C) (_ : IsLocalHom a)
      (c : C →+* B) (_ : IsLocalHom c),
      c.comp a = g.comp f ∧
      RingHom.FormallySmoothNAdic.{max u v w} a (maximalIdeal C) ∧
      (letI : Algebra A A' := f.toAlgebra
       letI : Algebra A' B := g.toAlgebra
       letI : Algebra A C := a.toAlgebra
       letI : Algebra (ResidueField A) (ResidueField A') := (ResidueField.map f).toAlgebra
       ∃ e : (ResidueField A ⊗[A] C) ≃ₐ[ResidueField A]
           (ResidueField A' ⊗[A'] B),
         (∀ x : ResidueField A,
           e (Algebra.TensorProduct.includeLeft (R := A) (S := ResidueField A)
             (A := ResidueField A) (B := C) x) =
             Algebra.TensorProduct.includeLeft (R := A') (S := ResidueField A')
               (A := ResidueField A') (B := B) (ResidueField.map f x)) ∧
         (∀ y : C,
           e (Algebra.TensorProduct.includeRight (R := A)
             (A := ResidueField A) (B := C) y) =
           Algebra.TensorProduct.includeRight (R := A')
             (A := ResidueField A') (B := B) (c y))) := by
  let : Algebra A' B := g.toAlgebra
  let F := ResidueField A' ⊗[A'] B
  let i : B →+* F := Algebra.TensorProduct.includeRight.toRingHom
  have hi : Function.Surjective i :=
    Algebra.TensorProduct.includeRight_surjective B residue_surjective
  have : IsNoetherianRing F := isNoetherianRing_of_surjective B F i hi
  have : IsAdicComplete (maximalIdeal F) F := isAdicComplete_maximalIdeal_of_surjective i hi
  obtain ⟨C, _, _, _, _, a, _, ha, e, he⟩ :=
    exists_completeLocal_lift_of_bijective (ResidueField.map f) hf hB
  let : Algebra A C := a.toAlgebra
  obtain ⟨ψ, hψ, hψa, hψe⟩ := exists_quotient_map_of_specialFiber_equiv f e he
  have : Nontrivial (B ⧸ (maximalIdeal A').map g) :=
    Ideal.Quotient.nontrivial_iff.mpr (map_maximalIdeal_lt_top g).ne
  have : IsLocalRing (B ⧸ (maximalIdeal A').map g) :=
    .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have : IsLocalHom ψ := hψ.isLocalHom
  obtain ⟨c, hlc, hca, hcψ⟩ :=
    (RingHom.FormallySmoothNAdic.of_max.{w, max u v} ha).exists_isLocalHom_lift (g.comp f) ψ hψa
  let : Algebra (ResidueField A) (ResidueField A') := (ResidueField.map f).toAlgebra
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, a, inferInstance, c, hlc,
    hca, ha, { e with commutes' := he }, he, fun y ↦ hψe y (c y) (RingHom.congr_fun hcψ y).symm⟩

/-- Let `A → A' → B` be local homomorphisms of Noetherian local rings, with `A` and `B` complete,
such that `A → A'` is bijective on residue fields.  If the special fibre of `B` over `A'` is
formally smooth for the topology of the maximal ideal, then it is the special fibre of a Noetherian
complete local `A`-algebra `C` which is formally smooth and has a local homomorphism to `B` over
`A`.  The completion of `C ⊗ A'` for the maximal ideal of `A'` is a Noetherian complete local ring
which is flat over `A'` and maps onto `B`; this is an isomorphism if `B` is flat over `A'`.  If `A →
A'` is surjective or finite, then so is `C → B`. -/
@[stacks 07NS, ega "0 22.2.7" "(i)"]
theorem exists_completeLocal_formallySmooth_lift_with_baseChange
    {A : Type u} {A' : Type v} {B : Type w}
    [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A]
    [CommRing A'] [IsNoetherianRing A'] [IsLocalRing A']
    [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B]
    (f : A →+* A') [IsLocalHom f]
    (g : A' →+* B) [IsLocalHom g]
    (hf : Function.Bijective (ResidueField.map f))
    (hB : letI : Algebra A' B := g.toAlgebra
      RingHom.FormallySmoothNAdic.{max u v w}
        (algebraMap (ResidueField A') (ResidueField A' ⊗[A'] B))
        (maximalIdeal (ResidueField A' ⊗[A'] B))) :
    ∃ (C : Type (max u v w)) (_ : CommRing C) (_ : IsNoetherianRing C)
      (_ : IsLocalRing C) (_ : IsAdicComplete (maximalIdeal C) C)
      (a : A →+* C) (_ : IsLocalHom a)
      (c : C →+* B) (_ : IsLocalHom c),
      c.comp a = g.comp f ∧
      RingHom.FormallySmoothNAdic.{max u v w} a (maximalIdeal C) ∧
      (letI : Algebra A A' := f.toAlgebra
       letI : Algebra A' B := g.toAlgebra
       letI : Algebra A C := a.toAlgebra
       letI : Algebra (ResidueField A) (ResidueField A') := (ResidueField.map f).toAlgebra
       ∃ e : (ResidueField A ⊗[A] C) ≃ₐ[ResidueField A]
           (ResidueField A' ⊗[A'] B),
         (∀ x : ResidueField A,
           e (Algebra.TensorProduct.includeLeft (R := A) (S := ResidueField A)
             (A := ResidueField A) (B := C) x) =
             Algebra.TensorProduct.includeLeft (R := A') (S := ResidueField A')
               (A := ResidueField A') (B := B) (ResidueField.map f x)) ∧
         (∀ y : C,
           e (Algebra.TensorProduct.includeRight (R := A)
             (A := ResidueField A) (B := C) y) =
           Algebra.TensorProduct.includeRight (R := A')
             (A := ResidueField A') (B := B) (c y))) ∧
      (letI : Algebra A A' := f.toAlgebra
       letI : Algebra A C := a.toAlgebra
       let T := C ⊗[A] A'
       let iA' : A' →+* T :=
         (Algebra.TensorProduct.includeRight (R := A) (A := C) (B := A')).toRingHom
       let J : Ideal T := (maximalIdeal A').map iA'
       let D := AdicCompletion J T
       ∃ (t : T →+* B) (q : D →+* B)
         (_ : IsNoetherianRing D) (_ : IsLocalRing D),
         t.comp (Algebra.TensorProduct.includeLeft (R := A) (S := A)
           (A := C) (B := A')).toRingHom = c ∧
         t.comp iA' = g ∧
         q.comp (algebraMap T D) = t ∧
         IsAdicComplete (maximalIdeal D) D ∧
         ((algebraMap T D).comp iA').Flat ∧
         Function.Surjective q ∧
         (Function.Surjective f → Function.Surjective c) ∧
         (f.Finite → c.Finite) ∧
         (g.Flat → Function.Bijective q)) := by
  obtain ⟨C, _, _, _, _, a, _, c, _, hca, ha, hF⟩ :=
    exists_completeLocal_lift_with_local_map f g hf hB
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, a, inferInstance, c,
    inferInstance, hca, ha, hF, ?_⟩
  let : Algebra A A' := f.toAlgebra
  let : Algebra A C := a.toAlgebra
  let : Algebra A' B := g.toAlgebra
  let : Algebra (ResidueField A) (ResidueField A') := (ResidueField.map f).toAlgebra
  have : IsLocalHom (algebraMap A' B) := ‹IsLocalHom g›
  let : Algebra A' (C ⊗[A] A') := Algebra.TensorProduct.rightAlgebra
  obtain ⟨e₁, -, heC⟩ := hF
  obtain ⟨t, htC, e, he, hψ⟩ :=
    exists_specialFiber_tensorProduct_equiv f hf c hca e₁.toRingEquiv heC
  have : Module.Flat A C := flat_of_isFormallySmooth_maximalIdeal_adic a ha
  let ec : C ⊗[A] A' ≃ₐ[A'] A' ⊗[A] C :=
    { __ := (Algebra.TensorProduct.comm A C A').toRingEquiv, commutes' := fun _ ↦ rfl }
  have : Module.Flat A' (C ⊗[A] A') := Module.Flat.of_linearEquiv ec.toLinearEquiv
  obtain ⟨q, hnD, hlD, hqt, hcD, hflat, hq, hbij⟩ := exists_adicCompletion_surjective t e he
  have hD := RingHom.flat_algebraMap_iff.mpr hflat
  rw [IsScalarTower.algebraMap_eq A' (C ⊗[A] A')] at hD
  exact ⟨t.toRingHom, q, hnD, hlD, RingHom.ext htC, t.comp_algebraMap, hqt, hcD, hD, hq,
    fun h ↦ surjective_of_surjective_base_of_surjective_specialFiber f g a c hca h hψ,
    fun h ↦ finite_of_finite_base_of_surjective_specialFiber f g a c hca h hψ, hbij⟩
