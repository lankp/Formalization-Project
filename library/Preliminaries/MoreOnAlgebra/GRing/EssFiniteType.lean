/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GRing/EssFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.EssentialFiniteness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.MoreOnAlgebra.Derivation.Extension
public import Preliminaries.MoreOnAlgebra.Derivation.Regularity
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.ColimitFinitePresentation.LocalRingColimit
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.ColimitFinitePresentation.QuotientColimit
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.ColimitFinitePresentation.LocalizationColimit
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.ColimitFinitePresentation.BaseChangeLocalization
public import Preliminaries.MoreOnAlgebra.FormalFibres.RingMapProperty.QuasiFiniteFormalFibres
public import Preliminaries.MoreOnAlgebra.FormalFibres.RingMapProperty.QuotientCompletion
public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.Algebra.Category.Ring.Instances
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.Algebra.Field.ULift
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotientCompletionMap
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.RingHomProperties
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.Tactic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuasiFinite
public import Preliminaries.CommutativeAlgebra.GeometricallyRegular.Defs
public import Preliminaries.CommutativeAlgebra.Kaehler.SmoothRingMapsInTheNoetherianCase
public import Preliminaries.MoreOnAlgebra.Regularity
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicCriterion
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicCompletionComparison
public import Preliminaries.MoreOnAlgebra.TopologicalRings.Completion
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.MoreOnAlgebra.GRing.Criteria
public import Preliminaries.MoreOnAlgebra.GRing.Defs
public import Preliminaries.MoreOnAlgebra.GRing.Henselization
public import Preliminaries.CommutativeAlgebra.GeometricallyRegular.FieldExtension
public import Preliminaries.CommutativeAlgebra.Henselian.Colimit
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
public import Preliminaries.CommutativeAlgebra.RegularRing.Defs
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
import Preliminaries.Tags.EgaSgaAttribute

/-!
# G-rings and algebras essentially of finite type

This file shows that the formal fibres of the completion of a localized polynomial ring over a
Noetherian complete local domain of prime characteristic are geometrically regular, that an
algebra essentially of finite type over a G-ring is a G-ring, that the basic examples of rings
are G-rings, and that every henselian local ring is a filtered colimit of henselian local G-rings.

## Main results

* `isGRing_of_essFiniteType`: an algebra essentially of finite type over a G-ring is a G-ring.
* `isGRing_basic_examples`: fields, Noetherian complete local rings, the integers and Dedekind
  domains of characteristic zero are G-rings, and a finite-type algebra over a G-ring is a
  G-ring.

## References

* [Stacks Project, Tag 07PU](https://stacks.math.columbia.edu/tag/07PU)
* [Stacks Project, Tag 07PV](https://stacks.math.columbia.edu/tag/07PV)
* [Stacks Project, Tag 07PX](https://stacks.math.columbia.edu/tag/07PX)
* [Stacks Project, Tag 0A41](https://stacks.math.columbia.edu/tag/0A41)
-/

@[expose] public section

open DCAG.DerivationExtension
open DCAG.EssentialFiniteness.LocalRingColimit

/-! ### Formal fibres of a polynomial ring over a complete local domain -/

section

section

open scoped TensorProduct
open IsLocalRing

/-- Every element of the `I`-adic completion of `R` agrees with the image of an element of `R`
modulo any prescribed power of the extended ideal. -/
public theorem exists_sub_algebraMap_mem_pow_map
    {R : Type*} [CommRing R] (I : Ideal R) (hI : I.FG)
    (n : ℕ) (x : AdicCompletion I R) :
    ∃ r : R, x - algebraMap R (AdicCompletion I R) r ∈
      (I.map (algebraMap R (AdicCompletion I R))) ^ n := by
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I R n x)
  refine ⟨r, ?_⟩
  rw [← Ideal.map_pow, ← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map,
    AdicCompletion.pow_smul_top_eq_ker_eval hI]
  change AdicCompletion.eval I R n (x - algebraMap R (AdicCompletion I R) r) = 0
  rw [map_sub, sub_eq_zero]
  exact hr.symm

/-- Two ring homomorphisms out of an adic completion that agree on the image of the base ring
agree everywhere, provided each kills some power of the extended ideal. -/
public theorem adicCompletion_ringHom_ext_of_pow_le_ker
    {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) (hI : I.FG)
    (f g : AdicCompletion I R →+* S) (m n : ℕ)
    (hf : (I.map (algebraMap R (AdicCompletion I R))) ^ m ≤ RingHom.ker f)
    (hg : (I.map (algebraMap R (AdicCompletion I R))) ^ n ≤ RingHom.ker g)
    (hfg : f.comp (algebraMap R (AdicCompletion I R)) =
      g.comp (algebraMap R (AdicCompletion I R))) : f = g := by
  ext x
  obtain ⟨r, hr⟩ := exists_sub_algebraMap_mem_pow_map I hI (max m n) x
  have hfx : f x = f (algebraMap R (AdicCompletion I R) r) := by
    simpa only [RingHom.mem_ker, map_sub, sub_eq_zero] using
      hf (Ideal.pow_le_pow_right (le_max_left m n) hr)
  have hgx : g x = g (algebraMap R (AdicCompletion I R) r) := by
    simpa only [RingHom.mem_ker, map_sub, sub_eq_zero] using
      hg (Ideal.pow_le_pow_right (le_max_right m n) hr)
  exact hfx.trans ((DFunLike.congr_fun hfg r).trans hgx.symm)

/-- The adic completion of a formally smooth algebra is formally smooth for the topology
defined by the extended ideal. -/
public theorem formallySmoothNAdic_adicCompletion
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FormallySmooth A B] (I : Ideal B) (hI : I.FG) :
    RingHom.FormallySmoothNAdic (algebraMap A (AdicCompletion I B))
      (I.map (algebraMap B (AdicCompletion I B))) := by
  intro D _ J hJ f ψ hcomm hk
  let C := AdicCompletion I B
  let : Algebra A D := f.toAlgebra
  let ψB : B →ₐ[A] D ⧸ J :=
    { toRingHom := ψ.comp (algebraMap B C)
      commutes' := fun a => by
        change ψ (algebraMap B C (algebraMap A B a)) = Ideal.Quotient.mk J (f a)
        rw [← IsScalarTower.algebraMap_apply]
        exact DFunLike.congr_fun hcomm a }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_lift J ⟨2, hJ⟩ ψB
  obtain ⟨k, hkpos, hk⟩ := hk
  have hgJ : I ^ k ≤ J.comap g.toRingHom := by
    intro b hb
    change g b ∈ J
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have heq := DFunLike.congr_fun hg b
    change Ideal.Quotient.mk J (g b) = ψ (algebraMap B C b) at heq
    rw [heq]
    exact hk (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hb)
  have hgker : I ^ (k * 2) ≤ RingHom.ker g.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap] at hgJ
    intro b hb
    have hx : g b ∈ J ^ 2 := by
      apply Ideal.pow_right_mono hgJ 2
      rw [← Ideal.map_pow, ← pow_mul]
      exact Ideal.mem_map_of_mem _ hb
    simpa [hJ] using hx
  let ghat : C →+* D := (Ideal.Quotient.lift (I ^ (k * 2)) g.toRingHom hgker).comp
    (AdicCompletion.evalₐ I (k * 2)).toRingHom
  have hghat : ∀ b : B, ghat (algebraMap B C b) = g b := by
    intro b
    simp [ghat, C, AdicCompletion.algebraMap_apply]
  have hghatpow : (I.map (algebraMap B C)) ^ (k * 2) ≤ RingHom.ker ghat := by
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro b hb
    change ghat (algebraMap B C b) = 0
    rw [hghat]
    exact hgker hb
  refine ⟨ghat, ?_, ?_⟩
  · apply adicCompletion_ringHom_ext_of_pow_le_ker I hI
      ((Ideal.Quotient.mk J).comp ghat) ψ (k * 2) k
    · intro x hx
      change Ideal.Quotient.mk J (ghat x) = 0
      rw [show ghat x = 0 from hghatpow hx, map_zero]
    · exact hk
    · ext b
      change Ideal.Quotient.mk J (ghat (algebraMap B C b)) = ψ (algebraMap B C b)
      rw [hghat]
      exact DFunLike.congr_fun hg b
  · ext a
    change ghat (algebraMap A C a) = f a
    rw [IsScalarTower.algebraMap_apply A B C, hghat]
    exact g.commutes a

attribute [local instance 10000] Ring.toIntAlgebra

private theorem exists_derivation_adicCompletion_polynomial_localization
    (A : Type*) [CommRing A] (q : Ideal (Polynomial A)) [q.IsPrime] :
    ∃ D : Derivation ℤ
        (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))
        (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)),
      ∀ f : Polynomial A,
        D (algebraMap (Polynomial A) _ f) =
          algebraMap (Polynomial A) _ (Polynomial.derivative f) := by
  let D := (Polynomial.derivative' (R := A)).restrictScalars ℤ
  let Dloc : Derivation ℤ (Localization.AtPrime q) (Localization.AtPrime q) :=
    DCAG.DerivationExtension.locDeriv D q.primeCompl (Localization.AtPrime q)
  have hDloc : DCAG.DerivationExtension.ExtendsAlong
      (algebraMap (Polynomial A) (Localization.AtPrime q)) D Dloc :=
    DCAG.DerivationExtension.locDeriv_extendsAlong D q.primeCompl (Localization.AtPrime q)
  obtain ⟨Dhat, hDhat⟩ := DCAG.DerivationExtension.exists_derivation_adicCompletion
    (Localization.AtPrime q) Dloc (maximalIdeal (Localization.AtPrime q))
  refine ⟨Dhat, fun f ↦ ?_⟩
  rw [IsScalarTower.algebraMap_apply (Polynomial A) (Localization.AtPrime q),
    hDhat, hDloc]
  rfl

universe u

private theorem exists_derivation_adicCompletion_polynomial_eq_one
    (A : Type*) [CommRing A] (q : Ideal (Polynomial A)) [q.IsPrime] :
    ∃ D : Derivation A
        (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))
        (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)),
      D (algebraMap (Polynomial A) _ Polynomial.X) = 1 := by
  let C := AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)
  obtain ⟨Dhat, hDhat⟩ := exists_derivation_adicCompletion_polynomial_localization A q
  have h0 (a : A) : Dhat (algebraMap A C a) = 0 := by
    rw [IsScalarTower.algebraMap_apply A (Polynomial A) C]
    simpa only [Polynomial.algebraMap_eq, Polynomial.derivative_C, map_zero] using
      hDhat (Polynomial.C a)
  refine ⟨{ toFun := Dhat
            map_add' := Dhat.map_add
            map_smul' := fun a c => ?_
            map_one_eq_zero' := Dhat.map_one_eq_zero
            leibniz' := fun a b => Dhat.leibniz a b }, ?_⟩
  · change Dhat (a • c) = a • Dhat c
    rw [Algebra.smul_def, Dhat.leibniz, h0, smul_zero, add_zero, smul_eq_mul,
      Algebra.smul_def]
  · change Dhat _ = 1
    rw [hDhat, Polynomial.derivative_X, map_one]

private noncomputable def tensorDerivation
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (L : Type*) [CommRing L] [Algebra R L] (D : Derivation R B B) :
    Derivation R (L ⊗[R] B) (L ⊗[R] B) := by
  let d := D.toLinearMap.lTensor L
  refine Derivation.mk' d fun a b => ?_
  change d (a * b) = a * d b + b * d a
  induction a using TensorProduct.inductionOn with
  | add a a' ha ha' => simp only [add_mul, map_add, ha, ha', mul_add]; ring
  | tmul l b' =>
    induction b using TensorProduct.inductionOn with
    | add c c' hc hc' => simp only [mul_add, map_add, hc, hc', add_mul]; ring
    | tmul l' c =>
      simp [d, Algebra.TensorProduct.tmul_mul_tmul, Derivation.leibniz,
        smul_eq_mul, TensorProduct.tmul_add, mul_comm]

private lemma tensorDerivation_tmul
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (L : Type*) [CommRing L] [Algebra R L] (D : Derivation R B B) (l : L) (b : B) :
    tensorDerivation L D (l ⊗ₜ[R] b) = l ⊗ₜ[R] D b := rfl

private lemma isRegularRing_quotient_tensorProduct_of_derivation
    {R B L : Type*} [CommRing R] [CommRing B] [CommRing L]
    [Algebra R B] [Algebra R L] [IsRegularRing (L ⊗[R] B)]
    (D : Derivation R B B) (x : B) (hx : D x = 1) (a : L) :
    IsRegularRing ((L ⊗[R] B) ⧸ Ideal.span {1 ⊗ₜ[R] x - a ⊗ₜ[R] 1}) := by
  let : Algebra ℤ (L ⊗[R] B) := Ring.toIntAlgebra _
  apply isRegularRing_quotient_span_singleton_of_isUnit_derivation
    _ ((tensorDerivation L D).restrictScalars ℤ)
  simp [Derivation.restrictScalars_apply, map_sub, tensorDerivation_tmul, hx,
    ← Algebra.TensorProduct.one_def]

private noncomputable def tensorProductPolynomialQuotientEquiv
    (R L B : Type*) [CommRing R] [CommRing L] [CommRing B]
    [Algebra R L] [Algebra R B]
    [Algebra (Polynomial R) L] [Algebra (Polynomial R) B]
    [IsScalarTower R (Polynomial R) L] [IsScalarTower R (Polynomial R) B] :
    ((L ⊗[R] B) ⧸ Ideal.span
      {1 ⊗ₜ[R] algebraMap (Polynomial R) B Polynomial.X -
        algebraMap (Polynomial R) L Polynomial.X ⊗ₜ[R] 1}) ≃+*
      L ⊗[Polynomial R] B := by
  let P := Polynomial R
  let E := L ⊗[R] B
  let y : E := 1 ⊗ₜ[R] algebraMap P B Polynomial.X -
    algebraMap P L Polynomial.X ⊗ₜ[R] 1
  let I : Ideal E := Ideal.span {y}
  let Q := E ⧸ I
  let π : E →+* Q := Ideal.Quotient.mk I
  let F := Algebra.TensorProduct.mapOfCompatibleSMul P R L L B
  have hFy : F y = 0 := by
    simp only [y, map_sub, F, Algebra.TensorProduct.mapOfCompatibleSMul_tmul]
    apply sub_eq_zero.mpr
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (TensorProduct.smul_tmul (Polynomial.X : P) (1 : L) (1 : B)).symm
  have hker : I ≤ RingHom.ker F.toRingHom :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hFy)
  let Fbar : Q →+* L ⊗[P] B := Ideal.Quotient.lift I F.toRingHom
    (fun a ha => hker ha)
  have hpoly : (π.comp
      (Algebra.TensorProduct.includeRight (R := R) (A := L) (B := B)).toRingHom).comp
      (algebraMap P B) = algebraMap P Q := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro r
      change π (1 ⊗ₜ[R] algebraMap P B (algebraMap R P r)) =
        π (algebraMap P L (algebraMap R P r) ⊗ₜ[R] 1)
      rw [← IsScalarTower.algebraMap_apply R P, ← IsScalarTower.algebraMap_apply R P]
      apply congrArg π
      simpa only [Algebra.algebraMap_eq_smul_one] using
        (TensorProduct.smul_tmul r (1 : L) (1 : B)).symm
    · change π (1 ⊗ₜ[R] algebraMap P B Polynomial.X) =
        π (algebraMap P L Polynomial.X ⊗ₜ[R] 1)
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self y)
  let f : B →ₐ[P] Q :=
    { π.comp (Algebra.TensorProduct.includeRight (R := R) (A := L) (B := B)).toRingHom with
      commutes' := RingHom.congr_fun hpoly }
  let g : L ⊗[P] B →ₐ[P] Q := Algebra.TensorProduct.lift
    (IsScalarTower.toAlgHom P L Q) f (fun _ _ => Commute.all _ _)
  refine RingEquiv.ofRingHom Fbar g.toRingHom ?_ ?_
  · apply RingHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => simp_all
    | tmul l b =>
      change Fbar (algebraMap L Q l * π (1 ⊗ₜ[R] b)) = l ⊗ₜ[P] b
      change Fbar (π (l ⊗ₜ[R] 1) * π (1 ⊗ₜ[R] b)) = _
      rw [← map_mul]
      change F ((l ⊗ₜ[R] 1) * (1 ⊗ₜ[R] b)) = _
      simp [F, Algebra.TensorProduct.tmul_mul_tmul]
  · apply RingHom.ext
    intro z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    change g (F z) = π z
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => simp_all
    | tmul l b =>
      change algebraMap L Q l * π (1 ⊗ₜ[R] b) = π (l ⊗ₜ[R] b)
      change π (l ⊗ₜ[R] 1) * π (1 ⊗ₜ[R] b) = _
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private lemma isRegularRing_tensorProduct_polynomial_of_derivation
    (R L B : Type*) [CommRing R] [CommRing L] [CommRing B]
    [Algebra R L] [Algebra R B]
    [Algebra (Polynomial R) L] [Algebra (Polynomial R) B]
    [IsScalarTower R (Polynomial R) L] [IsScalarTower R (Polynomial R) B]
    [IsRegularRing (L ⊗[R] B)] (D : Derivation R B B)
    (hD : D (algebraMap (Polynomial R) B Polynomial.X) = 1) :
    IsRegularRing (L ⊗[Polynomial R] B) := by
  have := isRegularRing_quotient_tensorProduct_of_derivation D _ hD
    (algebraMap (Polynomial R) L Polynomial.X)
  exact IsRegularRing.of_ringEquiv (tensorProductPolynomialQuotientEquiv R L B)

end

end

/-! ### Algebras essentially of finite type over G-rings -/

section

section

open IsLocalRing
open scoped TensorProduct

universe u v w x

private lemma isGRing_iff_isPRingAt (R : Type u) [CommRing R] :
    IsGRing R ↔
      IsPRingAt.{u, v, v}
        (RingMapProperty.geometricallyRegular :
          RingMapProperty.{max u v, max u v}) R := by
  constructor
  · rintro ⟨hN, h⟩
    let := hN
    exact ⟨hN, fun p =>
      (DCAG.GRing.formalFibersHaveAt_iff_isRegularRingHom _).mpr (h p.asIdeal)⟩
  · rintro ⟨hN, h⟩
    let := hN
    exact ⟨hN, fun p _ =>
      (DCAG.GRing.formalFibersHaveAt_iff_isRegularRingHom _).mp (h ⟨p, inferInstance⟩)⟩

private lemma isGRing_of_ringEquiv {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (e : A ≃+* B) (hA : IsGRing A) :
    IsGRing B := by
  have : IsNoetherianRing A := hA.1
  have : IsNoetherianRing B := isNoetherianRing_of_ringEquiv A e
  refine (isGRing_iff_isPRingAt.{v, u} B).mpr ⟨inferInstance, fun q => ?_⟩
  let p : PrimeSpectrum A := ⟨q.asIdeal.comap e.toRingHom, inferInstance⟩
  exact DCAG.FormalFibres.formalFibersHaveAt_of_ringEquiv.{u, v, 0, 0} _
    (Localization.localRingEquiv p.asIdeal q.asIdeal e rfl)
    (((isGRing_iff_isPRingAt.{u, v} A).mp hA).2 p)

private lemma isGRing_of_isLocalization {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] (hA : IsGRing A) :
    IsGRing B := by
  have : IsNoetherianRing A := hA.1
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing M B inferInstance
  refine ⟨inferInstance, fun q _ => ?_⟩
  let p : Ideal A := q.comap (algebraMap A B)
  have : p.IsPrime := inferInstance
  have : IsLocalization.AtPrime (Localization.AtPrime q) p :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (T := Localization.AtPrime q) q
  let e := (IsLocalization.algEquiv p.primeCompl
    (Localization.AtPrime p) (Localization.AtPrime q)).toRingEquiv
  exact (DCAG.GRing.formalFibersHaveAt_iff_isRegularRingHom.{v, u} _).mp
    (DCAG.FormalFibres.formalFibersHaveAt_of_ringEquiv.{u, v, 0, 0} _ e
      ((DCAG.GRing.formalFibersHaveAt_iff_isRegularRingHom.{u, v} _).mpr (hA.2 p)))

private lemma isGRing_of_surjective {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (f : A →+* B) (hf : Function.Surjective f)
    (hA : IsGRing A) : IsGRing B := by
  let : Algebra A B := f.toAlgebra
  have : IsNoetherianRing A := hA.1
  have : IsNoetherianRing B := isNoetherianRing_of_surjective A B f hf
  have : Module.Finite A B := Module.Finite.of_surjective
    (Algebra.linearMap A B) hf
  have : Algebra.FiniteType A B := inferInstance
  have : Algebra.QuasiFinite A B := inferInstance
  exact ⟨inferInstance, fun q _ =>
    ((quasiFinite_preserves_geometricallyRegular_formalFibers_and_isGRing
      (R := A) q q le_rfl).2.2 inferInstance hA).2 q⟩

private lemma isGRing_mvPolynomial_of_polynomial
    (hpoly : ∀ (A : Type u) [CommRing A],
      IsGRing A → IsGRing (Polynomial A))
    {R : Type u} [CommRing R] (hR : IsGRing R) (n : ℕ) :
    IsGRing (MvPolynomial (Fin n) R) := by
  induction n with
  | zero => exact isGRing_of_ringEquiv (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm hR
  | succ n ih =>
    exact isGRing_of_ringEquiv (MvPolynomial.finSuccEquiv R n).symm.toRingEquiv
      (hpoly _ ih)

private lemma isGRing_of_finiteType_of_polynomial
    (hpoly : ∀ (A : Type u) [CommRing A],
      IsGRing A → IsGRing (Polynomial A))
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] (hR : IsGRing R) :
    IsGRing S := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R S)
  exact isGRing_of_surjective f.toRingHom hf
    (isGRing_mvPolynomial_of_polynomial hpoly hR n)

private lemma isGRing_of_essFiniteType_of_polynomial
    (hpoly : ∀ (A : Type u) [CommRing A],
      IsGRing A → IsGRing (Polynomial A))
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.EssFiniteType R S] (hR : IsGRing R) :
    IsGRing S :=
  isGRing_of_isLocalization (Algebra.EssFiniteType.submonoid R S)
    (isGRing_of_finiteType_of_polynomial hpoly hR)

private lemma isRegularRingHom_of_algEquiv
    {R B C : Type*} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] (e : B ≃ₐ[R] C)
    (h : IsRegularRingHom (algebraMap R B)) :
    IsRegularRingHom (algebraMap R C) := by
  rw [isRegularRingHom_algebraMap_iff] at h
  have : Module.Flat R B := RingHom.flat_algebraMap_iff.mp h.1
  have : Module.Flat R C := Module.Flat.of_linearEquiv e.symm.toLinearEquiv
  exact isRegularRingHom_algebraMap_of_geometricallyRegular_fibers fun p =>
    @Algebra.IsGeometricallyRegular.of_algEquiv _ _ _ _ _ _ _ _
    (h.2 p.asIdeal).2
    ({ (Algebra.TensorProduct.congr
        (AlgEquiv.refl : p.asIdeal.ResidueField ≃ₐ[R] _) e).toRingEquiv with
      commutes' := fun a => by simp })

private lemma isRegularRing_tensorProduct_field_of_isRegularRingHom
    {R K : Type u} {B : Type v} [CommRing R] [CommRing B] [Field K]
    [Algebra R B] [Algebra R K] [Algebra.EssFiniteType R K]
    (h : IsRegularRingHom (algebraMap R B)) : IsRegularRing (K ⊗[R] B) := by
  let p : Ideal R := RingHom.ker (algebraMap R K)
  have : p.IsPrime := RingHom.ker_isPrime (algebraMap R K)
  let f : p.ResidueField →+* K := Ideal.ResidueField.lift p (algebraMap R K) le_rfl
    (fun a ha => isUnit_iff_ne_zero.mpr ha)
  let : Algebra p.ResidueField K := f.toAlgebra
  have : IsScalarTower R p.ResidueField K := IsScalarTower.of_algebraMap_eq fun r =>
    (Ideal.ResidueField.lift_algebraMap p (algebraMap R K) le_rfl _ r).symm
  have : Algebra.EssFiniteType p.ResidueField K := .of_comp R p.ResidueField K
  have hgeom := ((isRegularRingHom_algebraMap_iff.mp h).2 p).2
  have : IsRegularRing (K ⊗[p.ResidueField] p.Fiber B) := hgeom.isRegularRing_tensorProduct K
  exact IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.cancelBaseChange R p.ResidueField K K B).toRingEquiv

set_option backward.isDefEq.respectTransparency false in
private lemma isRegularRingHom_uniformCompletion
    {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (h : IsRegularRingHom (algebraMap A (AdicCompletion (maximalIdeal A) A))) :
    letI : WithIdeal A := ⟨maximalIdeal A⟩
    IsRegularRingHom (UniformSpace.Completion.coeRingHom : A →+* _) := by
  let : WithIdeal A := ⟨maximalIdeal A⟩
  let : Algebra A (UniformSpace.Completion A) := UniformSpace.Completion.coeRingHom.toAlgebra
  let e : UniformSpace.Completion A ≃ₐ[A] AdicCompletion (maximalIdeal A) A :=
    { uniformCompletionRingEquiv (maximalIdeal A) with
      commutes' := uniformCompletionRingEquiv_coe (maximalIdeal A) }
  exact isRegularRingHom_of_algEquiv e.symm h

private lemma isRegularRingHom_completion_of_formallySmooth
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsLocalRing A]
    [IsLocalHom (algebraMap R A)] [Algebra.FormallySmooth R A]
    (hR : IsRegularRingHom (algebraMap R (AdicCompletion (maximalIdeal R) R))) :
    IsRegularRingHom
      (algebraMap R (AdicCompletion (maximalIdeal A) A)) := by
  let C := AdicCompletion (maximalIdeal A) A
  have : IsLocalHom (algebraMap R C) := by
    rw [IsScalarTower.algebraMap_eq R A C]
    infer_instance
  have hs : RingHom.FormallySmoothNAdic (algebraMap R C) (maximalIdeal C) := by
    rw [AdicCompletion.maximalIdeal_eq_map]
    exact formallySmoothNAdic_adicCompletion (maximalIdeal A)
      (IsNoetherian.noetherian _)
  exact ((isRegularRingHom_flat_geometricallyRegular_specialFiber_formallySmooth_tfae_0h7u
    (algebraMap R C) (isRegularRingHom_uniformCompletion hR)).out 4 1).mp hs

private lemma isGRing_polynomial
    (R : Type u) [CommRing R] (hR : IsGRing R) :
    IsGRing (Polynomial R) := by
  have : IsNoetherianRing R := hR.1
  refine ⟨inferInstance, fun q _ => ?_⟩
  let A := Localization.AtPrime q
  let p := q.under R
  let Rp := Localization.AtPrime p
  let : Algebra Rp A := Localization.AtPrime.algebraOfLiesOver p q
  have : IsScalarTower R Rp A := inferInstance
  have : IsLocalHom (algebraMap Rp A) := inferInstance
  have : Algebra.FormallySmooth R A := .comp R (Polynomial R) A
  have : Algebra.FormallySmooth Rp A := .of_restrictScalars R Rp A
  let C := AdicCompletion (maximalIdeal A) A
  let : Algebra A C := inferInstance
  have hreg : IsRegularRingHom (algebraMap Rp C) :=
    isRegularRingHom_completion_of_formallySmooth (hR.2 p)
  obtain ⟨D, hD⟩ := exists_derivation_adicCompletion_polynomial_eq_one R q
  apply isRegularRingHom_algebraMap_of_geometricallyRegular_fibers
  intro r
  constructor
  intro K _ _ _
  let L := r.asIdeal.ResidueField
  let : Algebra A K := ((algebraMap L K).comp (algebraMap A L)).toAlgebra
  have : IsScalarTower A L K := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra (Polynomial R) K :=
    ((algebraMap A K).comp (algebraMap (Polynomial R) A)).toAlgebra
  have : IsScalarTower (Polynomial R) A K := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra R K := ((algebraMap A K).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra Rp K := ((algebraMap A K).comp (algebraMap Rp A)).toAlgebra
  have : IsScalarTower Rp A K := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R Rp K := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap A K (algebraMap R A a) =
      algebraMap A K (algebraMap Rp A (algebraMap R Rp a))
    exact congrArg (algebraMap A K) (IsScalarTower.algebraMap_apply R Rp A a)
  have : IsScalarTower R (Polynomial R) K := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap A K (algebraMap R A a) =
      algebraMap A K (algebraMap (Polynomial R) A (algebraMap R (Polynomial R) a))
    exact congrArg (algebraMap A K) (IsScalarTower.algebraMap_apply R (Polynomial R) A a)
  have : Algebra.EssFiniteType A K := .comp A L K
  have : Algebra.EssFiniteType R K := .comp R A K
  have : Algebra.EssFiniteType Rp K := .of_comp R Rp K
  have : IsRegularRing (K ⊗[Rp] C) :=
    isRegularRing_tensorProduct_field_of_isRegularRingHom hreg
  have : TensorProduct.CompatibleSMul R Rp K C :=
    IsLocalization.tensorProduct_compatibleSMul p.primeCompl Rp K C
  have : IsRegularRing (K ⊗[R] C) := IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.equivOfCompatibleSMul R Rp K K C).toRingEquiv
  have : IsRegularRing (K ⊗[Polynomial R] C) :=
    isRegularRing_tensorProduct_polynomial_of_derivation R K C D hD
  have : TensorProduct.CompatibleSMul (Polynomial R) A K C :=
    IsLocalization.tensorProduct_compatibleSMul q.primeCompl A K C
  have : IsRegularRing (K ⊗[A] C) := IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.equivOfCompatibleSMul (Polynomial R) A K K C).symm.toRingEquiv
  exact IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.cancelBaseChange A L K K C).symm.toRingEquiv

/-- An algebra essentially of finite type over a G-ring is a G-ring. -/
@[stacks 07PV]
public theorem isGRing_of_essFiniteType
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.EssFiniteType R S] (hR : IsGRing R) :
    IsGRing S :=
  isGRing_of_essFiniteType_of_polynomial isGRing_polynomial hR

end

end

/-! ### Basic examples of G-rings -/

section

section

universe u v w

open scoped TensorProduct

private theorem isGeometricallyRegular_of_bijective_algebraMap
    (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A]
    (h : Function.Bijective (algebraMap k A)) : Algebra.IsGeometricallyRegular k A := by
  let e : k ≃ₐ[k] A := AlgEquiv.ofBijective (Algebra.ofId k A) h
  exact ⟨fun K _ _ _ => IsRegularRing.of_ringEquiv
    ((Algebra.TensorProduct.rid k k K).symm.trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[k] K) e)).toRingEquiv⟩

private theorem bijective_algebraMap_closedFiber_adicCompletion
    (R : Type u) [CommRing R] (m : Ideal R) [m.IsMaximal] (hm : m.FG) :
    Function.Bijective (algebraMap m.ResidueField (m.Fiber (AdicCompletion m R))) := by
  let B := AdicCompletion m R
  let e₀ : (R ⧸ m) ≃ₐ[R] m.ResidueField :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom R (R ⧸ m) m.ResidueField)
      m.bijective_algebraMap_quotient_residueField
  let e₁ : m.Fiber B ≃ₐ[R] B ⧸ m.map (algebraMap R B) :=
    (Algebra.TensorProduct.congr e₀.symm (AlgEquiv.refl : B ≃ₐ[R] B)).trans
      ((Algebra.TensorProduct.comm R (R ⧸ m) B).trans
        ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B m).symm.restrictScalars R))
  let e₂ : (B ⧸ m.map (algebraMap R B)) ≃ₐ[R] R ⧸ m :=
    (Ideal.quotientEquivAlgOfEq R (AdicCompletion.ker_evalOneₐ_eq_map m hm).symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (AdicCompletion.evalOneₐ_surjective m))
  let e : m.Fiber B ≃ₐ[R] m.ResidueField := e₁.trans (e₂.trans e₀)
  have he (x : m.ResidueField) : e (algebraMap m.ResidueField (m.Fiber B) x) = x := by
    obtain ⟨r, rfl⟩ := m.algebraMap_residueField_surjective x
    rw [← IsScalarTower.algebraMap_apply R m.ResidueField (m.Fiber B), e.commutes]
  exact ⟨fun x y hxy => (he x).symm.trans ((congrArg e hxy).trans (he y)),
    fun x => ⟨e x, e.injective (he (e x))⟩⟩

private theorem isRegularRingHom_adicCompletion_of_isDedekindDomain
    (R : Type u) [CommRing R] [IsDedekindDomain R] [IsLocalRing R] [CharZero R] :
    IsRegularRingHom
      (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R)) := by
  let m := IsLocalRing.maximalIdeal R
  let B := AdicCompletion m R
  rw [isRegularRingHom_algebraMap_iff]
  refine ⟨RingHom.flat_algebraMap_iff.mpr inferInstance, fun p hp => ?_⟩
  by_cases hpm : p.IsMaximal
  · have hp_eq : p = m := IsLocalRing.eq_maximalIdeal hpm
    subst p
    have hb := bijective_algebraMap_closedFiber_adicCompletion R m
      (Ideal.fg_of_isNoetherianRing m)
    let e := AlgEquiv.ofBijective (Algebra.ofId m.ResidueField (m.Fiber B)) hb
    exact ⟨isNoetherianRing_of_ringEquiv _ e.toRingEquiv,
      isGeometricallyRegular_of_bijective_algebraMap _ _ hb⟩
  · have hp_eq : p = ⊥ := by_contra fun h => hpm (hp.isMaximal h)
    subst p
    have hnf : ¬ IsField R := by
      intro h
      let := h.toField
      exact hpm Ideal.bot_isMaximal
    have : IsDiscreteValuationRing R :=
      ((IsDiscreteValuationRing.TFAE R hnf).out 1 3).mpr
        (show IsDedekindDomain R from inferInstance)
    obtain ⟨hB, hDVR⟩ :=
      (isDiscreteValuationRing_iff_adicCompletion_maximalIdeal (A := R)).mp
        ⟨inferInstance, inferInstance⟩
    have : IsDomain B := hB
    have : IsDiscreteValuationRing B := hDVR
    let : Algebra B ((⊥ : Ideal R).Fiber B) := Algebra.TensorProduct.rightAlgebra
    have : IsRegularRing ((⊥ : Ideal R).Fiber B) :=
      IsRegularRing.of_isLocalization
        (Algebra.algebraMapSubmonoid B (nonZeroDivisors R)) ((⊥ : Ideal R).Fiber B)
    have : CharZero (⊥ : Ideal R).ResidueField := IsFractionRing.charZero_of_isFractionRing R
    exact ⟨inferInstance, DCAG.GRing.isGeometricallyRegular_of_perfectField _ _⟩

private theorem isGRing_of_field (K : Type u) [Field K] : IsGRing K := by
  have : IsPrecomplete (IsLocalRing.maximalIdeal K) K := by
    rw [IsLocalRing.maximalIdeal_eq_bot]
    infer_instance
  exact isGRing_of_isPrecomplete_maximalIdeal K

@[ega "IV 7.8.4" "partial"]
private theorem isGRing_of_isDedekindDomain_of_charZero
    (R : Type u) [CommRing R] [IsDedekindDomain R] [CharZero (FractionRing R)] :
    IsGRing R := by
  have : CharZero R := (algebraMap R (FractionRing R)).charZero
  refine ⟨inferInstance, fun p _ => ?_⟩
  have : CharZero (Localization.AtPrime p) :=
    charZero_of_injective_algebraMap (IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors)
  exact isRegularRingHom_adicCompletion_of_isDedekindDomain (Localization.AtPrime p)

/-- Fields, Noetherian complete local rings, the integers, and Dedekind domains
whose fraction fields have characteristic zero are G-rings. Moreover, a finite-type algebra over
any G-ring is a G-ring. -/
@[stacks 07PX, sga "3 VIB 10.10" "more general"]
public theorem isGRing_basic_examples :
    (∀ (K : Type u) [Field K], IsGRing K) ∧
      (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
        [IsPrecomplete (IsLocalRing.maximalIdeal R) R], IsGRing R) ∧
      IsGRing ℤ ∧
      (∀ (R : Type u) [CommRing R] [IsDedekindDomain R] [CharZero (FractionRing R)],
        IsGRing R) ∧
      (∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
        [Algebra.FiniteType R S], IsGRing R → IsGRing S) :=
  ⟨isGRing_of_field, isGRing_of_isPrecomplete_maximalIdeal,
    isGRing_of_isDedekindDomain_of_charZero ℤ, isGRing_of_isDedekindDomain_of_charZero,
    fun _ _ _ _ _ _ hR => isGRing_of_essFiniteType hR⟩

end

end

/-! ### Henselian local rings as filtered colimits of G-rings -/

section

section

public section

end

end

end

end
