/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CompleteLocalRing/CohenStructureTheorem/CoefficientRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Separable.PerfectField
public import Preliminaries.CommutativeAlgebra.AdicCompletion.LiftToComplete
public import Preliminaries.CommutativeAlgebra.CohenRing
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CoefficientRing
public import Preliminaries.Tags.EgaSgaAttribute
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The Cohen structure theorem

## Main definitions

* `DCAG.CompleteLocalRing.CohenStructure.HasCoefficientRingHom`: there is a local ring map to `R`
  from a field or a Cohen ring that is surjective on residue fields.

## Main results

* `IsLocalRing.exists_isCoefficientRing_and_exists_surjective_mvPowerSeries`: a complete local ring
  has a coefficient ring. If its maximal ideal is finitely generated, then it is a quotient of
  `Λ[[x_1, …, x_n]]` for a field or Cohen ring `Λ`.

## References

* [Stacks Project, Tag 0315](https://stacks.math.columbia.edu/tag/0315)
* [Stacks Project, Tag 0323](https://stacks.math.columbia.edu/tag/0323)
* [Stacks Project, Tag 032A](https://stacks.math.columbia.edu/tag/032A)
-/

@[expose] public section

universe v

universe u

namespace DCAG.CompleteLocalRing.CohenStructure

open IsLocalRing

/-! ### A complete ring is the inverse limit of its adic quotients -/

private theorem existsUnique_forall_quotient_mk_eq_of_factor_eq {R : Type*} [CommRing R]
    (I : Ideal R) [IsAdicComplete I R] (c : ∀ n : ℕ, R ⧸ I ^ n)
    (hmono : ∀ m n : ℕ, (h : m ≤ n) → Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) h)
    (c n) = c m) : ∃! y : R, ∀ n, Ideal.Quotient.mk (I ^ n) y = c n := by
  classical
  choose r hr using fun n : ℕ ↦ Ideal.Quotient.mk_surjective (I := I ^ n) (c n)
  have key : ∀ {m n : ℕ}, m ≤ n → r m - r n ∈ I ^ m := by
    intro m n h
    refine Ideal.Quotient.eq.1 ?_
    rw [hr m, ← hmono m n h, ← hr n, Ideal.Quotient.factor_mk]
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) inferInstance
    (f := r) (fun {m n} h ↦ by rw [SModEq.sub_mem]; simpa using key h)
  have hLn : ∀ n, Ideal.Quotient.mk (I ^ n) L = c n := by
    intro n
    have h1 := hL n
    rw [SModEq.sub_mem] at h1
    have h2 : r n - L ∈ I ^ n := by simpa using h1
    rw [← hr n]
    exact Ideal.Quotient.eq.2 (by simpa [neg_sub] using (I ^ n).neg_mem h2)
  refine ⟨L, hLn, ?_⟩
  intro y hy
  have hz : y - L = 0 := by
    refine IsHausdorff.haus (I := I) inferInstance _ (fun n ↦ ?_)
    rw [SModEq.sub_mem]
    have h2 : Ideal.Quotient.mk (I ^ n) y = Ideal.Quotient.mk (I ^ n) L := by rw [hy n, hLn n]
    simpa using Ideal.Quotient.eq.1 h2
  linear_combination hz

/-- If `R` is `I`-adically complete then a family of classes `c n : R ⧸ Iⁿ` compatible with the
projections has a unique common representative in `R`; that is, `R = lim_n R/Iⁿ`. -/
private theorem existsUnique_forall_quotient_mk_eq {R : Type*} [CommRing R] (I : Ideal R)
    [IsAdicComplete I R] (c : ∀ n : ℕ, R ⧸ I ^ n)
    (hc : ∀ n, Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n)) (c (n + 1)) = c n) :
    ∃! y : R, ∀ n, Ideal.Quotient.mk (I ^ n) y = c n := by
  classical
  have hmono : ∀ m n : ℕ, (h : m ≤ n) →
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) h) (c n) = c m := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
        obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (I := I ^ (n + 1)) (c (n + 1))
        rw [← ih, ← hc n, ← hz]
        simp [Ideal.Quotient.factor_mk]
  exact existsUnique_forall_quotient_mk_eq_of_factor_eq I c hmono

/-- A compatible system of ring maps `Λ → R ⧸ Iⁿ` into the adic quotients of an `I`-adically
complete ring `R` comes from a ring map `Λ → R`. -/
private theorem exists_ringHom_of_compatible {Λ R : Type*} [CommRing Λ] [CommRing R] (I : Ideal R)
    [IsAdicComplete I R] (φ : ∀ n : ℕ, Λ →+* R ⧸ I ^ n)
    (hφ : ∀ (n : ℕ) (x : Λ),
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n)) (φ (n + 1) x) = φ n x) :
    ∃ f : Λ →+* R, ∀ (n : ℕ) (x : Λ), Ideal.Quotient.mk (I ^ n) (f x) = φ n x := by
  classical
  choose g hg hg' using fun x : Λ ↦
    existsUnique_forall_quotient_mk_eq I (fun n ↦ φ n x) (fun n ↦ hφ n x)
  refine ⟨{ toFun := g
            map_one' := (hg' 1 1 (fun n ↦ by simp)).symm
            map_mul' := fun x y ↦ (hg' (x * y) (g x * g y)
              (fun n ↦ by simp [hg x n, hg y n])).symm
            map_zero' := (hg' 0 0 (fun n ↦ by simp)).symm
            map_add' := fun x y ↦ (hg' (x + y) (g x + g y)
              (fun n ↦ by simp [hg x n, hg y n])).symm }, fun n x ↦ hg x n⟩

/-- A ring map into `R ⧸ I` which can be lifted one adic step at a time lifts to `R` itself,
provided `R` is `I`-adically complete. -/
private theorem exists_ringHom_of_liftStep {Λ R : Type*} [CommRing Λ] [CommRing R]
    (I : Ideal R) [IsAdicComplete I R] (P : ∀ n : ℕ, (Λ →+* R ⧸ I ^ n) → Prop)
    (ψ : Λ →+* R ⧸ I ^ 1) (hψ : P 1 ψ)
    (hlift : ∀ n : ℕ, 1 ≤ n → ∀ g : Λ →+* R ⧸ I ^ n, P n g →
        ∃ g' : Λ →+* R ⧸ I ^ (n + 1), P (n + 1) g' ∧
          ∀ x, Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n)) (g' x) = g x) :
    ∃ f : Λ →+* R, ∀ x, Ideal.Quotient.mk (I ^ 1) (f x) = ψ x := by
  classical
  have hsub : Subsingleton (R ⧸ I ^ 0) := Ideal.Quotient.subsingleton_iff.2 (by simp)
  choose L hLP hL using fun (n : ℕ) (hn : 1 ≤ n) (g : Λ →+* R ⧸ I ^ n) (hg : P n g) ↦
    hlift n hn g hg
  set ρ : ∀ n : ℕ, {g : Λ →+* R ⧸ I ^ (n + 1) // P (n + 1) g} :=
    fun n ↦ Nat.rec ⟨ψ, hψ⟩
      (fun k ih ↦ ⟨L (k + 1) (by lia) ih.1 ih.2, hLP (k + 1) (by lia) ih.1 ih.2⟩) n with hρ
  set φ : ∀ n : ℕ, Λ →+* R ⧸ I ^ n := fun n ↦
    Nat.casesOn n
      ({ toFun := fun _ ↦ 0, map_one' := Subsingleton.elim _ _,
         map_mul' := fun _ _ ↦ Subsingleton.elim _ _, map_zero' := rfl,
         map_add' := fun _ _ ↦ Subsingleton.elim _ _ } : Λ →+* R ⧸ I ^ 0)
      (fun k ↦ (ρ k).1) with hφdef
  have hcomp : ∀ (n : ℕ) (x : Λ),
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n)) (φ (n + 1) x) = φ n x := by
    intro n x
    cases n with
    | zero => exact Subsingleton.elim _ _
    | succ k => exact hL (k + 1) (by lia) (ρ k).1 (ρ k).2 x
  obtain ⟨f, hf⟩ := exists_ringHom_of_compatible I φ hcomp
  exact ⟨f, fun x ↦ hf 1 x⟩

/-- For `n ≥ 1` the kernel of `R ⧸ Iⁿ⁺¹ → R ⧸ Iⁿ` is nilpotent. -/
private theorem isNilpotent_ker_quotientFactor {R : Type*} [CommRing R] (I : Ideal R) {n : ℕ}
    (hn : 1 ≤ n) : IsNilpotent (RingHom.ker (Ideal.Quotient.factor
      (Ideal.pow_le_pow_right (I := I) (Nat.le_succ n)))) := by
  refine ⟨2, le_antisymm ?_ bot_le⟩
  rw [pow_two, Ideal.mul_le]
  intro r hr s hs
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := I ^ (n + 1)) r
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := I ^ (n + 1)) s
  rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hr hs
  have h1 : x * y ∈ I ^ (n + n) := by rw [pow_add]; exact Ideal.mul_mem_mul hr hs
  have hxy : x * y ∈ I ^ (n + 1) := Ideal.pow_le_pow_right (by lia) h1
  simp only [← map_mul]
  exact (Ideal.Quotient.eq_zero_iff_mem).2 hxy

/-- If `Λ` is formally smooth over `𝐙` and `R` is `I`-adically complete, then every ring map
`Λ → R ⧸ I` lifts to a ring map `Λ → R`. -/
private theorem exists_ringHom_of_formallySmooth_int {Λ R : Type*} [CommRing Λ] [CommRing R]
    (hΛ : Algebra.FormallySmooth ℤ Λ) (I : Ideal R) [IsAdicComplete I R] (ψ : Λ →+* R ⧸ I ^ 1) :
    ∃ f : Λ →+* R, ∀ x, Ideal.Quotient.mk (I ^ 1) (f x) = ψ x := by
  have := hΛ
  refine exists_ringHom_of_liftStep I (fun _ _ ↦ True) ψ trivial (fun n hn g _ ↦ ?_)
  refine Exists.imp (fun g' hg' ↦ ⟨trivial, hg'⟩) ?_
  set π : (R ⧸ I ^ (n + 1)) →ₐ[ℤ] R ⧸ I ^ n :=
    (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) (Nat.le_succ n))).toIntAlgHom with hπ
  have hsurj : Function.Surjective π :=
    Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (I := I) (Nat.le_succ n))
  have hnil : IsNilpotent (RingHom.ker (π : (R ⧸ I ^ (n + 1)) →+* R ⧸ I ^ n)) :=
    isNilpotent_ker_quotientFactor I hn
  exact ⟨(Algebra.FormallySmooth.liftOfSurjective g.toIntAlgHom π hsurj hnil).toRingHom,
    fun x ↦ Algebra.FormallySmooth.liftOfSurjective_apply g.toIntAlgHom π hsurj hnil x⟩

private theorem isHausdorff_and_isPrecomplete_map {A B : Type*} [CommRing A]
    [CommRing B] (f : A →+* B) (I : Ideal A) [IsAdicComplete I A] (e : A ≃+* B)
    (hmem : ∀ (n : ℕ) (x : B), x ∈ (I.map f) ^ n ↔ e.symm x ∈ I ^ n) :
    IsHausdorff (Ideal.map f I) B ∧ IsPrecomplete (Ideal.map f I) B := by
  constructor
  · refine ⟨fun x hx ↦ ?_⟩
    have h0 : e.symm x = 0 := by
      refine IsHausdorff.haus (I := I) inferInstance _ (fun n ↦ ?_)
      rw [SModEq.zero]
      have h := hx n
      rw [SModEq.zero] at h
      have h1 : x ∈ (I.map f) ^ n := by simpa using h
      simpa using (hmem n x).1 h1
    rw [← e.apply_symm_apply x, h0, map_zero]
  · refine ⟨fun {g} hg ↦ ?_⟩
    have hcompat : ∀ {m n : ℕ}, m ≤ n → (fun k ↦ e.symm (g k)) m ≡ (fun k ↦ e.symm (g k)) n
        [SMOD I ^ m • (⊤ : Submodule A A)] := by
      intro m n hmn
      rw [SModEq.sub_mem]
      have h1 := hg hmn
      rw [SModEq.sub_mem] at h1
      have h2 : g m - g n ∈ (I.map f) ^ m := by simpa using h1
      have h3 := (hmem m _).1 h2
      rw [map_sub] at h3
      simpa using h3
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) inferInstance hcompat
    refine ⟨e L, fun n ↦ ?_⟩
    rw [SModEq.sub_mem]
    have h1 := hL n
    rw [SModEq.sub_mem] at h1
    have h2 : e.symm (g n) - L ∈ I ^ n := by simpa using h1
    have h3 : e.symm (g n - e L) ∈ I ^ n := by
      rwa [map_sub, e.symm_apply_apply]
    simpa using (hmem n (g n - e L)).2 h3

/-- Adic completeness transports along a ring isomorphism. -/
private theorem isAdicComplete_map_of_bijective {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Bijective f) (I : Ideal A) [IsAdicComplete I A] :
    IsAdicComplete (I.map f) B := by
  set e : A ≃+* B := RingEquiv.ofBijective f hf with he
  have hef : ∀ a : A, e a = f a := fun a ↦ rfl
  have hmem : ∀ (n : ℕ) (x : B), x ∈ (I.map f) ^ n ↔ e.symm x ∈ I ^ n := by
    intro n x
    rw [← Ideal.map_pow, Ideal.mem_map_iff_of_surjective f hf.2]
    refine ⟨?_, fun h ↦ ⟨e.symm x, h, by rw [← hef, e.apply_symm_apply]⟩⟩
    rintro ⟨y, hy, rfl⟩
    rwa [← hef, e.symm_apply_apply]
  rw [isAdicComplete_iff]
  exact isHausdorff_and_isPrecomplete_map f I e hmem

/-! ### The datum both halves of the theorem are assembled from -/

/-- There are a field or Cohen ring `Λ` with maximal ideal generated by the residue characteristic
of `R`, and a local ring map `Λ → R` that is surjective onto the residue field. If the residue
characteristic is positive, then `Λ` is a Cohen ring. -/
def HasCoefficientRingHom (R : Type u) [CommRing R] [IsLocalRing R] : Prop :=
  ∃ (Λ : Type u) (_ : CommRing Λ) (_ : IsDomain Λ) (_ : IsLocalRing Λ),
    (IsField Λ ∨ IsCohenRing Λ) ∧
      (ringChar (ResidueField R) ≠ 0 → IsCohenRing Λ) ∧
      maximalIdeal Λ = Ideal.span {(ringChar (ResidueField R) : Λ)} ∧
        ∃ f : Λ →+* R, (∀ x : Λ, ¬ IsUnit x → f x ∈ maximalIdeal R) ∧
          Function.Surjective ((residue R).comp f)

/-- If `m ∈ J`, the quotient `A ⧸ J` is an algebra over `ZMod m`. -/
@[instance_reducible]
private noncomputable def zmodAlgebraQuotient {A : Type*} [CommRing A] (m : ℕ) (J : Ideal A)
    (h : (m : A) ∈ J) : Algebra (ZMod m) (A ⧸ J) :=
  have h0 : (m : A ⧸ J) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk J)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 h
  letI : CharP (A ⧸ J) (ringChar (A ⧸ J)) := ringChar.charP _
  (ZMod.castHom (ringChar.dvd h0) (A ⧸ J)).toAlgebra

/-- Every ring homomorphism between `ZMod m`-algebras is `ZMod m`-linear, the `ZMod m`-algebra
structure on a ring being unique (`RingHom.ext_zmod`). -/
private def zmodAlgHom {A B : Type*} [CommRing A] [CommRing B] (m : ℕ) [Algebra (ZMod m) A]
    [Algebra (ZMod m) B] (f : A →+* B) : A →ₐ[ZMod m] B :=
  { f with
    commutes' := fun r ↦ DFunLike.congr_fun
      (RingHom.ext_zmod (f.comp (algebraMap (ZMod m) A)) (algebraMap (ZMod m) B)) r }

/-- A ring map `f : Λ → R` lifting `g : Λ → R/𝔪` through `R/𝔪¹` is a lift of `g` to `R`. -/
private theorem residue_eq_of_quotient_mk_eq {Λ R : Type*} [CommRing Λ] [CommRing R]
    [IsLocalRing R] (f : Λ →+* R) (g : Λ →+* ResidueField R)
    (hf : ∀ x, Ideal.Quotient.mk (maximalIdeal R ^ 1) (f x) =
      (Ideal.quotEquivOfEq (pow_one (maximalIdeal R))).symm (g x)) (x : Λ) :
    residue R (f x) = g x := by
  have h : Ideal.quotEquivOfEq (pow_one (maximalIdeal R))
      (Ideal.Quotient.mk (maximalIdeal R ^ 1) (f x)) = g x := by
    rw [hf x]
    exact (Ideal.quotEquivOfEq (pow_one (maximalIdeal R))).apply_symm_apply _
  rwa [Ideal.quotEquivOfEq_mk] at h

/-- A field of characteristic zero is formally smooth over `𝐙`. -/
private theorem formallySmooth_int_of_charZero (κ : Type u) [Field κ] [CharZero κ] :
    Algebra.FormallySmooth ℤ κ := by
  obtain ⟨hsep, htfae⟩ := Algebra.isSeparableExtension_of_charZero_and_tfae ℚ κ
  have : Algebra.FormallySmooth ℚ κ := (htfae.out 1 6).mp (hsep inferInstance)
  have : Algebra.FormallySmooth ℤ ℚ :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors ℤ)
  exact Algebra.FormallySmooth.comp ℤ ℚ κ

/-- In residue characteristic zero the residue field is a coefficient ring. -/
private theorem hasCoefficientRingHom_of_charZero (R : Type u) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] [CharZero (ResidueField R)] :
    HasCoefficientRingHom R := by
  have hfs : Algebra.FormallySmooth ℤ (ResidueField R) := formallySmooth_int_of_charZero _
  obtain ⟨f, hf⟩ := exists_ringHom_of_formallySmooth_int hfs (maximalIdeal R)
    (Ideal.quotEquivOfEq (pow_one (maximalIdeal R))).symm.toRingHom
  have key : ∀ x : ResidueField R, residue R (f x) = x :=
    residue_eq_of_quotient_mk_eq f (RingHom.id _) hf
  refine ⟨ResidueField R, inferInstance, inferInstance, inferInstance,
    Or.inl (Field.toIsField _), ?_, ?_, f, fun x hx ↦ ?_, fun y ↦ ⟨y, key y⟩⟩
  · intro hc
    exact (hc (ringChar.eq_zero (R := ResidueField R))).elim
  · rw [ringChar.eq_zero (R := ResidueField R)]
    simpa using isField_iff_maximalIdeal_eq.1 (Field.toIsField (ResidueField R))
  · rw [not_not.1 (fun hx0 : x ≠ 0 ↦ hx (isUnit_iff_ne_zero.2 hx0)), map_zero]
    exact Submodule.zero_mem _

/-- Let `Λ` be a Cohen ring and `p ∈ 𝔪`. A ring map `g : Λ → R/𝔪ⁿ` that kills `pⁿ` lifts to a ring
map `Λ → R/𝔪ⁿ⁺¹` that kills `pⁿ⁺¹`. -/
private theorem exists_lift_quotient_pow_succ {R : Type u} [CommRing R] [IsLocalRing R] {p : ℕ}
    {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsCohenRing Λ] [CharP (ResidueField Λ) p]
    (hpR : (p : R) ∈ maximalIdeal R) {n : ℕ} (hn : 1 ≤ n) (g : Λ →+* R ⧸ maximalIdeal R ^ n)
    (hg : g ((p : Λ) ^ n) = 0) :
    ∃ g' : Λ →+* R ⧸ maximalIdeal R ^ (n + 1), g' ((p : Λ) ^ (n + 1)) = 0 ∧
      ∀ x, Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := maximalIdeal R) (Nat.le_succ n))
        (g' x) = g x := by
  have hpow : ((p ^ (n + 1) : ℕ) : R) ∈ maximalIdeal R ^ (n + 1) := by
    rw [Nat.cast_pow]
    exact Ideal.pow_mem_pow hpR _
  let I := Ideal.span {(p : Λ) ^ (n + 1)}
  have hI : (p : Λ) ^ (n + 1) ∈ I := Ideal.mem_span_singleton_self _
  let _ : Algebra (ZMod (p ^ (n + 1))) (Λ ⧸ I) :=
    zmodAlgebraQuotient _ _ (by rw [Nat.cast_pow]; exact hI)
  let _ := zmodAlgebraQuotient _ _ hpow
  let _ := zmodAlgebraQuotient _ _ (Ideal.pow_le_pow_right (Nat.le_succ n) hpow)
  have : Algebra.FormallySmooth (ZMod (p ^ (n + 1))) (Λ ⧸ I) :=
    IsCohenRing.formallySmooth_quotient_span_pow p (n + 1) Λ
  have hker : I ≤ RingHom.ker g := (Ideal.span_singleton_le_iff_mem _).mpr <| by
    rw [RingHom.mem_ker, pow_succ, map_mul, hg, zero_mul]
  let g₁ := zmodAlgHom (p ^ (n + 1)) (Ideal.Quotient.lift I g fun a ha ↦ hker ha)
  let π := zmodAlgHom (p ^ (n + 1))
    (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := maximalIdeal R) (Nat.le_succ n)))
  have hsurj : Function.Surjective π :=
    Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ n))
  have hnil : IsNilpotent (RingHom.ker π.toRingHom) :=
    isNilpotent_ker_quotientFactor (maximalIdeal R) hn
  refine ⟨(Algebra.FormallySmooth.liftOfSurjective g₁ π hsurj hnil).toRingHom.comp
    (Ideal.Quotient.mk I), ?_, fun x ↦ ?_⟩
  · rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hI, map_zero]
  · exact Algebra.FormallySmooth.liftOfSurjective_apply g₁ π hsurj hnil (Ideal.Quotient.mk I x)

private theorem hasCoefficientRingHom_of_residue_comp_eq (R : Type u) [CommRing R]
    [IsLocalRing R] (p : ℕ) [CharP (ResidueField R) p]
    (Λ : Type u) [CommRing Λ] [IsDomain Λ] [IsCohenRing Λ] (hmax : maximalIdeal Λ = Ideal.span {↑p})
    (e : ResidueField Λ ≃+* ResidueField R) (f : Λ →+* R)
    (key : ∀ x : Λ, residue R (f x) = e (residue Λ x)) : HasCoefficientRingHom R := by
  refine ⟨Λ, inferInstance, inferInstance, inferInstance, Or.inr inferInstance,
    (fun _ ↦ inferInstance), ?_, f,
    fun x hx ↦ ?_, fun y ↦ ?_⟩
  · rw [hmax, ringChar.eq (ResidueField R) p]
  · have hx' : residue Λ x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 ((mem_maximalIdeal x).2 hx)
    have hkx := key x
    rw [hx', map_zero] at hkx
    exact Ideal.Quotient.eq_zero_iff_mem.1 hkx
  · obtain ⟨z, hz⟩ := e.surjective y
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (I := maximalIdeal Λ) z
    refine ⟨w, ?_⟩
    change residue R (f w) = y
    rw [key w, show residue Λ w = z from hw, hz]

/-- In residue characteristic `p > 0` a Cohen ring with the same residue field is a coefficient
ring. -/
private theorem hasCoefficientRingHom_of_charP (R : Type u) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (p : ℕ) (hp : p ≠ 0)
    [CharP (ResidueField R) p] : HasCoefficientRingHom R := by
  have hpp : p.Prime := (CharP.char_is_prime_or_zero (ResidueField R) p).resolve_right hp
  obtain ⟨Λ, _, _, _, hmax, ⟨e⟩⟩ :=
    IsCohenRing.exists_residueField_ringEquiv p hpp (ResidueField R)
  have hcharΛ : CharP (ResidueField Λ) p :=
    charP_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective p
  have hpR : (p : R) ∈ maximalIdeal R := by
    have h0 : (p : ResidueField R) = 0 := CharP.cast_eq_zero (ResidueField R) p
    rw [← map_natCast (residue R) p] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.1 h0
  set ψ : Λ →+* R ⧸ maximalIdeal R ^ 1 :=
    (Ideal.quotEquivOfEq (pow_one (maximalIdeal R))).symm.toRingHom.comp
      (e.toRingHom.comp (residue Λ)) with hψdef
  have hψ : ψ ((p : Λ) ^ 1) = 0 := by
    have h0 : residue Λ ((p : Λ) ^ 1) = 0 := by
      refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
      rw [pow_one, hmax]
      exact Ideal.mem_span_singleton_self _
    have h1 : ψ ((p : Λ) ^ 1)
        = (Ideal.quotEquivOfEq (pow_one (maximalIdeal R))).symm
          (e (residue Λ ((p : Λ) ^ 1))) := by rw [hψdef]; rfl
    rw [h1, h0, map_zero]
    exact map_zero _
  obtain ⟨f, hf⟩ := exists_ringHom_of_liftStep (maximalIdeal R)
    (fun n g ↦ g ((p : Λ) ^ n) = 0) ψ hψ fun _ ↦ exists_lift_quotient_pow_succ hpR
  have key : ∀ x : Λ, residue R (f x) = e (residue Λ x) :=
    residue_eq_of_quotient_mk_eq f (e.toRingHom.comp (residue Λ)) hf
  exact hasCoefficientRingHom_of_residue_comp_eq R p Λ hmax e f key

/-- Every complete local ring carries the datum of `HasCoefficientRingHom`, by cases on the
characteristic of its residue field. -/
theorem hasCoefficientRingHom (R : Type u) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] : HasCoefficientRingHom R := by
  rcases eq_or_ne (ringChar (ResidueField R)) 0 with hp | hp
  · have : CharP (ResidueField R) 0 := hp ▸ ringChar.charP (ResidueField R)
    have := CharP.charP_to_charZero (ResidueField R)
    exact hasCoefficientRingHom_of_charZero R
  · have hcp : CharP (ResidueField R) (ringChar (ResidueField R)) := ringChar.charP _
    exact hasCoefficientRingHom_of_charP R (ringChar (ResidueField R)) hp

/-- Let `𝔪_Λ` be generated by a number `c` and be the inverse image of `𝔪_R` under `f : Λ → R`. Then
`c` also generates the contraction of `𝔪_R` to the image of `f`. -/
private theorem comap_maximalIdeal_range_eq_span {R Λ : Type*} [CommRing R] [IsLocalRing R]
    [CommRing Λ] [IsLocalRing Λ] (f : Λ →+* R) {c : ℕ}
    (hmax : maximalIdeal Λ = Ideal.span {(c : Λ)})
    (hmem : ∀ x, f x ∈ maximalIdeal R ↔ x ∈ maximalIdeal Λ) :
    (maximalIdeal R).comap f.range.subtype = Ideal.span {(c : f.range)} := by
  refine le_antisymm (fun a ha ↦ ?_) ?_
  · obtain ⟨x, rfl⟩ := f.rangeRestrict_surjective a
    have hx := (hmem x).1 ha
    rw [hmax, Ideal.mem_span_singleton'] at hx
    obtain ⟨y, hy⟩ := hx
    exact Ideal.mem_span_singleton'.2 ⟨f.rangeRestrict y, by
      rw [← map_natCast f.rangeRestrict c, ← map_mul, hy]⟩
  · rw [Ideal.span_singleton_le_iff_mem, ← map_natCast f.rangeRestrict c]
    exact (hmem _).2 (by rw [hmax]; exact Ideal.mem_span_singleton_self _)

/-- Let `Λ` be a field or a Cohen ring, with `𝔪_Λ` generated by a number `c` that also generates the
maximal ideal of the image of `f : Λ → R`. Then the image is complete. -/
private theorem isAdicComplete_maximalIdeal_range {R Λ : Type*} [CommRing R] [CommRing Λ]
    [IsDomain Λ] [IsLocalRing Λ] (hcase : IsField Λ ∨ IsCohenRing Λ) (f : Λ →+* R) {c : ℕ}
    (hmax : maximalIdeal Λ = Ideal.span {(c : Λ)}) [IsLocalRing f.range]
    (hmS : maximalIdeal f.range = Ideal.span {(c : f.range)}) [IsAdicComplete (maximalIdeal Λ) Λ] :
    IsAdicComplete (maximalIdeal f.range) f.range := by
  have hmap : maximalIdeal f.range = Ideal.map f.rangeRestrict (maximalIdeal Λ) := by
    rw [hmS, hmax, Ideal.map_span, Set.image_singleton, map_natCast]
  rw [hmap]
  rcases eq_or_ne (RingHom.ker f.rangeRestrict) ⊥ with hk | hk
  · exact isAdicComplete_map_of_bijective f.rangeRestrict
      ⟨(RingHom.injective_iff_ker_eq_bot _).2 hk, f.rangeRestrict_surjective⟩ _
  · have hnf : ¬ IsField Λ := fun h ↦ hk <| le_bot_iff.1 <|
      (le_maximalIdeal (RingHom.ker_ne_top _)).trans_eq (isField_iff_maximalIdeal_eq.1 h)
    have : IsCohenRing Λ := hcase.resolve_left hnf
    obtain ⟨k, hkk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hk
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 hmax)
    exact IsAdicComplete.of_isNilpotent _ ⟨k, by
      rw [Ideal.zero_eq_bot, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, hkk, hmax,
        Ideal.span_singleton_pow]⟩

/-- A field and a Cohen ring are complete local rings. -/
private theorem isAdicComplete_maximalIdeal_of_isField_or_isCohenRing (Λ : Type u)
    [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] (hcase : IsField Λ ∨ IsCohenRing Λ) :
    IsAdicComplete (maximalIdeal Λ) Λ := by
  rcases hcase with hfld | hcoh
  · refine IsAdicComplete.of_isNilpotent _ ⟨1, ?_⟩
    rw [pow_one, Ideal.zero_eq_bot]
    exact isField_iff_maximalIdeal_eq.1 hfld
  · have := hcoh; infer_instance

/-- The image of a map as in `HasCoefficientRingHom` is a coefficient ring of `R`. -/
private theorem exists_isCoefficientRing_of_hasCoefficientRingHom (R : Type u) [CommRing R]
    [IsLocalRing R] (h : HasCoefficientRingHom R) :
    ∃ Λ : LocalSubring R, Λ.IsCoefficientRing := by
  obtain ⟨Λ, _, _, _, hcase, -, hmax, f, hnu, hsurj⟩ := h
  have hunit (x : Λ) (hx : IsUnit (f x)) : IsUnit x := by
    by_contra hu
    exact (mem_maximalIdeal (f x)).1 (hnu x hu) hx
  have : IsLocalRing f.range := .of_surjective' f.rangeRestrict f.rangeRestrict_surjective
  have : IsLocalHom f.range.subtype := ⟨fun a ha ↦ by
    obtain ⟨x, rfl⟩ := f.rangeRestrict_surjective a
    exact (hunit x ha).map f.rangeRestrict⟩
  have hspan := comap_maximalIdeal_range_eq_span f hmax fun x ↦
    not_congr ⟨hunit x, fun hu ↦ hu.map f⟩
  have := isAdicComplete_maximalIdeal_of_isField_or_isCohenRing Λ hcase
  exact ⟨LocalSubring.mk f.range,
    { isLocalHom := inferInstance
      isAdicComplete := isAdicComplete_maximalIdeal_range hcase f hmax
        ((maximalIdeal_comap f.range.subtype).symm.trans hspan)
      residueField_map_surjective := fun y ↦ by
        obtain ⟨x, hx⟩ := hsurj y
        exact ⟨residue f.range (f.rangeRestrict x), by rwa [ResidueField.map_residue]⟩
      comap_maximalIdeal_eq_span_ringChar := hspan }⟩

private theorem exists_surjective_eval₂Hom_of_hasEval {Λ R : Type*} [CommRing Λ] [CommRing R]
    (I : Ideal R) [IsAdicComplete I R] {n : ℕ} (y : Fin n → R) (hy : Ideal.span (Set.range y) = I)
    (f : Λ →+* R) (hf : Function.Surjective ((Ideal.Quotient.mk I).comp f)) [WithIdeal Λ]
    [DiscreteTopology Λ] [WithIdeal R] [CompleteSpace R] [T2Space R]
    (ha : MvPowerSeries.HasEval y) :
    ∃ F : MvPowerSeries (Fin n) Λ →+* R, Function.Surjective F ∧ (∀ i, F (MvPowerSeries.X i) = y i)
      ∧ ∀ c : Λ, F (MvPowerSeries.C c) = f c := by
  set F : MvPowerSeries (Fin n) Λ →+* R :=
    MvPowerSeries.eval₂Hom (φ := f) continuous_of_discreteTopology ha with hFdef
  have hFc : ⇑F = MvPowerSeries.eval₂ f y := MvPowerSeries.coe_eval₂Hom _ _
  have hFX : ∀ i, F (MvPowerSeries.X i) = y i := fun i ↦ by
    rw [hFc]; exact MvPowerSeries.eval₂_X f y i
  have hFC : ∀ c : Λ, F (MvPowerSeries.C c) = f c := fun c ↦ by
    rw [hFc]; exact MvPowerSeries.eval₂_C f y c
  have hmapF : Ideal.map F
      (Ideal.span (Set.range (MvPowerSeries.X (σ := Fin n) (R := Λ)))) = I := by
    rw [Ideal.map_span, ← hy, ← Set.range_comp]
    exact congrArg _ (congrArg Set.range (funext hFX))
  have hhaus : IsHausdorff (Ideal.map F
      (Ideal.span (Set.range (MvPowerSeries.X (σ := Fin n) (R := Λ))))) R := by
    rw [hmapF]; infer_instance
  refine ⟨F, ?_, hFX, hFC⟩
  refine surjective_of_mk_map_comp_surjective (I := Ideal.span (Set.range
    (MvPowerSeries.X (σ := Fin n) (R := Λ)))) F fun b ↦ ?_
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨c, hc⟩ := hf (Ideal.Quotient.mk I r)
  refine ⟨MvPowerSeries.C c, ?_⟩
  rw [RingHom.comp_apply, hFC c, ← hr]
  exact Ideal.Quotient.eq.2 (by rw [hmapF]; exact Ideal.Quotient.eq.1 hc)

/-- Let `R` be `I`-adically complete with `I = (y_1, …, y_n)`, and `f : Λ → R` surjective modulo
`I`. Then the map `Λ[[x_1, …, x_n]] → R`, `x_i ↦ y_i`, is surjective. -/
@[sga "1 II 4.14" "special case"]
theorem exists_surjective_eval₂Hom {Λ R : Type*} [CommRing Λ] [CommRing R]
    (I : Ideal R) [IsAdicComplete I R] {n : ℕ} (y : Fin n → R)
    (hy : Ideal.span (Set.range y) = I) (f : Λ →+* R)
    (hf : Function.Surjective ((Ideal.Quotient.mk I).comp f)) :
    ∃ F : MvPowerSeries (Fin n) Λ →+* R, Function.Surjective F ∧
      (∀ i, F (MvPowerSeries.X i) = y i) ∧ ∀ c : Λ, F (MvPowerSeries.C c) = f c := by
  let _ : WithIdeal Λ := ⟨⊥⟩
  have : DiscreteTopology Λ := is_bot_adic_iff.1 rfl
  let _ : WithIdeal R := ⟨I⟩
  obtain ⟨hcs, ht2⟩ := (IsAdic.isAdicComplete_iff (I := I) rfl).1 ‹IsAdicComplete I R›
  have := hcs
  have := ht2
  have hyI : ∀ i, y i ∈ I := fun i ↦ hy ▸ Ideal.subset_span ⟨i, rfl⟩
  have ha : MvPowerSeries.HasEval y :=
    { hpow := fun i ↦ WithIdeal.isTopologicallyNilpotent_of_mem (hyI i)
      tendsto_zero := by simp [Filter.cofinite_eq_bot] }
  exact exists_surjective_eval₂Hom_of_hasEval I y hy f hf ha

/-- If `𝔪` is generated by `y_1, …, y_n` and `Λ → R` is a coefficient ring map, then
`Λ[[x_1, …, x_n]] → R`, `x_i ↦ y_i`, is surjective: it is surjective modulo `(x_1, …, x_n)` and
both sides are `(x_1, …, x_n)`-adically complete. -/
private theorem exists_surjective_mvPowerSeries_of_hasCoefficientRingHom (R : Type u) [CommRing R]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] (hFG : (maximalIdeal R).FG)
    (h : HasCoefficientRingHom R) :
    ∃ (n : ℕ) (Λ : Type u) (_ : CommRing Λ) (_ : IsDomain Λ),
      (IsField Λ ∨ IsCohenRing Λ) ∧
        ∃ f : MvPowerSeries (Fin n) Λ →+* R, Function.Surjective f := by
  obtain ⟨Λ, _, _, _, hcase, -, -, f, -, hf⟩ := h
  obtain ⟨n, y, hy⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hFG
  obtain ⟨F, hFsurj, -, -⟩ := exists_surjective_eval₂Hom (maximalIdeal R) y hy f hf
  exact ⟨n, Λ, inferInstance, inferInstance, hcase, F, hFsurj⟩

end DCAG.CompleteLocalRing.CohenStructure

open IsLocalRing
open DCAG.CompleteLocalRing.CohenStructure

/-- **Cohen structure theorem.**  Let `(R, 𝔪)` be a complete local ring.
1. `R` has a coefficient ring.
2. If `𝔪` is finitely generated, then `R` is a quotient of `Λ[[x_1, …, x_n]]` with `Λ` a field or a
   Cohen ring. -/
@[stacks 032A, ega
    "0 19.8.8" "(i)"]
theorem IsLocalRing.exists_isCoefficientRing_and_exists_surjective_mvPowerSeries
    (R : Type u) [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] :
    (∃ Λ : LocalSubring R, Λ.IsCoefficientRing) ∧
      ((maximalIdeal R).FG →
        ∃ (n : ℕ) (Λ : Type u) (_ : CommRing Λ) (_ : IsDomain Λ),
          (IsField Λ ∨ IsCohenRing Λ) ∧
            ∃ f : MvPowerSeries (Fin n) Λ →+* R, Function.Surjective f) :=
  ⟨exists_isCoefficientRing_of_hasCoefficientRingHom R (hasCoefficientRingHom R),
    fun hFG ↦ exists_surjective_mvPowerSeries_of_hasCoefficientRingHom R hFG
      (hasCoefficientRingHom R)⟩

attribute [stacks 0323 "Theorem 032A of the section, the Cohen structure theorem: a complete \
local ring `(R, 𝔪)` has a coefficient ring, and if `𝔪` is finitely generated then `R` is a \
quotient of `Λ[[x_1, …, x_n]]` with `Λ` a field or a Cohen ring. The section's opening notion, \
Definition 0324 of a complete local ring, is also registered under 0323, on \
`IsCompleteLocalRing`."]
  IsLocalRing.exists_isCoefficientRing_and_exists_surjective_mvPowerSeries
