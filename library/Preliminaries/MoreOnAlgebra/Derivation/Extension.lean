/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Derivation/Extension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.Tactic.LinearCombination

/-!
# Extending derivations

Let `R` be a ring and `D : R → R` a derivation, modelled as `Derivation ℤ R R`. Then `D` extends
to a derivation of the `I`-adic completion of `R`, and extends uniquely to a derivation of any
localization of `R`. If `R'` is a finite type `R`-algebra and `g ∈ R` is a nonzerodivisor in `R'`
such that `R[1/g] → R'[1/g]` is an isomorphism, then `g ^ N • D` extends to a derivation of `R'`
for some `N : ℕ`.

## Main definitions

* `DCAG.DerivationExtension.ExtendsAlong`: a derivation of `R'` extends a derivation of `R` along
  `R →+* R'`.
* `DCAG.DerivationExtension.locDeriv`: the extension of a derivation of `R` to a localization of
  `R`.

## Main results

* `DCAG.DerivationExtension.exists_derivation_adicCompletion`: a derivation extends to the
  `I`-adic completion.
* `DCAG.DerivationExtension.locDeriv_extendsAlong`: `locDeriv` extends the given derivation.

## References

* [Stacks project, Tag 07PE]
-/

@[expose] public section

namespace DCAG.DerivationExtension

/-- A derivation `D' : R' → R'` *extends* a derivation `D : R → R` along a ring map
`φ : R →+* R'` if `D' (φ r) = φ (D r)` for all `r ∈ R`. -/
def ExtendsAlong {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (D : Derivation ℤ R R) (D' : Derivation ℤ R' R') : Prop :=
  ∀ r : R, D' (φ r) = φ (D r)

/-! ### Extension to a localization -/

section Localization

open TrivSqZeroExt

variable {R : Type*} [CommRing R] (D : Derivation ℤ R R) (S : Submonoid R)
  (L : Type*) [CommRing L] [Algebra R L] [IsLocalization S L]

/-- The ring hom `R →+* DualNumber L`, `r ↦ (ι r, ι (D r))`, that encodes the
derivation `D` together with the canonical map `R → L`. -/
noncomputable def locDualHom : R →+* DualNumber L where
  toFun r := TrivSqZeroExt.inl (algebraMap R L r) + TrivSqZeroExt.inr (algebraMap R L (D r))
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_mul' := by
    intro a b
    apply TrivSqZeroExt.ext
    · simp [fst_mul, map_mul]
    · simp only [snd_add, snd_inl, snd_inr, snd_mul, fst_add, fst_inl, fst_inr,
        add_zero, zero_add, op_smul_eq_smul, smul_eq_mul]
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul]
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' := by
    intro a b
    apply TrivSqZeroExt.ext <;>
      simp only [snd_add, snd_inl, snd_inr, fst_add, fst_inl, fst_inr, map_add, add_zero, zero_add]

/-- The first component of `locDualHom D L r` is the image of `r` in `L`. -/
@[simp] lemma fst_locDualHom (r : R) : (locDualHom D L r).fst = algebraMap R L r := by
  simp [locDualHom, fst_add, fst_inl]

/-- The second component of `locDualHom D L r` is the image of `D r` in `L`. -/
@[simp] lemma snd_locDualHom (r : R) : (locDualHom D L r).snd = algebraMap R L (D r) := by
  simp only [locDualHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, snd_add, snd_inl,
    snd_inr, zero_add]

/-- The ring hom `locDualHom D L` sends every element of `S` to a unit. -/
lemma isUnit_locDualHom : ∀ y : S, IsUnit (locDualHom D L y) := fun y => by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_locDualHom]
  exact IsLocalization.map_units L y

/-- The ring hom `L →+* DualNumber L` extending `locDualHom D L` along `R → L`. -/
noncomputable def locDualLift : L →+* DualNumber L :=
  IsLocalization.lift (isUnit_locDualHom D S L)

/-- The ring hom `locDualLift D S L` agrees with `locDualHom D L` on the image of `R`. -/
@[simp] lemma locDualLift_algebraMap (r : R) :
    locDualLift D S L (algebraMap R L r) = locDualHom D L r :=
  IsLocalization.lift_eq (isUnit_locDualHom D S L) r

/-- The first component of `locDualLift D S L x` is `x`. -/
@[simp] lemma fst_locDualLift (x : L) : (locDualLift D S L x).fst = x := by
  have h : (TrivSqZeroExt.fstHom ℤ L L).toRingHom.comp (locDualLift D S L) = RingHom.id L := by
    apply IsLocalization.ringHom_ext S
    ext r
    simp
  simpa using RingHom.congr_fun h x

/-- The derivation of the localization `L` extending `D` along `R → L`. -/
@[stacks 07PE "(2): the extension itself"]
noncomputable def locDeriv : Derivation ℤ L L where
  toLinearMap :=
    (((TrivSqZeroExt.sndHom L L).toAddMonoidHom.comp
      (locDualLift D S L).toAddMonoidHom)).toIntLinearMap
  map_one_eq_zero' := by
    change (locDualLift D S L 1).snd = 0
    simp [map_one]
  leibniz' := by
    intro a b
    change (locDualLift D S L (a * b)).snd
      = a • (locDualLift D S L b).snd + b • (locDualLift D S L a).snd
    rw [map_mul, snd_mul, fst_locDualLift, fst_locDualLift]
    simp only [op_smul_eq_smul, smul_eq_mul]

/-- The value of `locDeriv D S L` at `x` is the second component of `locDualLift D S L x`. -/
lemma locDeriv_apply (x : L) : locDeriv D S L x = (locDualLift D S L x).snd := rfl

/-- The derivation `locDeriv D S L` extends `D` along `R → L`. -/
@[simp] lemma locDeriv_algebraMap (r : R) :
    locDeriv D S L (algebraMap R L r) = algebraMap R L (D r) := by
  rw [locDeriv_apply, locDualLift_algebraMap, snd_locDualHom]

/-- `locDeriv D S L` extends `D` along the canonical map `R → L`. -/
@[stacks 07PE "(2): the extension property of `locDeriv`"]
lemma locDeriv_extendsAlong : ExtendsAlong (algebraMap R L) D (locDeriv D S L) :=
  locDeriv_algebraMap D S L

end Localization

/-! ### Extension to the `I`-adic completion -/

section Adic

variable {R : Type*} [CommRing R] (D : Derivation ℤ R R) (I : Ideal R)

/-- A derivation `D` sends `I ^ (n + 1)` into `I ^ n`. -/
lemma map_mem_pow_of_mem_pow_succ (n : ℕ) {x : R} (hx : x ∈ I ^ (n + 1)) : D x ∈ I ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine Submodule.add_mem _ (Ideal.mul_mem_right _ _ ha) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul hb (ih ha)
    · intro y z hy hz
      rw [map_add]
      exact add_mem hy hz

/-- A derivation `D` maps `I ^ (n + 1) • ⊤` into `I ^ n • ⊤`. -/
lemma map_mem_pow_smul_top (n : ℕ) :
    ∀ x ∈ (I ^ (n + 1) • (⊤ : Submodule R R)),
      (D : R →ₗ[ℤ] R) x ∈ (I ^ n • (⊤ : Submodule R R)) := by
  intro x hx
  rw [smul_eq_mul, Ideal.mul_top] at hx ⊢
  exact map_mem_pow_of_mem_pow_succ D I n hx

/-- The ℤ-linear map `R ⧸ I ^ (n + 1) • ⊤ → R ⧸ I ^ n • ⊤` induced by `D`. -/
noncomputable def derivMod (n : ℕ) :
    (R ⧸ (I ^ (n + 1) • (⊤ : Submodule R R))) →ₗ[ℤ] (R ⧸ (I ^ n • (⊤ : Submodule R R))) :=
  Submodule.mapQ ((I ^ (n + 1) • (⊤ : Submodule R R)).restrictScalars ℤ)
    ((I ^ n • (⊤ : Submodule R R)).restrictScalars ℤ) (D : R →ₗ[ℤ] R)
    (map_mem_pow_smul_top D I n)

/-- For `m ≤ n`, the maps `derivMod` commute with the transition maps of the `I`-adic completion
on the class of any `r : R`. -/
lemma transitionMap_derivMod_mk {m n : ℕ} (hmn : m ≤ n) (r : R) :
    AdicCompletion.transitionMap I R hmn
        (derivMod D I n (Submodule.Quotient.mk r))
      = derivMod D I m
          (AdicCompletion.transitionMap I R (Nat.succ_le_succ hmn) (Submodule.Quotient.mk r)) := by
  rfl

/-- The map of `AdicCompletion I R` sending `x` to the compatible family
`n ↦ derivMod D I n (x.val (n + 1))`. -/
noncomputable def adicDerivFun (x : AdicCompletion I R) : AdicCompletion I R :=
  ⟨fun n => derivMod D I n (x.val (n + 1)), by
    intro m n hmn
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
    simp only
    rw [← hr, transitionMap_derivMod_mk D I hmn r, hr,
      x.property (Nat.succ_le_succ hmn)]⟩

/-- The `n`-th component of `adicDerivFun D I x` is `derivMod D I n (x.val (n + 1))`. -/
@[simp] lemma adicDerivFun_val (x : AdicCompletion I R) (n : ℕ) :
    (adicDerivFun D I x).val n = derivMod D I n (x.val (n + 1)) := rfl

end Adic

/-- A derivation `D` on a ring `R` extends, along the canonical map `R → AdicCompletion I R`, to a
derivation of the `I`-adic completion of `R`. -/
@[stacks 07PE "(1)"]
theorem exists_derivation_adicCompletion
    (R : Type*) [CommRing R] (D : Derivation ℤ R R) (I : Ideal R) :
    ∃ Dcompl : Derivation ℤ (AdicCompletion I R) (AdicCompletion I R),
      ExtendsAlong (algebraMap R (AdicCompletion I R)) D Dcompl := by
  let L : AdicCompletion I R →ₗ[ℤ] AdicCompletion I R :=
    { toFun := adicDerivFun D I
      map_add' x y := AdicCompletion.ext fun n => by
        simp only [adicDerivFun_val, AdicCompletion.val_add_apply, map_add]
      map_smul' z x := AdicCompletion.ext fun n => by
        simp only [adicDerivFun_val, AdicCompletion.val_smul_apply, RingHom.id_apply, map_smul] }
  have hleib : ∀ a b : AdicCompletion I R, L (a * b) = a • L b + b • L a := by
    intro a b
    apply AdicCompletion.ext
    intro n
    change (adicDerivFun D I (a * b)).val n
      = (a • adicDerivFun D I b + b • adicDerivFun D I a).val n
    simp only [smul_eq_mul, AdicCompletion.val_add_apply, AdicCompletion.val_mul, adicDerivFun_val]
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (a.val (n + 1))
    obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (b.val (n + 1))
    have han : a.val n = Submodule.Quotient.mk r := by
      have := a.property (Nat.le_succ n); rw [← this, ← hr]; rfl
    have hbn : b.val n = Submodule.Quotient.mk s := by
      have := b.property (Nat.le_succ n); rw [← this, ← hs]; rfl
    rw [← hr, ← hs, han, hbn]
    have hleib2 : D (r * s) = r * D s + s * D r := by
      rw [Derivation.leibniz]; simp only [smul_eq_mul]
    change Submodule.Quotient.mk (D (r * s))
      = Submodule.Quotient.mk r * Submodule.Quotient.mk (D s)
        + Submodule.Quotient.mk s * Submodule.Quotient.mk (D r)
    rw [hleib2]
    rfl
  exact ⟨Derivation.mk' L hleib, fun r => AdicCompletion.ext fun n => rfl⟩

end DCAG.DerivationExtension
