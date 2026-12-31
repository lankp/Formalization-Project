/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/NaiveCotangent/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Mathlib.RingTheory.Extension.Cotangent.LocalizationAway
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init

/-!
# The naive cotangent complex and localization

For a ring map `A → B` and a presentation `α : P = A[x_i] → B` with kernel `I`, the naive cotangent
complex is the two term complex `NL(α) = (I/I² → Ω_{P/A} ⊗ B)`.

## Main results

* `Algebra.Generators.exists_cotangentComplex_comp_localizationAway_eq_prodMap`:
  `NL(β) ≅ NL(α) ⊗_B B_g ⊕ NL(B[x] → B_g)` for the presentation `β : P[x] → B_g`, `x ↦ 1/g`.
* `Algebra.Generators.nonempty_cotangent_baseChange_prod_linearEquiv_of_isLocalizationAway`:
  `(I/I²)_g ⊕ S_g^κ ≅ J/J² ⊕ S_g^ι` for presentations of `S` and `S_g` with finite sets `ι` and `κ`
  of variables and kernels `I` and `J`.
-/

@[expose] public section

universe w u₁ u₂ u₃

/-! ### Localization at a multiplicative subset -/

/-! ## Transvections of a product of modules -/

section Transvection

variable {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- The transvection `(x, y) ↦ (x + u y, y)` of `M × N` along `u : N →ₗ[A] M`, the linear
automorphism with matrix `[[1, u], [0, 1]]`. -/
@[sga "6 X 6.4" "more general"]
private def transvection (u : N →ₗ[A] M) : (M × N) ≃ₗ[A] (M × N) :=
  (LinearEquiv.prodComm A M N).trans
    (((LinearEquiv.refl A N).skewProd (LinearEquiv.refl A M) u).trans
      (LinearEquiv.prodComm A N M))

private lemma transvection_apply (u : N →ₗ[A] M) (x : M × N) :
    transvection u x = (x.1 + u x.2, x.2) := by
  simp [transvection]

private lemma transvection_symm_apply (u : N →ₗ[A] M) (x : M × N) :
    (transvection u).symm x = (x.1 - u x.2, x.2) := by
  simp [transvection, sub_eq_add_neg]

end Transvection

/-! ### Localization away from an element -/

section

open TensorProduct MvPolynomial Algebra Algebra.Generators

variable {R : Type u₁} {S : Type u₂} [CommRing R] [CommRing S] [Algebra R S]
variable {T : Type u₃} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
variable {ι : Type w}

private lemma aeval_pderiv_C_mul_X_sub_one (g : S) (v : Unit → T) :
    (aeval v) ((pderiv ()) (C g * X () - 1)) = algebraMap S T g := by
  simp only [map_sub, pderiv_C_mul, pderiv_X_self, mul_one, pderiv_one, sub_zero, algHom_C]

section LocalizationAway

variable (g : S) [IsLocalization.Away g T]

/-- The differential of the naive cotangent complex of the canonical presentation
`S[x] → S_g`, `x ↦ 1/g` sends the class of `g x - 1` to `g dx`. -/
private lemma cotangentComplex_cMulXSubOneCotangent :
    (localizationAway T g).toExtension.cotangentComplex (cMulXSubOneCotangent T g) =
      algebraMap S T g • (localizationAway T g).cotangentSpaceBasis () := by
  apply (localizationAway T g).cotangentSpaceBasis.repr.injective
  rw [cMulXSubOneCotangent, Extension.cotangentComplex_mk, map_smul, Module.Basis.repr_self]
  refine Finsupp.ext fun j ↦ ?_
  obtain ⟨⟩ := j
  rw [cotangentSpaceBasis_repr_one_tmul, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]
  exact aeval_pderiv_C_mul_X_sub_one g _

/-- The differential of the naive cotangent complex of the canonical presentation
`S[x] → S_g`, `x ↦ 1/g`, as a linear equivalence: both terms are free of rank one, on `g x - 1`
and on `dx`, and the differential is multiplication by the unit `g`. -/
private noncomputable def cotangentComplexEquivAway :
    (localizationAway T g).toExtension.Cotangent ≃ₗ[T]
      (localizationAway T g).toExtension.CotangentSpace :=
  (basisCotangentAway T g).equiv
    ((localizationAway T g).cotangentSpaceBasis.unitsSMul fun _ ↦
      (IsLocalization.Away.algebraMap_isUnit (S := T) g).unit) (Equiv.refl Unit)

private lemma cotangentComplexEquivAway_toLinearMap :
    (cotangentComplexEquivAway (T := T) g).toLinearMap =
      (localizationAway T g).toExtension.cotangentComplex := by
  refine (basisCotangentAway T g).ext fun i ↦ ?_
  obtain ⟨⟩ := i
  rw [LinearEquiv.coe_coe, cotangentComplexEquivAway, Module.Basis.equiv_apply,
    Module.Basis.unitsSMul_apply, Units.smul_def, IsUnit.unit_spec, basisCotangentAway_apply,
    cotangentComplex_cMulXSubOneCotangent]

private lemma cotangentComplexEquivAway_symm_cotangentComplex
    (b : (localizationAway T g).toExtension.Cotangent) :
    (cotangentComplexEquivAway (T := T) g).symm
      ((localizationAway T g).toExtension.cotangentComplex b) = b := by
  rw [← cotangentComplexEquivAway_toLinearMap g]
  exact (cotangentComplexEquivAway (T := T) g).symm_apply_apply b

variable (P : Generators R S ι)

private lemma relation_mem_ker :
    rename Sum.inr (P.σ g) * X (Sum.inl ()) - 1 ∈ ((localizationAway T g).comp P).ker := by
  rw [comp_localizationAway_ker (T := T) g P (P.σ g) (by simp)]
  exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)

/-- The class of `f x - 1` in `J/J²`, for `f = P.σ g ∈ P` the chosen preimage of `g`. -/
private noncomputable def relCotangent :
    ((localizationAway T g).comp P).toExtension.Cotangent :=
  Extension.Cotangent.mk ⟨_, relation_mem_ker g P⟩

private lemma map_ofComp_relCotangent :
    Extension.Cotangent.map ((localizationAway T g).ofComp P).toExtensionHom
        (relCotangent g P) = cMulXSubOneCotangent T g := by
  rw [relCotangent, Extension.Cotangent.map_mk]
  congr 1
  exact Subtype.ext (toAlgHom_ofComp_localizationAway P g)

/-- The splitting of `0 → Ω_{P/A} ⊗ B_g → Ω_{P[x]/A} ⊗ B_g → Ω_{B[x]/B} ⊗ B_g → 0` by `dx`,
with the summand `Ω_{P/A} ⊗ B_g` first. -/
private noncomputable def cotangentSpaceCompEquiv :
    ((localizationAway T g).comp P).toExtension.CotangentSpace ≃ₗ[T]
      T ⊗[S] P.toExtension.CotangentSpace ×
        (localizationAway T g).toExtension.CotangentSpace :=
  (CotangentSpace.compEquiv (localizationAway T g) P).trans (LinearEquiv.prodComm T _ _)

private lemma cotangentSpaceCompEquiv_symm_comp_inl :
    (cotangentSpaceCompEquiv g P).symm.toLinearMap ∘ₗ LinearMap.inl T _ _ =
      (Extension.CotangentSpace.map
        ((localizationAway T g).toComp P).toExtensionHom).liftBaseChange T := by
  rw [← CotangentSpace.compEquiv_symm_inr (localizationAway T g) P]
  ext a
  simp [cotangentSpaceCompEquiv]

private lemma snd_comp_cotangentSpaceCompEquiv :
    LinearMap.snd T _ _ ∘ₗ (cotangentSpaceCompEquiv g P).toLinearMap =
      Extension.CotangentSpace.map ((localizationAway T g).ofComp P).toExtensionHom := by
  rw [← CotangentSpace.fst_compEquiv (localizationAway T g) P]
  ext a
  simp [cotangentSpaceCompEquiv]

/-- The splitting of `(I/I²)_g → J/J² → (gx-1)/(gx-1)² → 0` by the class of `f x - 1`. -/
private noncomputable def cotangentCompEquiv :
    ((localizationAway T g).comp P).toExtension.Cotangent ≃ₗ[T]
      T ⊗[S] P.toExtension.Cotangent × (localizationAway T g).toExtension.Cotangent :=
  cotangentCompLocalizationAwayEquiv g P (map_ofComp_relCotangent g P)

private lemma cotangentCompEquiv_symm_comp_inl :
    (cotangentCompEquiv g P).symm.toLinearMap ∘ₗ LinearMap.inl T _ _ =
      (Extension.Cotangent.map
        ((localizationAway T g).toComp P).toExtensionHom).liftBaseChange T :=
  cotangentCompLocalizationAwayEquiv_symm_comp_inl g P (map_ofComp_relCotangent g P)

private lemma snd_comp_cotangentCompEquiv :
    LinearMap.snd T _ _ ∘ₗ (cotangentCompEquiv g P).toLinearMap =
      Extension.Cotangent.map ((localizationAway T g).ofComp P).toExtensionHom :=
  snd_comp_cotangentCompLocalizationAwayEquiv g P (map_ofComp_relCotangent g P)

/-- The splitting by `f x - 1` is a section of `J/J² → (gx-1)/(gx-1)²`. -/
private lemma map_ofComp_cotangentCompEquiv_symm_inr
    (b : (localizationAway T g).toExtension.Cotangent) :
    Extension.Cotangent.map ((localizationAway T g).ofComp P).toExtensionHom
        ((cotangentCompEquiv g P).symm (LinearMap.inr T _ _ b)) = b := by
  rw [← DFunLike.congr_fun (snd_comp_cotangentCompEquiv g P)
    ((cotangentCompEquiv g P).symm (LinearMap.inr T _ _ b))]
  simp

/-- The off-diagonal entry of the differential of `NL(β)` read in the splittings
`J/J² = (I/I²)_g ⊕ B_g (f x - 1)` and `Ω_{P[x]/A} ⊗ B_g = Ω_{P/A} ⊗ B_g ⊕ B_g dx`: it sends
`g dx` to the `Ω_{P/A} ⊗ B_g`-component of `d(f x - 1) = x df + f dx`, that is to `g⁻¹df`. -/
private noncomputable def shearMap :
    (localizationAway T g).toExtension.CotangentSpace →ₗ[T]
      T ⊗[S] P.toExtension.CotangentSpace :=
  LinearMap.fst T _ _ ∘ₗ (cotangentSpaceCompEquiv g P).toLinearMap ∘ₗ
    ((localizationAway T g).comp P).toExtension.cotangentComplex ∘ₗ
    (cotangentCompEquiv g P).symm.toLinearMap ∘ₗ LinearMap.inr T _ _ ∘ₗ
    (cotangentComplexEquivAway g).symm.toLinearMap

private lemma shearMap_cotangentComplex (b : (localizationAway T g).toExtension.Cotangent) :
    shearMap g P ((localizationAway T g).toExtension.cotangentComplex b) =
      (cotangentSpaceCompEquiv g P
        (((localizationAway T g).comp P).toExtension.cotangentComplex
          ((cotangentCompEquiv g P).symm (LinearMap.inr T _ _ b)))).1 := by
  simp only [shearMap, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.fst_apply, cotangentComplexEquivAway_symm_cotangentComplex]

/-- The `Ω_{B[x]/B} ⊗ B_g`-component of the differential of `NL(β)` is the differential of
`NL(B[x] → B_g)`. -/
private lemma snd_cotangentSpaceCompEquiv_cotangentComplex
    (z : ((localizationAway T g).comp P).toExtension.Cotangent) :
    (cotangentSpaceCompEquiv g P
        (((localizationAway T g).comp P).toExtension.cotangentComplex z)).2 =
      (localizationAway T g).toExtension.cotangentComplex
        (Extension.Cotangent.map ((localizationAway T g).ofComp P).toExtensionHom z) := by
  have h := DFunLike.congr_fun (snd_comp_cotangentSpaceCompEquiv g P)
    (((localizationAway T g).comp P).toExtension.cotangentComplex z)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.snd_apply] at h
  rw [h, Extension.CotangentSpace.map_cotangentComplex]

/-- On the summand `(I/I²)_g` of `J/J²` the differential of `NL(β)` is the differential of
`NL(α) ⊗_B B_g`. -/
private lemma cotangentSpaceCompEquiv_cotangentComplex_inl
    (a : T ⊗[S] P.toExtension.Cotangent) :
    cotangentSpaceCompEquiv g P
        (((localizationAway T g).comp P).toExtension.cotangentComplex
          ((cotangentCompEquiv g P).symm (LinearMap.inl T _ _ a))) =
      (P.toExtension.cotangentComplex.baseChange T a, 0) := by
  rw [show (cotangentCompEquiv g P).symm (LinearMap.inl T _ _ a) =
      (Extension.Cotangent.map
        ((localizationAway T g).toComp P).toExtensionHom).liftBaseChange T a from
    DFunLike.congr_fun (cotangentCompEquiv_symm_comp_inl g P) a,
    ← LinearMap.comp_apply, ← H1Cotangent.map_comp_cotangentComplex_baseChange,
    LinearMap.comp_apply, ← cotangentSpaceCompEquiv_symm_comp_inl g P]
  simp

/-- On the summand `B_g (f x - 1)` of `J/J²` the differential of `NL(β)` is
`d(f x - 1) = x df + f dx`: its `Ω_{B[x]/B} ⊗ B_g`-component is `g dx`, the differential of
`NL(B[x] → B_g)`, and its `Ω_{P/A} ⊗ B_g`-component is `shearMap` of that. -/
private lemma cotangentSpaceCompEquiv_cotangentComplex_inr
    (b : (localizationAway T g).toExtension.Cotangent) :
    cotangentSpaceCompEquiv g P
        (((localizationAway T g).comp P).toExtension.cotangentComplex
          ((cotangentCompEquiv g P).symm (LinearMap.inr T _ _ b))) =
      (shearMap g P ((localizationAway T g).toExtension.cotangentComplex b),
        (localizationAway T g).toExtension.cotangentComplex b) :=
  Prod.ext (shearMap_cotangentComplex g P b).symm
    (by rw [snd_cotangentSpaceCompEquiv_cotangentComplex,
      map_ofComp_cotangentCompEquiv_symm_inr])

/-- The differential of `NL(β)` is triangular in the splittings `J/J² = (I/I²)_g ⊕ B_g (f x - 1)`
and `Ω_{P[x]/A} ⊗ B_g = Ω_{P/A} ⊗ B_g ⊕ B_g dx`. -/
private lemma cotangentSpaceCompEquiv_cotangentComplex
    (z : ((localizationAway T g).comp P).toExtension.Cotangent) :
    cotangentSpaceCompEquiv g P
        (((localizationAway T g).comp P).toExtension.cotangentComplex z) =
      (P.toExtension.cotangentComplex.baseChange T (cotangentCompEquiv g P z).1 +
          shearMap g P ((localizationAway T g).toExtension.cotangentComplex
            (cotangentCompEquiv g P z).2),
        (localizationAway T g).toExtension.cotangentComplex (cotangentCompEquiv g P z).2) := by
  set a := (cotangentCompEquiv g P z).1 with ha
  set b := (cotangentCompEquiv g P z).2 with hb
  have hz : z = (cotangentCompEquiv g P).symm (LinearMap.inl T _ _ a) +
      (cotangentCompEquiv g P).symm (LinearMap.inr T _ _ b) := by
    rw [← map_add, ← (cotangentCompEquiv g P).symm_apply_apply z]
    congr 1
    simp [ha, hb]
  rw [hz, map_add, map_add, cotangentSpaceCompEquiv_cotangentComplex_inl,
    cotangentSpaceCompEquiv_cotangentComplex_inr, Prod.mk_add_mk, zero_add]

/-- The splitting of `0 → Ω_{P/A} ⊗ B_g → Ω_{P[x]/A} ⊗ B_g → Ω_{B[x]/B} ⊗ B_g → 0` by
`g⁻²df + dx`: the splitting by `dx` sheared by `shearMap`. -/
private noncomputable def cotangentSpaceCompEquivShear :
    ((localizationAway T g).comp P).toExtension.CotangentSpace ≃ₗ[T]
      T ⊗[S] P.toExtension.CotangentSpace ×
        (localizationAway T g).toExtension.CotangentSpace :=
  (cotangentSpaceCompEquiv g P).trans (transvection (-shearMap (T := T) g P))

private lemma cotangentSpaceCompEquivShear_apply
    (x : ((localizationAway T g).comp P).toExtension.CotangentSpace) :
    cotangentSpaceCompEquivShear g P x =
      transvection (-shearMap (T := T) g P) (cotangentSpaceCompEquiv g P x) := by
  rw [cotangentSpaceCompEquivShear, LinearEquiv.trans_apply]

private lemma cotangentSpaceCompEquivShear_symm_apply
    (p : T ⊗[S] P.toExtension.CotangentSpace ×
      (localizationAway T g).toExtension.CotangentSpace) :
    (cotangentSpaceCompEquivShear g P).symm p =
      (cotangentSpaceCompEquiv g P).symm ((transvection (-shearMap (T := T) g P)).symm p) := by
  rw [cotangentSpaceCompEquivShear, LinearEquiv.symm_trans_apply]

/-- The splittings by `f x - 1` and by `g⁻²df + dx` are compatible with the differentials, i.e.
they identify `NL(β)` with `NL(α) ⊗_B B_g ⊕ NL(B[x] → B_g)`. -/
private lemma cotangentSpaceCompEquivShear_comp_cotangentComplex :
    (cotangentSpaceCompEquivShear g P).toLinearMap ∘ₗ
        ((localizationAway T g).comp P).toExtension.cotangentComplex =
      (P.toExtension.cotangentComplex.baseChange T).prodMap
          (localizationAway T g).toExtension.cotangentComplex ∘ₗ
        (cotangentCompEquiv g P).toLinearMap := by
  refine LinearMap.ext fun z ↦ ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    cotangentSpaceCompEquivShear_apply, cotangentSpaceCompEquiv_cotangentComplex,
    transvection_apply, LinearMap.neg_apply, add_neg_cancel_right, LinearMap.prodMap_apply]

private lemma cotangentSpaceCompEquivShear_symm_comp_inl :
    (cotangentSpaceCompEquivShear g P).symm.toLinearMap ∘ₗ LinearMap.inl T _ _ =
      (Extension.CotangentSpace.map
        ((localizationAway T g).toComp P).toExtensionHom).liftBaseChange T := by
  rw [← cotangentSpaceCompEquiv_symm_comp_inl g P]
  refine LinearMap.ext fun a ↦ ?_
  simp [cotangentSpaceCompEquivShear_symm_apply, transvection_symm_apply]

private lemma snd_comp_cotangentSpaceCompEquivShear :
    LinearMap.snd T _ _ ∘ₗ (cotangentSpaceCompEquivShear g P).toLinearMap =
      Extension.CotangentSpace.map ((localizationAway T g).ofComp P).toExtensionHom := by
  rw [← snd_comp_cotangentSpaceCompEquiv g P]
  refine LinearMap.ext fun z ↦ ?_
  simp [cotangentSpaceCompEquivShear_apply, transvection_apply]

end LocalizationAway

namespace Algebra.Generators

/-- Let `α : P = A[x_i, i ∈ ι] → B` be a presentation of an `A`-algebra, `g ∈ B`, and let
`β : P[x] → B_g`, `x ↦ 1/g`, be the induced presentation of the localization. Then
`NL(β) ≅ NL(α) ⊗_B B_g ⊕ NL(B[x] → B_g)`, compatibly with the canonical maps. -/
theorem exists_cotangentComplex_comp_localizationAway_eq_prodMap
    (g : S) [IsLocalization.Away g T] (P : Generators R S ι) :
    ∃ (e : ((localizationAway T g).comp P).toExtension.Cotangent ≃ₗ[T]
        T ⊗[S] P.toExtension.Cotangent × (localizationAway T g).toExtension.Cotangent)
      (e' : ((localizationAway T g).comp P).toExtension.CotangentSpace ≃ₗ[T]
        T ⊗[S] P.toExtension.CotangentSpace ×
          (localizationAway T g).toExtension.CotangentSpace),
      e'.toLinearMap ∘ₗ ((localizationAway T g).comp P).toExtension.cotangentComplex =
          (P.toExtension.cotangentComplex.baseChange T).prodMap
            (localizationAway T g).toExtension.cotangentComplex ∘ₗ e.toLinearMap ∧
        e.symm.toLinearMap ∘ₗ LinearMap.inl T _ _ =
          (Extension.Cotangent.map
            ((localizationAway T g).toComp P).toExtensionHom).liftBaseChange T ∧
        LinearMap.snd T _ _ ∘ₗ e.toLinearMap =
          Extension.Cotangent.map ((localizationAway T g).ofComp P).toExtensionHom ∧
        e'.symm.toLinearMap ∘ₗ LinearMap.inl T _ _ =
          (Extension.CotangentSpace.map
            ((localizationAway T g).toComp P).toExtensionHom).liftBaseChange T ∧
        LinearMap.snd T _ _ ∘ₗ e'.toLinearMap =
          Extension.CotangentSpace.map ((localizationAway T g).ofComp P).toExtensionHom :=
  ⟨cotangentCompEquiv g P, cotangentSpaceCompEquivShear g P,
    cotangentSpaceCompEquivShear_comp_cotangentComplex g P,
    cotangentCompEquiv_symm_comp_inl g P, snd_comp_cotangentCompEquiv g P,
    cotangentSpaceCompEquivShear_symm_comp_inl g P,
    snd_comp_cotangentSpaceCompEquivShear g P⟩

end Algebra.Generators

end

/-! ### The conormal module up to free summands -/

section

open TensorProduct Algebra Algebra.Generators

section TwoTerm

variable {T : Type*} [CommRing T]

variable {A₁ A₀ B₁ B₀ C₁ C₀ D₁ D₀ : Type*}
  [AddCommGroup A₁] [Module T A₁] [AddCommGroup A₀] [Module T A₀]
  [AddCommGroup B₁] [Module T B₁] [AddCommGroup B₀] [Module T B₀]
  [AddCommGroup C₁] [Module T C₁] [AddCommGroup C₀] [Module T C₀]
  [AddCommGroup D₁] [Module T D₁] [AddCommGroup D₀] [Module T D₀]

/-- A homotopy equivalence between the two term complexes `dA : A₁ → A₀` and `dB : B₁ → B₀` of
`T`-modules: two chain maps `f` and `g` in opposite directions, together with homotopies `h`
and `h'` from `g ∘ f` and from `f ∘ g` to the identity. -/
private structure TwoTermHomotopyEquiv (dA : A₁ →ₗ[T] A₀) (dB : B₁ →ₗ[T] B₀) where
  /-- The chain map from `A` to `B` in degree one. -/
  f₁ : A₁ →ₗ[T] B₁
  /-- The chain map from `A` to `B` in degree zero. -/
  f₀ : A₀ →ₗ[T] B₀
  /-- The chain map from `B` to `A` in degree one. -/
  g₁ : B₁ →ₗ[T] A₁
  /-- The chain map from `B` to `A` in degree zero. -/
  g₀ : B₀ →ₗ[T] A₀
  /-- The homotopy from `g ∘ f` to the identity of `A`. -/
  h : A₀ →ₗ[T] A₁
  /-- The homotopy from `f ∘ g` to the identity of `B`. -/
  h' : B₀ →ₗ[T] B₁
  /-- `f` is a chain map. -/
  commf : ∀ x, dB (f₁ x) = f₀ (dA x)
  /-- `g` is a chain map. -/
  commg : ∀ x, dA (g₁ x) = g₀ (dB x)
  /-- `h` is a homotopy from `g ∘ f` to the identity, in degree one. -/
  sub_comp₁ : ∀ x, x - g₁ (f₁ x) = h (dA x)
  /-- `h` is a homotopy from `g ∘ f` to the identity, in degree zero. -/
  sub_comp₀ : ∀ x, x - g₀ (f₀ x) = dA (h x)
  /-- `h'` is a homotopy from `f ∘ g` to the identity, in degree one. -/
  sub_comp₁' : ∀ x, x - f₁ (g₁ x) = h' (dB x)
  /-- `h'` is a homotopy from `f ∘ g` to the identity, in degree zero. -/
  sub_comp₀' : ∀ x, x - f₀ (g₀ x) = dB (h' x)

namespace TwoTermHomotopyEquiv

variable {dA : A₁ →ₗ[T] A₀} {dB : B₁ →ₗ[T] B₀} {dC : C₁ →ₗ[T] C₀} {dD : D₁ →ₗ[T] D₀}

/-- Homotopies compose in degree one. -/
private lemma homotopy_comp₁ {f₁ : A₁ →ₗ[T] B₁} {f₀ : A₀ →ₗ[T] B₀} {g₁ : B₁ →ₗ[T] A₁}
    {f₁' : B₁ →ₗ[T] C₁} {g₁' : C₁ →ₗ[T] B₁} {h : A₀ →ₗ[T] A₁} {k : B₀ →ₗ[T] B₁}
    (commf : ∀ x, dB (f₁ x) = f₀ (dA x)) (H : ∀ x, x - g₁ (f₁ x) = h (dA x))
    (K : ∀ y, y - g₁' (f₁' y) = k (dB y)) (x : A₁) :
    x - g₁ (g₁' (f₁' (f₁ x))) = h (dA x) + g₁ (k (f₀ (dA x))) := by
  have hk := congrArg g₁ (K (f₁ x))
  rw [map_sub, commf] at hk
  rw [← H x, ← hk]
  abel

/-- Homotopies compose in degree zero. -/
private lemma homotopy_comp₀ {f₀ : A₀ →ₗ[T] B₀} {g₁ : B₁ →ₗ[T] A₁} {g₀ : B₀ →ₗ[T] A₀}
    {f₀' : B₀ →ₗ[T] C₀} {g₀' : C₀ →ₗ[T] B₀} {h : A₀ →ₗ[T] A₁} {k : B₀ →ₗ[T] B₁}
    (commg : ∀ y, dA (g₁ y) = g₀ (dB y)) (H : ∀ x, x - g₀ (f₀ x) = dA (h x))
    (K : ∀ y, y - g₀' (f₀' y) = dB (k y)) (x : A₀) :
    x - g₀ (g₀' (f₀' (f₀ x))) = dA (h x + g₁ (k (f₀ x))) := by
  have hk := congrArg g₀ (K (f₀ x))
  rw [map_sub, ← commg] at hk
  rw [map_add, ← H x, ← hk]
  abel

/-- The composition of two homotopy equivalences of two term complexes. -/
private def trans (E : TwoTermHomotopyEquiv dA dB) (F : TwoTermHomotopyEquiv dB dC) :
    TwoTermHomotopyEquiv dA dC where
  f₁ := F.f₁ ∘ₗ E.f₁
  f₀ := F.f₀ ∘ₗ E.f₀
  g₁ := E.g₁ ∘ₗ F.g₁
  g₀ := E.g₀ ∘ₗ F.g₀
  h := E.h + E.g₁ ∘ₗ F.h ∘ₗ E.f₀
  h' := F.h' + F.f₁ ∘ₗ E.h' ∘ₗ F.g₀
  commf x := by simp only [LinearMap.comp_apply, F.commf, E.commf]
  commg x := by simp only [LinearMap.comp_apply, E.commg, F.commg]
  sub_comp₁ x := by
    simpa only [LinearMap.add_apply, LinearMap.comp_apply]
      using homotopy_comp₁ E.commf E.sub_comp₁ F.sub_comp₁ x
  sub_comp₀ x := by
    simpa only [LinearMap.add_apply, LinearMap.comp_apply]
      using homotopy_comp₀ E.commg E.sub_comp₀ F.sub_comp₀ x
  sub_comp₁' x := by
    simpa only [LinearMap.add_apply, LinearMap.comp_apply]
      using homotopy_comp₁ F.commg F.sub_comp₁' E.sub_comp₁' x
  sub_comp₀' x := by
    simpa only [LinearMap.add_apply, LinearMap.comp_apply]
      using homotopy_comp₀ F.commf F.sub_comp₀' E.sub_comp₀' x

/-- The map `A₁ ⊕ B₀ → B₁ ⊕ A₀` given by the matrix with rows `(f₁, -h')` and `(dA, g₀)`. -/
private def prodMap (E : TwoTermHomotopyEquiv dA dB) : (A₁ × B₀) →ₗ[T] (B₁ × A₀) :=
  (E.f₁.coprod (-E.h')).prod (dA.coprod E.g₀)

/-- The map `B₁ ⊕ A₀ → A₁ ⊕ B₀` given by the matrix with rows `(g₁, h)` and `(-dB, f₀)`. -/
private def prodMapInv (E : TwoTermHomotopyEquiv dA dB) : (B₁ × A₀) →ₗ[T] (A₁ × B₀) :=
  (E.g₁.coprod E.h).prod ((-dB).coprod E.f₀)

private lemma prodMap_apply (E : TwoTermHomotopyEquiv dA dB) (x : A₁ × B₀) :
    E.prodMap x = (E.f₁ x.1 - E.h' x.2, dA x.1 + E.g₀ x.2) := by
  simp [prodMap, sub_eq_add_neg]

private lemma prodMapInv_apply (E : TwoTermHomotopyEquiv dA dB) (x : B₁ × A₀) :
    E.prodMapInv x = (E.g₁ x.1 + E.h x.2, -dB x.1 + E.f₀ x.2) := by
  simp [prodMapInv]

/-- `prodMapInv ∘ prodMap` is the transvection along `h ∘ g₀ - g₁ ∘ h'`. -/
private lemma prodMapInv_prodMap (E : TwoTermHomotopyEquiv dA dB) (x : A₁ × B₀) :
    E.prodMapInv (E.prodMap x) = transvection (E.h ∘ₗ E.g₀ - E.g₁ ∘ₗ E.h') x := by
  have h1 := E.sub_comp₁ x.1
  have h2 := E.sub_comp₀' x.2
  simp only [prodMap_apply, prodMapInv_apply, transvection_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, map_add, map_sub, E.commf, ← h1, ← h2, Prod.mk.injEq]
  exact ⟨by abel, by abel⟩

/-- `prodMap ∘ prodMapInv` is the transvection along `f₁ ∘ h - h' ∘ f₀`. -/
private lemma prodMap_prodMapInv (E : TwoTermHomotopyEquiv dA dB) (x : B₁ × A₀) :
    E.prodMap (E.prodMapInv x) = transvection (E.f₁ ∘ₗ E.h - E.h' ∘ₗ E.f₀) x := by
  have h1 := E.sub_comp₁' x.1
  have h2 := E.sub_comp₀ x.2
  simp only [prodMap_apply, prodMapInv_apply, transvection_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, map_add, map_neg, E.commg, ← h1, ← h2, Prod.mk.injEq]
  exact ⟨by abel, by abel⟩

private lemma bijective_prodMap (E : TwoTermHomotopyEquiv dA dB) :
    Function.Bijective E.prodMap :=
  ⟨fun x y hxy ↦ (transvection (E.h ∘ₗ E.g₀ - E.g₁ ∘ₗ E.h')).injective (by
      rw [← E.prodMapInv_prodMap, ← E.prodMapInv_prodMap, hxy]),
   fun y ↦ ⟨E.prodMapInv ((transvection (E.f₁ ∘ₗ E.h - E.h' ∘ₗ E.f₀)).symm y), by
      rw [E.prodMap_prodMapInv, LinearEquiv.apply_symm_apply]⟩⟩

/-- If the two term complexes `A₁ → A₀` and `B₁ → B₀` are homotopy equivalent, then
`A₁ ⊕ B₀ ≅ B₁ ⊕ A₀`. -/
private noncomputable def prodEquiv (E : TwoTermHomotopyEquiv dA dB) : (A₁ × B₀) ≃ₗ[T] (B₁ × A₀) :=
  LinearEquiv.ofBijective E.prodMap E.bijective_prodMap

/-- If a two term complex `C` is isomorphic, as a complex, to the direct sum of a two term
complex `A` and a two term complex `D` whose differential is bijective, then `A` and `C` are
homotopy equivalent: the second summand is contractible. -/
private noncomputable def ofProdOfBijective (dA : A₁ →ₗ[T] A₀) (dD : D₁ →ₗ[T] D₀)
    (dC : C₁ →ₗ[T] C₀) (e : C₁ ≃ₗ[T] A₁ × D₁) (e' : C₀ ≃ₗ[T] A₀ × D₀)
    (he : e'.toLinearMap ∘ₗ dC = dA.prodMap dD ∘ₗ e.toLinearMap)
    (hD : Function.Bijective dD) :
    TwoTermHomotopyEquiv dA dC :=
  let eD := LinearEquiv.ofBijective dD hD
  have hdC : ∀ x, e' (dC x) = (dA (e x).1, dD (e x).2) := fun x ↦ DFunLike.congr_fun he x
  have hsymm : ∀ y, eD.symm (dD y) = y := fun y ↦ eD.symm_apply_apply y
  have happly : ∀ z, dD (eD.symm z) = z := fun z ↦ eD.apply_symm_apply z
  { f₁ := e.symm.toLinearMap ∘ₗ LinearMap.inl T A₁ D₁
    f₀ := e'.symm.toLinearMap ∘ₗ LinearMap.inl T A₀ D₀
    g₁ := LinearMap.fst T A₁ D₁ ∘ₗ e.toLinearMap
    g₀ := LinearMap.fst T A₀ D₀ ∘ₗ e'.toLinearMap
    h := 0
    h' := e.symm.toLinearMap ∘ₗ LinearMap.inr T A₁ D₁ ∘ₗ eD.symm.toLinearMap ∘ₗ
      LinearMap.snd T A₀ D₀ ∘ₗ e'.toLinearMap
    commf := fun x ↦ e'.injective (by simp [hdC (e.symm (x, 0))])
    commg := fun x ↦ by simp [hdC x]
    sub_comp₁ := fun x ↦ by simp
    sub_comp₀ := fun x ↦ by simp
    sub_comp₁' := fun x ↦ by
      rw [sub_eq_iff_eq_add]
      refine e.injective ?_
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, LinearMap.inr_apply, LinearEquiv.coe_coe, map_add,
        LinearEquiv.apply_symm_apply, hdC, hsymm, Prod.mk_add_mk, zero_add, add_zero]
    sub_comp₀' := fun x ↦ by
      rw [sub_eq_iff_eq_add]
      refine e'.injective ?_
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, LinearMap.inr_apply, LinearEquiv.coe_coe, map_add, hdC,
        LinearEquiv.apply_symm_apply, map_zero, happly, Prod.mk_add_mk, zero_add,
        add_zero] }

end TwoTermHomotopyEquiv

end TwoTerm

section Cotangent

variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] {P P' : Extension R T}

/-- For homs `f : P → P'` and `g : P' → P` of extensions, the map that `g ∘ f` induces on cotangent
modules is homotopic to the identity, in degree one. -/
private lemma sub_cotangentMap_comp (f : P.Hom P') (g : P'.Hom P) (x : P.Cotangent) :
    x - Extension.Cotangent.map g (Extension.Cotangent.map f x) =
      ((Extension.Hom.id P).sub (g.comp f)) (P.cotangentComplex x) := by
  have h1 := DFunLike.congr_fun
    (Extension.Cotangent.map_sub_map (Extension.Hom.id P) (g.comp f)) x
  simpa [Extension.Cotangent.map_comp, Extension.Cotangent.map_id] using h1

/-- For homs `f : P → P'` and `g : P' → P` of extensions, the map that `g ∘ f` induces on cotangent
spaces is homotopic to the identity, in degree zero. -/
private lemma sub_cotangentSpaceMap_comp (f : P.Hom P') (g : P'.Hom P) (x : P.CotangentSpace) :
    x - Extension.CotangentSpace.map g (Extension.CotangentSpace.map f x) =
      P.cotangentComplex (((Extension.Hom.id P).sub (g.comp f)) x) := by
  have h1 := DFunLike.congr_fun
    (Extension.CotangentSpace.map_sub_map (Extension.Hom.id P) (g.comp f)) x
  simpa [Extension.CotangentSpace.map_comp, Extension.CotangentSpace.map_id] using h1

/-- Any two homs `f : P → P'` and `g : P' → P` of extensions of `T` over `R` form a homotopy
equivalence of the naive cotangent complexes. -/
private noncomputable def TwoTermHomotopyEquiv.ofExtensionHoms (f : P.Hom P') (g : P'.Hom P) :
    TwoTermHomotopyEquiv P.cotangentComplex P'.cotangentComplex where
  f₁ := Extension.Cotangent.map f
  f₀ := Extension.CotangentSpace.map f
  g₁ := Extension.Cotangent.map g
  g₀ := Extension.CotangentSpace.map g
  h := (Extension.Hom.id P).sub (g.comp f)
  h' := (Extension.Hom.id P').sub (f.comp g)
  commf x := (Extension.CotangentSpace.map_cotangentComplex _ x).symm
  commg x := (Extension.CotangentSpace.map_cotangentComplex _ x).symm
  sub_comp₁ := sub_cotangentMap_comp f g
  sub_comp₀ := sub_cotangentSpaceMap_comp f g
  sub_comp₁' := sub_cotangentMap_comp g f
  sub_comp₀' := sub_cotangentSpaceMap_comp g f

/-- Two presentations of the same algebra have homotopy equivalent naive cotangent complexes. -/
private noncomputable def homotopyEquivOfGenerators {ι ι' : Type*} (W : Generators R T ι)
    (Q : Generators R T ι') :
    TwoTermHomotopyEquiv W.toExtension.cotangentComplex Q.toExtension.cotangentComplex :=
  .ofExtensionHoms (defaultHom W Q).toExtensionHom (defaultHom Q W).toExtensionHom

end Cotangent

namespace Algebra.Generators

variable {R : Type*} {S : Type*} {T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- **Stacks 00S6.** Let `S_g` be a localization of an `R`-algebra `S` away from `g ∈ S`. Let
`α : R[x_i] → S` and `β : R[y_j] → S_g` be presentations with finite sets `ι` and `κ` of variables
and kernels `I` and `J`. Then `(I/I²)_g ⊕ S_g^κ ≅ J/J² ⊕ S_g^ι` as `S_g`-modules. -/
@[stacks 00S6]
theorem nonempty_cotangent_baseChange_prod_linearEquiv_of_isLocalizationAway
    (g : S) [IsLocalization.Away g T] {ι κ : Type*} [Finite ι] [Finite κ]
    (P : Generators R S ι) (Q : Generators R T κ) :
    Nonempty (((T ⊗[S] P.toExtension.Cotangent) × (κ → T)) ≃ₗ[T]
      (Q.toExtension.Cotangent × (ι → T))) := by
  obtain ⟨e, e', hd, -, -, -, -⟩ :=
    Algebra.Generators.exists_cotangentComplex_comp_localizationAway_eq_prodMap (T := T) g P
  have E : TwoTermHomotopyEquiv (P.toExtension.cotangentComplex.baseChange T)
      Q.toExtension.cotangentComplex :=
    (TwoTermHomotopyEquiv.ofProdOfBijective _ _ _ e e' hd
      (cotangentComplexEquivAway_toLinearMap (T := T) g ▸
        (cotangentComplexEquivAway (T := T) g).bijective)).trans
      (homotopyEquivOfGenerators _ Q)
  exact ⟨((LinearEquiv.refl T _).prodCongr Q.cotangentSpaceBasis.equivFun.symm).trans
    (E.prodEquiv.trans ((LinearEquiv.refl T _).prodCongr
      (P.cotangentSpaceBasis.baseChange T).equivFun))⟩

end Algebra.Generators

end

/-! ### Stacks 08JZ -/

/-!
## The naive cotangent complex of a localization is contractible

Let `A` be a commutative ring and `S ⊆ A` a multiplicative subset. Both homology modules
`H₀(NL_{S⁻¹A/A}) = Ω_{S⁻¹A/A}` and `H₁(NL_{S⁻¹A/A})` vanish, so the two term complex
`NL_{S⁻¹A/A}` is contractible. The localization is an arbitrary `A`-algebra `B` with
`IsLocalization S B`.
-/

/-!
## The naive cotangent complex and localization of the base ring

Let `M ⊆ A` be a multiplicative subset, let `Aₘ` be a localization of `A` at `M` and let `Aₘ → B`
be a ring map. Then the canonical map `NL_{B/A} → NL_{B/Aₘ}` is a homotopy equivalence of two term
complexes of `B`-modules. The complexes are those of the canonical presentations
`P = (Algebra.Generators.self A B).toExtension` and
`Q = (Algebra.Generators.self Aₘ B).toExtension`, and the canonical map has components
`Algebra.Extension.Cotangent.map h` and `Algebra.Extension.CotangentSpace.map h`, for `h : P.Hom Q`
the morphism of extensions induced by the tower `A → Aₘ → B`. Both components are bijective, so
the homotopy inverse is their inverse and the homotopies are zero.
-/

/-!
## The naive cotangent complex of a polynomial algebra

Let `A` be a commutative ring and `ι` an arbitrary index type. The polynomial algebra
`B = MvPolynomial ι A` has the presentation `natGen A ι` by its own variables, with no relations.
For it the naive cotangent complex `NL_{B/A}` is `(0 → Ω_{B/A})`: the degree one term vanishes, the
differential is zero, and the augmentation `P.toKaehler` to `Ω[B⁄A]` is bijective. The homotopy
equivalence of the canonical `NL_{B/A}` with `(0 → Ω_{B/A})` for any polynomial algebra (Stacks
08Q1) is `NaiveCotangent.isHomotopyEquiv_toKaehlerChainMap_of_algEquiv_mvPolynomial`.
-/
