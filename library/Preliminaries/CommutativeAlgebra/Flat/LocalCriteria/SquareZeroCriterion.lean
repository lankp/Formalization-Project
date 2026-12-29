/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/LocalCriteria/SquareZeroCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.SnakeLemma
public import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.PUnit
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Flat.Tensor
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Smooth.Quotient
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
import all Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
public import Preliminaries.Tags.StacksAttribute

/-!
# Flatness modulo an ideal and the fibres of a local homomorphism

Lemmas for the local criterion for flatness.

## Main definitions

* `Ideal.algebraLocalizationAtPrimeUnder`: the local homomorphism `R_𝔭 → S_𝔮` for `𝔭 = R ∩ 𝔮`.

## Main results

* `Ideal.map_maximalIdeal_eq_map_under`: the maximal ideal of `R_𝔭` and `𝔭` generate the same ideal
  of `S_𝔮`.
* `Ideal.inf_map_eq_smul_of_flat_quotient`: `I ∩ mB = mB · I` for an ideal `m` of `R` and an ideal
  `I` of `B` with `B ⧸ I` flat over `R`.
* `Ideal.eq_of_le_sup_map_of_flat_quotient`: if moreover `I` is finitely generated and `mB` lies in
  the Jacobson radical of `B`, then an ideal `J ⊆ I` with `I ⊆ J + mB` equals `I`.
-/

@[expose] public section

open TensorProduct

universe w

-- this proof's elaboration needs more than the default heartbeat budget
/-- The canonical `R`-linear quotient map `M → M ⧸ K•⊤` realizes `M ⧸ K•⊤` as the
base change of `M` along the quotient ring map `R → R ⧸ K`. (Concretely, the induced
`(R ⧸ K)`-linear map `(R ⧸ K) ⊗[R] M → M ⧸ K•⊤` is the canonical isomorphism
`quotTensorEquivQuotSMul`.) -/
@[ega "0 22.4.5" "partial", sga "7 VIII 2.1" "special case"]
theorem isBaseChange_mkQ_smul_top
    {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] (K : Ideal R) :
    IsBaseChange (R ⧸ K) ((K • (⊤ : Submodule R M)).mkQ) := by
  have hsurj : Function.Surjective (algebraMap R (R ⧸ K)) := Ideal.Quotient.mk_surjective
  let e : (R ⧸ K) ⊗[R] M ≃ₗ[R ⧸ K] (M ⧸ K • (⊤ : Submodule R M)) :=
    LinearEquiv.extendScalarsOfSurjective hsurj (TensorProduct.quotTensorEquivQuotSMul M K)
  apply IsBaseChange.of_equiv e
  intro x
  change (TensorProduct.quotTensorEquivQuotSMul M K) ((1 : R ⧸ K) ⊗ₜ[R] x) = _
  rw [show (1 : R ⧸ K) = Ideal.Quotient.mk K 1 from rfl]
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul]
  simp

/-- **Base-change injectivity helper.** If `A` is an `R`-algebra and `A ⊗[R] M` is
flat over `A`, then for any ideal `K ⊆ A`, the R-linear inclusion-tensor
`K ⊗[R] M → A ⊗[R] M` is injective. (Conjugate to the A-linear `rTensor (A⊗M) K.subtype`,
which is injective by flatness, through `cancelBaseChange`.) -/
@[sga "3 III 4.13" "partial", sga "3 VIB 11.7" "affine ideal inclusion"]
theorem rTensor_subtype_baseChange_inj
    {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra R A]
    {M : Type*} [AddCommGroup M] [Module R M]
    (K : Ideal A) (hflat : Module.Flat A (A ⊗[R] M)) :
    Function.Injective
      (LinearMap.rTensor M (K.subtype.restrictScalars R)) := by
  let cb : (↥K) ⊗[A] (A ⊗[R] M) ≃ₗ[A] (↥K) ⊗[R] M :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange R A A (↥K) M
  have hμAinj : Function.Injective (LinearMap.rTensor (A ⊗[R] M) K.subtype) :=
    (Module.Flat.iff_rTensor_injective' (R := A) (M := A ⊗[R] M)).mp hflat K
  set L : (↥K) ⊗[A] (A ⊗[R] M) →ₗ[R] A ⊗[R] M :=
    (LinearMap.rTensor M (K.subtype.restrictScalars R)).comp (cb.toLinearMap.restrictScalars R)
    with hL
  set Rgt : (↥K) ⊗[A] (A ⊗[R] M) →ₗ[R] A ⊗[R] M :=
    ((TensorProduct.lid A (A ⊗[R] M)).toLinearMap.comp
      (LinearMap.rTensor (A ⊗[R] M) K.subtype)).restrictScalars R
    with hRgt
  have hsqt : ∀ (k : ↥K) (x : A ⊗[R] M), L (k ⊗ₜ[A] x) = Rgt (k ⊗ₜ[A] x) := by
    intro k x
    induction x with
    | add a b ha hb => rw [tmul_add, map_add, map_add, ha, hb]
    | tmul a m =>
      simp only [hL, hRgt, LinearMap.coe_comp, LinearMap.restrictScalars_apply,
        Function.comp_apply, LinearEquiv.coe_coe, cb,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        LinearMap.rTensor_tmul, Submodule.coe_subtype, TensorProduct.lid_tmul]
      rw [TensorProduct.smul_tmul']
      congr 1
      simp only [Submodule.coe_smul, smul_eq_mul, mul_comm]
  have hLRgt : L = Rgt := by
    apply LinearMap.ext
    intro z
    induction z with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | tmul k x => exact hsqt k x
  have hRgtinj : Function.Injective Rgt := by
    rw [hRgt]
    intro p q hpq
    apply (LinearEquiv.injective (TensorProduct.lid A (A ⊗[R] M))).comp hμAinj
    simpa [LinearMap.restrictScalars_apply] using hpq
  have hLinj : Function.Injective L := hLRgt ▸ hRgtinj
  rw [hL] at hLinj
  rw [LinearMap.coe_comp] at hLinj
  exact hLinj.of_comp_right cb.surjective

end

section

universe u v w

@[expose] public section

/-! ### Fibres over the base, computed over `R` or over `S` -/

section

namespace Module.Flat

/-- For a module with compatible `R`- and `S`-actions, the `S`-submodule `(IS)M` and the
`R`-submodule `IM` have the same elements; this is `Ideal.smul_restrictScalars` at `⊤`. -/
public lemma mem_map_smul_top_iff {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] (I : Ideal R) (x : M) :
    x ∈ (I.map (algebraMap R S)) • (⊤ : Submodule S M) ↔ x ∈ I • (⊤ : Submodule R M) := by
  rw [← Submodule.restrictScalars_mem R ((I.map (algebraMap R S)) • (⊤ : Submodule S M)) x,
    Ideal.smul_restrictScalars, Submodule.restrictScalars_top]

end Module.Flat

namespace TensorProduct

variable {A : Type*} [CommRing A] (J : Ideal A) {X : Type*} [AddCommGroup X] [Module A X]

/-- Every element of `(A/J) ⊗[A] X` is of the form `1 ⊗ y`. -/
public theorem exists_one_tmul (t : (A ⧸ J) ⊗[A] X) : ∃ y : X, t = 1 ⊗ₜ[A] y := by
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective (J • (⊤ : Submodule A X))
    (quotTensorEquivQuotSMul X J t)
  exact ⟨y, by rw [← quotTensorEquivQuotSMul_symm_mk J y, hy, LinearEquiv.symm_apply_apply]⟩

/-- `1 ⊗ y` vanishes in `(A/J) ⊗[A] X` exactly when `y` lies in `JX`. -/
public theorem one_tmul_eq_zero_iff_mem_smul_top (y : X) :
    (1 : A ⧸ J) ⊗ₜ[A] y = 0 ↔ y ∈ J • (⊤ : Submodule A X) := by
  rw [← Submodule.Quotient.mk_eq_zero, ← quotTensorEquivQuotSMul_mk_one_tmul J y,
    LinearEquiv.map_eq_zero_iff]

end TensorProduct

end

/-! ### The local homomorphism `R_𝔭 → S_𝔮` -/

section

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The canonical local homomorphism `R_𝔭 → S_𝔮`, for `𝔭 = R ∩ 𝔮`, as an algebra structure. -/
@[instance_reducible]
public noncomputable def algebraLocalizationAtPrimeUnder (q : Ideal S) [q.IsPrime] :
    Algebra (Localization.AtPrime (q.under R)) (Localization.AtPrime q) :=
  (Localization.localRingHom (q.under R) q (algebraMap R S) rfl).toAlgebra

attribute [local instance] algebraLocalizationAtPrimeUnder

/-- `R → S_𝔮` factors through `R_𝔭`, for `𝔭 = R ∩ 𝔮`. -/
public theorem isScalarTower_localizationAtPrimeUnder (q : Ideal S) [q.IsPrime] :
    IsScalarTower R (Localization.AtPrime (q.under R)) (Localization.AtPrime q) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply R S (Localization.AtPrime q)]
    exact (Localization.localRingHom_to_map (q.under R) q (algebraMap R S) rfl x).symm

attribute [local instance] isScalarTower_localizationAtPrimeUnder

/-- `R_𝔭 → S_𝔮` is a local homomorphism. -/
public theorem isLocalHom_algebraMap_localizationAtPrimeUnder (q : Ideal S) [q.IsPrime] :
    IsLocalHom (algebraMap (Localization.AtPrime (q.under R)) (Localization.AtPrime q)) :=
  Localization.isLocalHom_localRingHom (q.under R) q (algebraMap R S) rfl

end Ideal

end

section

namespace Ideal

/-- **The fibre ring is the reduction of `S_𝔮` modulo the maximal ideal of `R_𝔭`:** the extension
of `𝔪_{R_𝔭}` along `R_𝔭 → S_𝔮` is the extension of `𝔭 = R ∩ 𝔮` along `R → S_𝔮`.

Stated for an arbitrary algebra structure on `S_𝔮` over `R_𝔭` making `R → R_𝔭 → S_𝔮` a tower, so
that it applies both to the canonical `Ideal.algebraLocalizationAtPrimeUnder` and to any other
such structure. -/
public theorem map_maximalIdeal_eq_map_under {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (q : Ideal S) [q.IsPrime]
    [Algebra (Localization.AtPrime (q.under R)) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime (q.under R)) (Localization.AtPrime q)] :
    (IsLocalRing.maximalIdeal (Localization.AtPrime (q.under R))).map
        (algebraMap (Localization.AtPrime (q.under R)) (Localization.AtPrime q)) =
      (q.under R).map (algebraMap R (Localization.AtPrime q)) := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (q.under R) (Localization.AtPrime (q.under R)),
    Ideal.map_map, ← IsScalarTower.algebraMap_eq]

/-- If `B ⧸ I` is flat over `R`, then `I` meets the extension of an ideal `m` of `R` in exactly
`mB · I`. -/
public theorem inf_map_eq_smul_of_flat_quotient
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (I : Ideal B) [Module.Flat R (B ⧸ I)] (m : Ideal R) :
    I ⊓ m.map (algebraMap R B) = m.map (algebraMap R B) • I := by
  let f : B →ₐ[R] B ⧸ I := IsScalarTower.toAlgHom R B (B ⧸ I)
  have hker : LinearMap.ker f.toLinearMap = I.restrictScalars R := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  apply Submodule.restrictScalars_injective R
  rw [Ideal.smul_restrictScalars, ← hker,
    ← LinearMap.ker_inf_smul_top_eq_smul_of_flat m f.toLinearMap Ideal.Quotient.mk_surjective,
    hker, Ideal.smul_top_eq_map]
  rfl

/-- **Nakayama for a flat quotient.** A subideal `J` of a finitely generated ideal `I` which
together with the extension of a Jacobson-small ideal `m` of the base covers `I` is all of `I`. -/
@[sga "3 X 4.5" "partial"]
public theorem eq_of_le_sup_map_of_flat_quotient
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {I J : Ideal B} (hI : I.FG) (hJI : J ≤ I) (m : Ideal R)
    (hm : m.map (algebraMap R B) ≤ (⊥ : Ideal B).jacobson)
    [Module.Flat R (B ⧸ I)] (h : I ≤ J ⊔ m.map (algebraMap R B)) : I = J := by
  refine le_antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot hI hm ?_) hJI
  rw [← inf_map_eq_smul_of_flat_quotient I m]
  intro x hx
  obtain ⟨y, hy, z, hz, hsum⟩ := Submodule.mem_sup.mp (h hx)
  refine Submodule.mem_sup.mpr ⟨y, hy, z, ⟨?_, hz⟩, hsum⟩
  have hz' : x - y = z := by rw [← hsum]; abel
  rw [← hz']
  exact I.sub_mem hx (hJI hy)

end Ideal

end

/-! ### Stacks 00ME -/

section

open Function TensorProduct IsLocalRing

namespace DCAG.Flatness.LocalCriterion

section SmulMap

variable {R Y Z X W : Type*} [CommRing R] [AddCommGroup Y] [Module R Y] [AddCommGroup Z]
  [Module R Z] [AddCommGroup X] [Module R X] [AddCommGroup W] [Module R W]

/-- The canonical map `Y ⊗[R] X → X`, `y ⊗ x ↦ f y • x`, attached to `f : Y →ₗ[R] R`. -/
private noncomputable def smulMap (f : Y →ₗ[R] R) (X : Type*) [AddCommGroup X] [Module R X] :
    Y ⊗[R] X →ₗ[R] X :=
  (TensorProduct.lid R X).toLinearMap ∘ₗ f.rTensor X

private lemma smulMap_tmul (f : Y →ₗ[R] R) (y : Y) (x : X) : smulMap f X (y ⊗ₜ[R] x) = f y • x :=
  rfl

private lemma smulMap_comp_rTensor (f : Y →ₗ[R] R) (g : Z →ₗ[R] Y) :
    smulMap f X ∘ₗ g.rTensor X = smulMap (f ∘ₗ g) X :=
  TensorProduct.ext' fun z x => by simp [smulMap_tmul]

private lemma smulMap_rTensor (f : Y →ₗ[R] R) (g : Z →ₗ[R] Y) (t : Z ⊗[R] X) :
    smulMap f X (g.rTensor X t) = smulMap (f ∘ₗ g) X t :=
  LinearMap.congr_fun (smulMap_comp_rTensor f g) t

private lemma smulMap_lTensor (f : Y →ₗ[R] R) (g : X →ₗ[R] W) (t : Y ⊗[R] X) :
    smulMap f W (g.lTensor Y t) = g (smulMap f X t) :=
  LinearMap.congr_fun
    (TensorProduct.ext' fun y x => by simp [smulMap_tmul] :
      smulMap f W ∘ₗ g.lTensor Y = g ∘ₗ smulMap f X) t

private lemma range_smulMap (f : Y →ₗ[R] R) :
    LinearMap.range (smulMap f X) = LinearMap.range f • (⊤ : Submodule R X) := by
  conv_lhs => rw [← LinearMap.subtype_comp_rangeRestrict f]
  rw [← smulMap_comp_rTensor, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (LinearMap.rTensor_surjective X f.surjective_rangeRestrict))]
  exact Ideal.subtype_rTensor_range X (LinearMap.range f)

/-- An element of `X` lies in `JX` exactly when it is `smulMap J.subtype X` of a tensor. -/
private lemma mem_smul_top_iff_exists_smulMap (J : Ideal R) (x : X) :
    x ∈ J • (⊤ : Submodule R X) ↔ ∃ t, smulMap J.subtype X t = x := by
  rw [← LinearMap.mem_range, range_smulMap, Submodule.range_subtype]

/-- The image of `J' ⊗ X → Q ⊗ X → X`, for `J' = J ∩ Q` viewed inside `Q`, is `JX`. -/
private lemma range_smulMap_comp_subtype_comap {J Q : Ideal R} (hJQ : J ≤ Q) :
    LinearMap.range
        (smulMap (Q.subtype ∘ₗ (Submodule.comap Q.subtype (J : Submodule R R)).subtype) X)
      = J • (⊤ : Submodule R X) := by
  rw [range_smulMap, LinearMap.range_comp, Submodule.range_subtype, Submodule.map_comap_eq,
    Submodule.range_subtype, inf_eq_right.2 hJQ]

private lemma injective_smulMap_iff (f : Y →ₗ[R] R) :
    Injective (smulMap f X) ↔ Injective (f.rTensor X) :=
  (TensorProduct.lid R X).injective.of_comp_iff _

private lemma injective_smulMap [Module.Flat R X] (J : Ideal R) :
    Injective (smulMap J.subtype X) :=
  (injective_smulMap_iff _).2 (Module.Flat.iff_rTensor_injective'.1 ‹Module.Flat R X› J)

end SmulMap

section Step

variable {R N M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup V] [Module R V]

/-- Over a field the injection `ū : k ⊗ N → k ⊗ M` splits: for `𝔪` maximal, an injective
`R/𝔪 ⊗ u` has a linear left inverse. -/
private lemma exists_leftInverse_lTensor_residue {𝔪 : Ideal R} [𝔪.IsMaximal] (u : N →ₗ[R] M)
    (hu : Injective (u.lTensor (R ⧸ 𝔪))) :
    ∃ g : (R ⧸ 𝔪) ⊗[R] M →ₗ[R] (R ⧸ 𝔪) ⊗[R] N, g ∘ₗ u.lTensor (R ⧸ 𝔪) = LinearMap.id := by
  let _i : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have hbc : (LinearMap.baseChange (R ⧸ 𝔪) u).restrictScalars R = u.lTensor (R ⧸ 𝔪) :=
    TensorProduct.ext' fun a n => by simp
  obtain ⟨g, hg⟩ := (LinearMap.baseChange (R ⧸ 𝔪) u).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun a b hab => hu (by rwa [← hbc]))
  refine ⟨g.restrictScalars R, LinearMap.ext fun z => ?_⟩
  have hz : (u.lTensor (R ⧸ 𝔪)) z = LinearMap.baseChange (R ⧸ 𝔪) u z := by rw [← hbc]; rfl
  simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hz, LinearMap.id_apply]
    using LinearMap.congr_fun hg z

/-- If `𝔪` kills `V` then `V ⊗ N → V ⊗ (R/𝔪 ⊗ N)` is injective: the kernel of `N → R/𝔪 ⊗ N` is
`𝔪N`, and every tensor `v ⊗ y` with `y ∈ 𝔪N` vanishes. -/
private lemma injective_lTensor_mk_of_smul_top_eq_bot {𝔪 : Ideal R}
    (hV : 𝔪 • (⊤ : Submodule R V) = ⊥) (N : Type*) [AddCommGroup N] [Module R N] :
    Injective ((TensorProduct.mk R (R ⧸ 𝔪) N 1).lTensor V) := by
  have hVN : ∀ (v : V) (y : N), y ∈ 𝔪 • (⊤ : Submodule R N) → v ⊗ₜ[R] y = 0 := by
    intro v y hy
    refine Submodule.smul_induction_on (p := fun z => v ⊗ₜ[R] z = (0 : V ⊗[R] N)) hy ?_ ?_
    · intro m hm y' _
      have hmv : m • v = 0 := by
        have := Submodule.smul_mem_smul (r := m) (n := v) hm Submodule.mem_top
        rwa [hV, Submodule.mem_bot] at this
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', hmv, TensorProduct.zero_tmul]
    · intro y₁ y₂ h₁ h₂
      rw [TensorProduct.tmul_add, h₁, h₂, add_zero]
  have hzero : ∀ w : V ⊗[R] ↥(𝔪 • (⊤ : Submodule R N)),
      ((𝔪 • (⊤ : Submodule R N)).subtype.lTensor V) w = 0 := by
    intro w
    induction w with
    | tmul v y => simpa using hVN v y.1 y.2
    | add a b ha hb => simp [ha, hb]
  rw [injective_iff_map_eq_zero]
  intro s hs
  have h1 : ((𝔪 • (⊤ : Submodule R N)).mkQ.lTensor V) s = 0 := by
    rw [← TensorProduct.quotTensorEquivQuotSMul_comp_mk (M := N) 𝔪, LinearMap.lTensor_comp,
      LinearMap.comp_apply, hs, map_zero]
  obtain ⟨w, hw⟩ := (lTensor_exact V (LinearMap.exact_subtype_mkQ _)
    (Submodule.mkQ_surjective _) s).1 h1
  rw [← hw, hzero w]

/-- The inductive step of Stacks 00ME. Let `𝔪` be a maximal ideal of `R`, let `M` be flat and let
`u : N → M` be injective on the fibre over `R/𝔪`. If `J ≤ Q` are ideals with `𝔪Q ≤ J`, then
`u⁻¹(JM) ∩ QN ⊆ JN`. -/
private theorem mem_smul_top_of_le_of_mul_le {𝔪 : Ideal R} [𝔪.IsMaximal] [Module.Flat R M]
    (u : N →ₗ[R] M) (hu : Injective (u.lTensor (R ⧸ 𝔪)))
    {J Q : Ideal R} (hJQ : J ≤ Q) (hmQ : 𝔪 * Q ≤ J)
    {x : N} (hxQ : x ∈ Q • (⊤ : Submodule R N)) (hux : u x ∈ J • (⊤ : Submodule R M)) :
    x ∈ J • (⊤ : Submodule R N) := by
  obtain ⟨g, hg⟩ := exists_leftInverse_lTensor_residue u hu
  set J' : Submodule R Q := Submodule.comap Q.subtype (J : Submodule R R)
  -- `𝔪` kills `Q/J`, because `𝔪Q ≤ J`.
  have hV : 𝔪 • (⊤ : Submodule R (↥Q ⧸ J')) = ⊥ := by
    refine le_bot_iff.1 (Submodule.smul_le.2 fun m hm v _ => ?_)
    obtain ⟨q, rfl⟩ := J'.mkQ_surjective v
    rw [Submodule.mem_bot, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hmQ (Ideal.mul_mem_mul hm q.2)
  -- Lift `x` to `t ∈ Q ⊗ N`.
  obtain ⟨t, ht⟩ := (mem_smul_top_iff_exists_smulMap Q x).1 hxQ
  -- `Q ⊗ u` sends `t` into the image of `J ⊗ M`, by flatness of `M`.
  obtain ⟨w, hwm⟩ : ∃ w, (J'.subtype.rTensor M) w = (u.lTensor ↥Q) t := by
    obtain ⟨w, hw⟩ : u x ∈ LinearMap.range (smulMap (Q.subtype ∘ₗ J'.subtype) M) := by
      rwa [range_smulMap_comp_subtype_comap hJQ]
    exact ⟨w, injective_smulMap Q (by rw [smulMap_rTensor, hw, ← ht, smulMap_lTensor])⟩
  -- Hence `t` dies in `(Q/J) ⊗ M`, so also in `(Q/J) ⊗ N`, because `R/𝔪 ⊗ u` splits.
  have hzero : (u.lTensor (↥Q ⧸ J')) ((J'.mkQ.rTensor N) t) = 0 := by
    have hcomm : (J'.mkQ.rTensor M) ∘ₗ (u.lTensor ↥Q)
        = (u.lTensor (↥Q ⧸ J')) ∘ₗ (J'.mkQ.rTensor N) :=
      TensorProduct.ext' fun q n => by simp
    have h := LinearMap.congr_fun hcomm t
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hwm, ← LinearMap.comp_apply,
      ← LinearMap.rTensor_comp, (LinearMap.exact_subtype_mkQ J').linearMap_comp_eq_zero] at h
    simpa using h.symm
  have hs0 : (J'.mkQ.rTensor N) t = 0 := by
    refine (injective_iff_map_eq_zero _).1
      (injective_lTensor_mk_of_smul_top_eq_bot hV N) _ ?_
    have hcomm2 : (g.lTensor (↥Q ⧸ J')) ∘ₗ ((TensorProduct.mk R (R ⧸ 𝔪) M 1).lTensor (↥Q ⧸ J'))
          ∘ₗ (u.lTensor (↥Q ⧸ J'))
        = (TensorProduct.mk R (R ⧸ 𝔪) N 1).lTensor (↥Q ⧸ J') := by
      rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]
      congr 1
      have h3 : (TensorProduct.mk R (R ⧸ 𝔪) M 1) ∘ₗ u
          = (u.lTensor (R ⧸ 𝔪)) ∘ₗ (TensorProduct.mk R (R ⧸ 𝔪) N 1) :=
        LinearMap.ext fun n => by simp
      rw [h3, ← LinearMap.comp_assoc, hg, LinearMap.id_comp]
    rw [← hcomm2]
    simp [hzero]
  -- So `t` comes from `J ⊗ N`, whence `x ∈ JN`.
  obtain ⟨v, hv⟩ := (rTensor_exact N (LinearMap.exact_subtype_mkQ J')
    (Submodule.mkQ_surjective _) t).1 hs0
  rw [← ht, ← hv, smulMap_rTensor, ← range_smulMap_comp_subtype_comap (X := N) hJQ]
  exact LinearMap.mem_range_self _ _

/-- Iterating the step along the filtration by `𝔪ⁿ + I`: `u⁻¹((𝔪ⁿ + I)M) ⊆ (𝔪ⁿ + I)N`. -/
private lemma comap_smul_top_pow_add_le {𝔪 : Ideal R} [𝔪.IsMaximal] [Module.Flat R M]
    (u : N →ₗ[R] M) (hu : Injective (u.lTensor (R ⧸ 𝔪))) (I : Ideal R) (n : ℕ) :
    ((𝔪 ^ n + I) • (⊤ : Submodule R M)).comap u ≤ (𝔪 ^ n + I) • (⊤ : Submodule R N) := by
  induction n with
  | zero =>
      simp only [pow_zero, Ideal.one_eq_top, Ideal.add_eq_sup, top_sup_eq, Submodule.top_smul]
      exact le_top
  | succ n ih =>
      intro y hy
      rw [Submodule.mem_comap] at hy
      have hJQ : 𝔪 ^ (n + 1) + I ≤ 𝔪 ^ n + I :=
        sup_le_sup_right (Ideal.pow_le_pow_right (Nat.le_succ n)) I
      refine mem_smul_top_of_le_of_mul_le u hu hJQ ?_
        (ih (Submodule.smul_mono_left hJQ hy)) hy
      rw [mul_add]
      exact sup_le_sup (le_of_eq (pow_succ' 𝔪 n).symm) Ideal.mul_le_right

/-- If `u⁻¹(IM) ⊆ IN` for every ideal `I`, then `I ⊗ (M/u(N)) → M/u(N)` is injective for every
`I`, so the cokernel of `u` is flat. -/
private lemma flat_quotient_range_of_comap_smul_top_le [Module.Flat R M] (u : N →ₗ[R] M)
    (h : ∀ I : Ideal R, (I • (⊤ : Submodule R M)).comap u ≤ I • (⊤ : Submodule R N)) :
    Module.Flat R (M ⧸ LinearMap.range u) := by
  rw [Module.Flat.iff_rTensor_injective']
  intro I
  rw [← injective_smulMap_iff, injective_iff_map_eq_zero]
  intro ξ hξ
  obtain ⟨η, hη⟩ :=
    (LinearMap.range u).mkQ.lTensor_surjective ↥I (Submodule.mkQ_surjective _) ξ
  have h1 : (LinearMap.range u).mkQ (smulMap I.subtype M η) = 0 := by
    rw [← smulMap_lTensor, hη, hξ]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  obtain ⟨y, hy⟩ := h1
  obtain ⟨θ, hθ⟩ := (mem_smul_top_iff_exists_smulMap I y).1
    (h I ((mem_smul_top_iff_exists_smulMap I (u y)).2 ⟨η, hy.symm⟩))
  have h3 : (u.lTensor ↥I) θ = η := injective_smulMap I (by rw [smulMap_lTensor, hθ, hy])
  rw [← hη, ← h3, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    (u.exact_map_mkQ_range).linearMap_comp_eq_zero]
  simp

end Step

end DCAG.Flatness.LocalCriterion

end

end

end
