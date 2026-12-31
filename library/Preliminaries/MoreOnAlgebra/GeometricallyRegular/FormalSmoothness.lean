/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyRegular/FormalSmoothness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.AdicCompletion.Quotient
public import Preliminaries.CommutativeAlgebra.Noetherian.ULift
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.SystemOfParameters
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.GeometricallyRegular.PurelyInseparableCriterion
public import Preliminaries.MoreOnAlgebra.LocalRings.CoefficientFieldsAndRegularity
public import Preliminaries.MoreOnAlgebra.SpecialFibre
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicCriterion
import Preliminaries.CommutativeAlgebra.NoetherNormalization.Basic
import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
import Preliminaries.MoreOnAlgebra.GeometricallyRegular.AdicLifting
import Preliminaries.MoreOnAlgebra.GeometricallyRegular.FormallySmoothFlat
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Topology.Algebra.AdicTopology.QuotientAdic

/-!
# Geometric regularity and formal smoothness

## Main results

* `formalSmoothness_maximalIdeal_characterizations`: a Noetherian local algebra over a field of
  characteristic zero is regular if and only if it is formally smooth for the topology of the
  maximal ideal; in positive characteristic this holds for geometric regularity, which has further
  characterizations by the cotangent complex and the differentials
* `flat_geometricallyRegular_specialFiber_formallySmooth_tfae`: a local homomorphism of Noetherian
  local rings is formally smooth for the topology of the maximal ideal if and only if it is flat
  with a geometrically regular special fibre
* `isGeometricallyRegular_of_isRegularRing_of_charZero`: regular algebras over a field of
  characteristic zero are geometrically regular

## Implementation notes

The special fibre of `A → B` is `ResidueField A ⊗[A] B`.

## References

* [Stacks Project, Tag 07EL](https://stacks.math.columbia.edu/tag/07EL)
* [Stacks Project, Tag 07NQ](https://stacks.math.columbia.edu/tag/07NQ)
-/

public section

open IsLocalRing
open scoped TensorProduct

universe t u v

/-! ### Algebras over a field -/

/-- If `K ⊗ Ω_{k/R} → K ⊗ Ω_{A/R}` is injective for a field `K` over `A`, then derivations of `k`
with values in a vector space over `K` extend to `A`. -/
private theorem exists_derivation_extension_of_injective (R k A K M : Type*) [CommRing R]
    [CommRing k] [CommRing A] [Field K] [Algebra R k] [Algebra k A] [Algebra R A]
    [IsScalarTower R k A] [Algebra A K] [AddCommGroup M] [Module K M] [Module A M] [Module k M]
    [Module R M] [IsScalarTower A K M] [IsScalarTower k A M] [IsScalarTower R k M]
    [IsScalarTower R A M]
    (hinj : Function.Injective ((KaehlerDifferential.mapBaseChange R k A).baseChange K))
    (d : Derivation R k M) :
    ∃ D : Derivation R A M, ∀ x, D (algebraMap k A x) = d x := by
  let f := (KaehlerDifferential.mapBaseChange R k A).baseChange K
  let g := f.leftInverse
  have hg : g.comp f = LinearMap.id :=
    LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr hinj)
  let l := (d.liftKaehlerDifferential.liftBaseChange A).liftBaseChange K
  let t : Ω[A⁄R] →ₗ[A] K ⊗[A] Ω[A⁄R] := TensorProduct.mk A K Ω[A⁄R] 1
  let D := ((l.comp g).restrictScalars A |>.comp t).compDer (KaehlerDifferential.D R A)
  refine ⟨D, fun x ↦ ?_⟩
  have hgx := LinearMap.congr_fun hg (1 ⊗ₜ[A] (1 ⊗ₜ[k] KaehlerDifferential.D R k x))
  simp only [f, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D, one_smul,
    LinearMap.id_apply] at hgx
  change l (g (1 ⊗ₜ[A] KaehlerDifferential.D R A (algebraMap k A x))) = d x
  simp [hgx, l]

/-- Let `J` be an ideal of square zero in `B`, and `φ : k → B` and `ψ : A → B` agree modulo `J` on
`k`.  Let the maximal ideal of `A` kill `J`.  If `K ⊗ Ω_{k/𝔽_p} → K ⊗ Ω_{A/𝔽_p}` is injective for
the residue field `K` of `A`, then `ψ` can be changed modulo `J` such that it agrees with `φ` on
`k`. -/
private theorem exists_lift_of_injective_kaehlerDifferential
    (p : ℕ) (k A : Type*) [CommRing k] [CommRing A] [IsLocalRing A]
    [Algebra (ZMod p) k] [Algebra k A] [Algebra (ZMod p) A] [IsScalarTower (ZMod p) k A]
    (hinj : Function.Injective
      ((KaehlerDifferential.mapBaseChange (ZMod p) k A).baseChange (ResidueField A)))
    {B : Type*} [CommRing B] (J : Ideal B) (hJ : J ^ 2 = ⊥) (φ : k →+* B) (ψ : A →+* B)
    (hcomm : (Ideal.Quotient.mk J).comp φ =
      ((Ideal.Quotient.mk J).comp ψ).comp (algebraMap k A))
    (hkill : ∀ a ∈ maximalIdeal A, ∀ b ∈ J, ψ a * b = 0) :
    ∃ ψ' : A →+* B, ψ'.comp (algebraMap k A) = φ ∧
      (Ideal.Quotient.mk J).comp ψ' = (Ideal.Quotient.mk J).comp ψ := by
  let : Algebra A B := ψ.toAlgebra
  let : Algebra k B := (ψ.comp (algebraMap k A)).toAlgebra
  let : Algebra (ZMod p) B := (ψ.comp (algebraMap (ZMod p) A)).toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (ZMod p) A B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (ZMod p) k B := IsScalarTower.of_algebraMap_eq fun x ↦
    congrArg ψ (IsScalarTower.algebraMap_apply (ZMod p) k A x)
  have htor : Module.IsTorsionBySet A J (maximalIdeal A) := fun b a ↦
    Subtype.ext (hkill a a.property b b.property)
  let : Module (ResidueField A) J := htor.module
  have : IsScalarTower A (ResidueField A) J := htor.isScalarTower
  let φₐ : k →ₐ[ZMod p] B := { φ with
    commutes' := fun x ↦ RingHom.congr_fun
      (Subsingleton.elim (φ.comp (algebraMap (ZMod p) k)) (algebraMap (ZMod p) B)) x }
  have he : (Ideal.Quotient.mkₐ (ZMod p) J).comp φₐ =
      IsScalarTower.toAlgHom (ZMod p) k (B ⧸ J) := AlgHom.ext (RingHom.congr_fun hcomm)
  obtain ⟨D, hD⟩ := exists_derivation_extension_of_injective
    (ZMod p) k A (ResidueField A) J hinj (derivationToSquareZeroOfLift J hJ φₐ he)
  refine ⟨(liftOfDerivationToSquareZero J hJ D).toRingHom, RingHom.ext fun x ↦ ?_,
    RingHom.ext (liftOfDerivationToSquareZero_mk_apply J hJ D)⟩
  change (D (algebraMap k A x) : B) + ψ (algebraMap k A x) = φ x
  rw [hD]
  exact sub_add_cancel _ _

/-- A regular local ring of characteristic `p` is formally smooth over `𝔽_p` for the topology of the
maximal ideal. -/
private theorem formallySmoothNAdic_zmod_of_isRegularLocalRing (p : ℕ) [Fact p.Prime] (A : Type v)
    [CommRing A] [IsRegularLocalRing A] [Algebra (ZMod p) A] :
    RingHom.FormallySmoothNAdic.{t} (algebraMap (ZMod p) A) (maximalIdeal A) := by
  let : TopologicalSpace (ZMod p) := ⊥
  have : DiscreteTopology (ZMod p) := ⟨rfl⟩
  let : TopologicalSpace A := (maximalIdeal A).adicTopology
  have : IsTopologicalRing A := (maximalIdeal A).ringFilterBasis.isTopologicalRing
  have : IsLinearTopology A A := (maximalIdeal A).isLinearTopology
  exact (isFormallySmooth_iff_formallySmoothNAdic _ _ rfl).mp
    (InfinitesimalLifting.isFormallySmooth_maximalIdeal_of_isRegularLocalRing
      (Algebra.isSeparableExtension_of_perfectField _ _))

/-- Let `A` be a regular local algebra over a field `k` of characteristic `p`, with residue field
`K`.  If the map `K ⊗ Ω_{k/𝔽_p} → K ⊗ Ω_{A/𝔽_p}` is injective, then lifts of local homomorphisms
from `A` over `k` exist along small extensions. -/
private theorem liftsLocalSmallExtension_of_injective_kaehlerDifferential
    (p : ℕ) [Fact p.Prime] (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A]
    [IsRegularLocalRing A] [Algebra (ZMod p) k] [Algebra (ZMod p) A] [IsScalarTower (ZMod p) k A]
    (hinj : Function.Injective
      ((KaehlerDifferential.mapBaseChange (ZMod p) k A).baseChange (ResidueField A))) :
    InfinitesimalLifting.LiftsLocalSmallExtension.{t} (algebraMap k A) := by
  intro B _ _ J _ hJ ⟨n, hn, hnil⟩ hsmall φ _ gbar _ hcomm _
  have hker : maximalIdeal A ^ n ≤ RingHom.ker gbar := by
    refine Ideal.map_le_iff_le_comap.mp ?_
    rw [Ideal.map_pow]
    refine (pow_le_pow_left' (map_maximalIdeal_le gbar) n).trans_eq ?_
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective,
      ← Ideal.map_pow, hnil, Ideal.map_bot]
  obtain ⟨ψ, hψ, _⟩ := formallySmoothNAdic_zmod_of_isRegularLocalRing p A
    B J hJ (φ.comp (algebraMap (ZMod p) k)) gbar
    (by rw [IsScalarTower.algebraMap_eq (ZMod p) k A, ← RingHom.comp_assoc, hcomm,
      RingHom.comp_assoc]) ⟨n, hn, hker⟩
  have : IsLocalHom ((Ideal.Quotient.mk J).comp ψ) := hψ.symm ▸ inferInstance
  have : IsLocalHom ψ := isLocalHom_of_comp ψ (Ideal.Quotient.mk J)
  have : IsSimpleModule B J := Module.length_eq_one_iff.mp
    ((LinearEquiv.ofEq _ J Ideal.mk_ker).length_eq.symm.trans hsmall.2.2.2.2.2)
  have hann : Module.annihilator B J = maximalIdeal B :=
    eq_maximalIdeal (IsSimpleModule.annihilator_isMaximal (R := B) (M := J))
  obtain ⟨ψ', hψ'k, hψ'q⟩ := exists_lift_of_injective_kaehlerDifferential p k A hinj
    J hJ φ ψ (by rw [hψ, hcomm]) fun a ha b hb ↦ congrArg Subtype.val
      (Module.mem_annihilator.mp (hann ▸ map_nonunit ψ a ha : ψ a ∈ Module.annihilator B J) ⟨b, hb⟩)
  have hq : (Ideal.Quotient.mk J).comp ψ' = gbar := hψ'q.trans hψ
  have : IsLocalHom ((Ideal.Quotient.mk J).comp ψ') := hq.symm ▸ inferInstance
  exact ⟨ψ', isLocalHom_of_comp ψ' (Ideal.Quotient.mk J), hψ'k, hq⟩

/-- Let `A` be a regular local algebra over a field `k` of characteristic `p`, with residue field
`K`.  If `K ⊗ Ω_{k/𝔽_p} → K ⊗ Ω_{A/𝔽_p}` is injective, then `A` is formally smooth for the topology
of the maximal ideal. -/
private theorem formallySmoothNAdic_of_injective_kaehlerDifferential
    (p : ℕ) [Fact p.Prime] (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A]
    [IsRegularLocalRing A] [Algebra (ZMod p) k] [Algebra (ZMod p) A] [IsScalarTower (ZMod p) k A]
    (hinj : Function.Injective
      ((KaehlerDifferential.mapBaseChange (ZMod p) k A).baseChange (ResidueField A))) :
    RingHom.FormallySmoothNAdic.{t} (algebraMap k A) (maximalIdeal A) := by
  have h := ((InfinitesimalLifting.formallySmoothAdic_iff_liftsLocalSquareZero.{t}
    (algebraMap k A)).2 inferInstance).mpr
    (liftsLocalSmallExtension_of_injective_kaehlerDifferential p k A hinj)
  let : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  let : TopologicalSpace A := (maximalIdeal A).adicTopology
  have : IsTopologicalRing A := (maximalIdeal A).ringFilterBasis.isTopologicalRing
  have : IsLinearTopology A A := (maximalIdeal A).isLinearTopology
  exact (isFormallySmooth_iff_formallySmoothNAdic _ _ rfl).mp
    (((isFormallySmooth_of_formallySmooth_and_isAdic_and_iff_discrete (algebraMap k A)).2
      (maximalIdeal k) (maximalIdeal A) h.1).mp h)

/-- The homomorphism from `k` to the trivial square-zero extension of `K` by `M` which is given by a
derivation. -/
private def Derivation.toTrivSqZeroExt {R k K M : Type*} [CommRing R] [CommRing k] [CommRing K]
    [Algebra R k] [Algebra k K] [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]
    [Module k M] [Module R M] [IsScalarTower k K M] (d : Derivation R k M) :
    k →+* TrivSqZeroExt K M where
  toFun x := ⟨algebraMap k K x, d x⟩
  map_one' := TrivSqZeroExt.ext (map_one _) d.map_one_eq_zero
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero d)
  map_add' x y := TrivSqZeroExt.ext (map_add _ x y) (map_add d x y)
  map_mul' x y := TrivSqZeroExt.ext (map_mul _ x y) <| by
    change d (x * y) = algebraMap k K x • d y + MulOpposite.op (algebraMap k K y) • d x
    rw [op_smul_eq_smul, algebraMap_smul, algebraMap_smul, d.leibniz]

/-- The derivation which is given by a homomorphism from an algebra `A` to the trivial square-zero
extension of an `A`-algebra `K` by `M`. -/
private def derivationOfTrivSqZeroExt {R A K M : Type*} [CommRing R] [CommRing A] [CommRing K]
    [Algebra R A] [Algebra A K] [Algebra R K] [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M]
    [IsCentralScalar K M] [Module A M] [Module R M] [IsScalarTower A K M] [IsScalarTower R K M]
    (g : A →ₐ[R] TrivSqZeroExt K M) (hg : ∀ a, (g a).fst = algebraMap A K a) :
    Derivation R A M where
  toLinearMap := ((TrivSqZeroExt.sndHom K M).restrictScalars R).comp g.toLinearMap
  map_one_eq_zero' := (congrArg TrivSqZeroExt.snd (map_one g)).trans TrivSqZeroExt.snd_one
  leibniz' a b := by
    change (g (a * b)).snd = a • (g b).snd + b • (g a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hg, hg, op_smul_eq_smul, algebraMap_smul, algebraMap_smul]

/-- If `A` is a local `k`-algebra which is formally smooth for the topology of the maximal ideal,
then derivations of `k` with values in a vector space over the residue field of `A` extend to `A`.
-/
@[stacks 07PL]
private theorem exists_derivation_extension_of_formallySmoothNAdic (p : ℕ) (k : Type u) (A : Type v)
    [CommRing k] [CommRing A] [IsLocalRing A] [Algebra (ZMod p) k] [Algebra k A]
    [Algebra (ZMod p) A] (M : Type t) [AddCommGroup M] [Module (ResidueField A) M] [Module A M]
    [Module k M] [Module (ZMod p) M] [IsScalarTower A (ResidueField A) M] [IsScalarTower k A M]
    [IsScalarTower (ZMod p) A M]
    (h : RingHom.FormallySmoothNAdic.{max v t} (algebraMap k A) (maximalIdeal A))
    (d : Derivation (ZMod p) k M) :
    ∃ D : Derivation (ZMod p) A M, ∀ x, D (algebraMap k A x) = d x := by
  let K := ResidueField A
  let : Module Kᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite K).symm.toRingHom
  have : IsCentralScalar K M := ⟨fun _ _ ↦ rfl⟩
  have : IsScalarTower k K M := IsScalarTower.of_algebraMap_smul fun r x ↦ by
    rw [IsScalarTower.algebraMap_apply k A K, algebraMap_smul, algebraMap_smul]
  have : IsScalarTower (ZMod p) K M := IsScalarTower.of_algebraMap_smul fun r x ↦ by
    rw [IsScalarTower.algebraMap_apply (ZMod p) A K, algebraMap_smul, algebraMap_smul]
  let π : TrivSqZeroExt K M →+* K := (TrivSqZeroExt.fstHom K K M).toRingHom
  obtain ⟨g, hg, hgf⟩ := h.exists_lift_of_surjective (π := π)
    (fun x ↦ ⟨TrivSqZeroExt.inl x, rfl⟩) (TrivSqZeroExt.kerIdeal_sq K M)
    (f := d.toTrivSqZeroExt) (g := algebraMap A K) (RingHom.ext fun _ ↦ rfl)
    ⟨1, le_rfl, by rw [pow_one]; exact ker_residue.ge⟩
  let gₐ : A →ₐ[ZMod p] TrivSqZeroExt K M := { g with
    commutes' := fun x ↦ RingHom.congr_fun
      (Subsingleton.elim (g.comp (algebraMap (ZMod p) A)) (algebraMap (ZMod p) _)) x }
  exact ⟨derivationOfTrivSqZeroExt gₐ (RingHom.congr_fun hg),
    fun x ↦ congrArg TrivSqZeroExt.snd (RingHom.congr_fun hgf x)⟩

/-- If `A` is a local `k`-algebra which is formally smooth for the topology of the maximal ideal,
then `K ⊗ Ω_{k/𝔽_p} → K ⊗ Ω_{A/𝔽_p}` is injective for the residue field `K` of `A`. -/
private theorem injective_kaehlerDifferential_of_formallySmoothNAdic (p : ℕ) (k : Type u)
    (A : Type v) [CommRing k] [CommRing A] [IsLocalRing A] [Algebra k A] [Algebra (ZMod p) k]
    [Algebra (ZMod p) A] [IsScalarTower (ZMod p) k A]
    (h : RingHom.FormallySmoothNAdic.{max u v} (algebraMap k A) (maximalIdeal A)) :
    Function.Injective
      ((KaehlerDifferential.mapBaseChange (ZMod p) k A).baseChange (ResidueField A)) := by
  let K := ResidueField A
  let M := K ⊗[A] (A ⊗[k] Ω[k⁄ZMod p])
  let t₁ : Ω[k⁄ZMod p] →ₗ[k] A ⊗[k] Ω[k⁄ZMod p] :=
    TensorProduct.mk k A Ω[k⁄ZMod p] 1
  let t₂ : A ⊗[k] Ω[k⁄ZMod p] →ₗ[A] M :=
    TensorProduct.mk A K (A ⊗[k] Ω[k⁄ZMod p]) 1
  let d := ((t₂.restrictScalars k).comp t₁).compDer (KaehlerDifferential.D (ZMod p) k)
  obtain ⟨D, hD⟩ := exists_derivation_extension_of_formallySmoothNAdic p k A M h d
  let l := D.liftKaehlerDifferential.liftBaseChange K
  let f := (KaehlerDifferential.mapBaseChange (ZMod p) k A).baseChange K
  have hl : l.comp f = LinearMap.id := by
    ext x
    refine Eq.trans ?_ ((hD x).trans rfl)
    simp [f, l, KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D]
  exact Function.LeftInverse.injective (LinearMap.congr_fun hl)

/-- A Noetherian local algebra over a field which is formally smooth for the topology of the maximal
ideal is regular. -/
theorem RingHom.FormallySmoothNAdic.isRegularLocalRing {k : Type u} {A : Type v} [Field k]
    [CommRing A] [Algebra k A] [IsNoetherianRing A] [IsLocalRing A]
    (h : RingHom.FormallySmoothNAdic.{max u v} (Algebra.algebraMap k A) (maximalIdeal A)) :
    IsRegularLocalRing A := by
  let : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  let : TopologicalSpace A := (maximalIdeal A).adicTopology
  have : IsTopologicalRing A := (maximalIdeal A).ringFilterBasis.isTopologicalRing
  have : IsLinearTopology A A := (maximalIdeal A).isLinearTopology
  exact InfinitesimalLifting.isRegularLocalRing_of_isFormallySmooth_maximalIdeal
    ((isFormallySmooth_iff_formallySmoothNAdic _ _ rfl).mpr h)

/-- A Noetherian local algebra over a field of characteristic `p` is formally smooth for the
topology of the maximal ideal if and only if it is regular and `K ⊗ Ω_{k/𝔽_p} → K ⊗ Ω_{A/𝔽_p}` is
injective for its residue field `K`. -/
private theorem formallySmoothNAdic_iff_injective_kaehlerDifferential (p : ℕ) [Fact p.Prime]
    (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A] [IsNoetherianRing A]
    [IsLocalRing A] [Algebra (ZMod p) k] [Algebra (ZMod p) A] [IsScalarTower (ZMod p) k A] :
    RingHom.FormallySmoothNAdic.{max u v} (algebraMap k A) (maximalIdeal A) ↔
      IsRegularLocalRing A ∧ Function.Injective
        ((KaehlerDifferential.mapBaseChange (ZMod p) k A).baseChange (ResidueField A)) := by
  exact ⟨fun h ↦ ⟨h.isRegularLocalRing,
      injective_kaehlerDifferential_of_formallySmoothNAdic p k A h⟩,
    fun ⟨_, h⟩ ↦ formallySmoothNAdic_of_injective_kaehlerDifferential p k A h⟩

/-- Let `A` be a Noetherian local algebra over a field `k`.  In characteristic zero, `A` is regular
if and only if `k → A` is formally smooth for the topology of the maximal ideal.  In characteristic
`p` the following are equivalent:

1. `A` is geometrically regular over `k`;
2. `k → A` is formally smooth for the topology of the maximal ideal;
3. the base change of `A` to each finite extension of `k` in `k^{1/p}` is regular;
4. `A` is regular and the map of the first homologies of the cotangent complexes is injective;
5. `A` is regular and the map of the differentials over `𝔽_p` is injective after base change to the
  residue field. -/
@[stacks 07EL,
  ega "0 19.6.6" "a) <=> c)",
  ega "0 19.6.4" "char 0: a) ⇔ c)",
  ega "0 19.6.5" "form. smooth ⟹ geom reg",
  ega "0 22.1.2" "base a field, Noetherian",
  ega "0 22.2.2" "(i)&(ii), char p",
  ega "0 22.2.3" "a) (char p)",
  ega "0 22.7.2" "a) <=> c) char 0",
  ega "0 22.5.8",
  ega "0 22.6.7" "(i) b) ⇔ d)",
  ega "0 19.0.2" "special case",
  ega "0 19.6.7" "19.6.7(ii), special case"]
theorem formalSmoothness_maximalIdeal_characterizations (k : Type u) (A : Type v) [Field k]
    [CommRing A] [Algebra k A] [IsNoetherianRing A] [IsLocalRing A] :
    (let m := IsLocalRing.maximalIdeal A
     letI : TopologicalSpace k := ⊥
     letI : DiscreteTopology k := ⟨rfl⟩
     letI : TopologicalSpace A := m.adicTopology
     letI : IsTopologicalRing A := m.ringFilterBasis.isTopologicalRing
     letI : IsLinearTopology A A := m.isLinearTopology
     ∀ [CharZero k],
       IsRegularLocalRing A ↔
         IsFormallySmooth.{max u v} (algebraMap k A)) ∧
    (∀ (p : ℕ) [Fact p.Prime] [CharP k p],
      letI : Algebra (ZMod p) k := ZMod.algebra k p
      letI : Algebra (ZMod p) A :=
        ((algebraMap k A).comp (algebraMap (ZMod p) k)).toAlgebra
      letI : IsScalarTower (ZMod p) k A := IsScalarTower.of_algebraMap_eq' rfl
      letI : Algebra k (PerfectClosure k p) := (PerfectClosure.of k p).toAlgebra
      let m := IsLocalRing.maximalIdeal A
      letI : TopologicalSpace k := ⊥
      letI : DiscreteTopology k := ⟨rfl⟩
      letI : TopologicalSpace A := m.adicTopology
      letI : IsTopologicalRing A := m.ringFilterBasis.isTopologicalRing
      letI : IsLinearTopology A A := m.isLinearTopology
      List.TFAE [
        Algebra.IsGeometricallyRegular k A,
        IsFormallySmooth.{max u v} (algebraMap k A),
        (∀ (k' : IntermediateField k (PerfectClosure k p)),
          FiniteDimensional k k' →
          (∀ x : k', (x : PerfectClosure k p) ^ p ∈
            Set.range (algebraMap k (PerfectClosure k p))) →
          IsRegularRing (A ⊗[k] k')),
        IsRegularLocalRing A ∧
          Function.Injective
            (Algebra.H1Cotangent.map k A (IsLocalRing.ResidueField A)
              (IsLocalRing.ResidueField A)),
        IsRegularLocalRing A ∧
          Function.Injective
            ((KaehlerDifferential.mapBaseChange (ZMod p) k A).baseChange
              (IsLocalRing.ResidueField A))]) := by
  refine ⟨⟨fun _ ↦
      InfinitesimalLifting.isFormallySmooth_maximalIdeal_of_isRegularLocalRing
        (Algebra.isSeparableExtension_of_perfectField k (ResidueField A)),
    InfinitesimalLifting.isRegularLocalRing_of_isFormallySmooth_maximalIdeal⟩, fun p _ _ ↦ ?_⟩
  let : Algebra (ZMod p) k := ZMod.algebra k p
  let : Algebra (ZMod p) A := ((algebraMap k A).comp (algebraMap (ZMod p) k)).toAlgebra
  have : IsScalarTower (ZMod p) k A := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra k (PerfectClosure k p) := (PerfectClosure.of k p).toAlgebra
  let : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  let : TopologicalSpace A := (maximalIdeal A).adicTopology
  have : IsTopologicalRing A := (maximalIdeal A).ringFilterBasis.isTopologicalRing
  have : IsLinearTopology A A := (maximalIdeal A).isLinearTopology
  have h := geometricallyRegular_tfae p k A
  tfae_have 1 ↔ 3 := h.out 1 2
  tfae_have 1 ↔ 4 := h.out 1 3
  tfae_have 1 ↔ 5 := h.out 1 4
  tfae_have 2 ↔ 5 := (isFormallySmooth_iff_formallySmoothNAdic _ _ rfl).trans
    (formallySmoothNAdic_iff_injective_kaehlerDifferential p k A)
  tfae_finish

/-- A regular algebra over a field of characteristic zero is geometrically regular. -/
theorem isGeometricallyRegular_of_isRegularRing_of_charZero (k : Type u) (C : Type v) [Field k]
    [CommRing C] [Algebra k C] [CharZero k] [IsRegularRing C] :
    Algebra.IsGeometricallyRegular k C := by
  refine ⟨(Algebra.forall_isRegularRing_tensorProduct_essFiniteType_iff_finite_isPurelyInseparable
    k C).mpr fun K _ _ _ _ ↦ ?_⟩
  have hbij : Function.Bijective (algebraMap k K) :=
    ⟨(algebraMap k K).injective, IsPurelyInseparable.surjective_algebraMap_of_isSeparable k K⟩
  let e : K ≃ₐ[k] k := (AlgEquiv.ofBijective (Algebra.ofId k K) hbij).symm
  let e' : K ⊗[k] C ≃+* C :=
    ((Algebra.TensorProduct.congr e AlgEquiv.refl).trans
      (Algebra.TensorProduct.lid k C)).toRingEquiv
  exact IsRegularRing.of_ringEquiv e'.symm

/-- A Noetherian local algebra over a field is geometrically regular if and only if it is formally
smooth for the topology of the maximal ideal. -/
private theorem isGeometricallyRegular_iff_formallySmoothNAdic (k : Type u) (C : Type v) [Field k]
    [CommRing C] [Algebra k C] [IsNoetherianRing C] [IsLocalRing C] :
    Algebra.IsGeometricallyRegular k C ↔
      RingHom.FormallySmoothNAdic.{max u v} (algebraMap k C) (maximalIdeal C) := by
  let : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  let : TopologicalSpace C := (maximalIdeal C).adicTopology
  have : IsTopologicalRing C := (maximalIdeal C).ringFilterBasis.isTopologicalRing
  have : IsLinearTopology C C := (maximalIdeal C).isLinearTopology
  rw [← isFormallySmooth_iff_formallySmoothNAdic (algebraMap k C) (maximalIdeal C) rfl]
  obtain _ | ⟨p, _, _⟩ := CharP.exists' k
  · have hC : IsRegularLocalRing C ↔ IsRegularRing C :=
      (IsLocalRing.isRegularRing_tfae (R := C)).out 1 3
    rw [← (formalSmoothness_maximalIdeal_characterizations k C).1, hC]
    refine ⟨fun h ↦ ?_, fun _ ↦ isGeometricallyRegular_of_isRegularRing_of_charZero k C⟩
    have : IsRegularRing (k ⊗[k] C) := h.isRegularRing_tensorProduct k
    exact IsRegularRing.of_ringEquiv (Algebra.TensorProduct.lid k C).toRingEquiv
  · exact ((formalSmoothness_maximalIdeal_characterizations k C).2 p).out 1 2

/-! ### Lifting along a flat homomorphism -/

/-- Let `D → S` be a surjection of `R`-algebras whose kernel is killed by `I`.  If `S` is flat over
`R`, then the kernel has intersection zero with `I D`. -/
private theorem ker_inf_map_eq_bot {R D S : Type*} [CommRing R] [CommRing D] [CommRing S]
    {ρ : R →+* D} {π : D →+* S} (hπ : Function.Surjective π) (hflat : (π.comp ρ).Flat) {I : Ideal R}
    (h : RingHom.ker π * I.map ρ = ⊥) : RingHom.ker π ⊓ I.map ρ = ⊥ := by
  let : Algebra R D := ρ.toAlgebra
  let : Algebra R S := (π.comp ρ).toAlgebra
  have : Module.Flat R S := hflat
  let πₐ : D →ₐ[R] S := { π with commutes' := fun _ ↦ rfl }
  have hzero : I • LinearMap.ker πₐ.toLinearMap = ⊥ :=
    eq_bot_iff.mpr <| Submodule.smul_le.mpr fun i hi x hx ↦ by
      have hx : x * ρ i ∈ RingHom.ker π * I.map ρ :=
        Ideal.mul_mem_mul (show x ∈ RingHom.ker π from hx) (Ideal.mem_map_of_mem ρ hi)
      rw [h, mul_comm] at hx
      rwa [Algebra.smul_def]
  have key := LinearMap.ker_inf_smul_top_eq_smul_of_flat I πₐ.toLinearMap hπ
  rw [hzero, Ideal.smul_top_eq_map] at key
  exact eq_bot_iff.mpr fun x hx ↦ (key ▸ ⟨hx.1, hx.2⟩ : x ∈ (⊥ : Submodule R D))

/-- For ideals `n` and `a` of a Noetherian ring and a number `m`, a power `n ^ j` with `j ≥ m` has
`n ^ j ∩ a ⊆ n ^ m a`. -/
private theorem exists_pow_inf_le_pow_mul {S : Type*} [CommRing S] [IsNoetherianRing S]
    (n a : Ideal S) (m : ℕ) : ∃ j, m ≤ j ∧ n ^ j ⊓ a ≤ n ^ m * a := by
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul n (a : Submodule S S)
  refine ⟨m + c, Nat.le_add_right m c, ?_⟩
  have h := hc (m + c) (Nat.le_add_left c m)
  rw [Nat.add_sub_cancel, Ideal.smul_eq_mul, Ideal.mul_top] at h
  exact h.le.trans (Submodule.smul_mono le_rfl inf_le_right)

/-- Let `π : D → S` be a surjection onto a Noetherian ring and `P` and `Q` ideals of `D` which have
intersection zero with its kernel.  If the image of `P` contains `n ^ m`, then an ideal `M ⊇ Q` has
intersection zero with the kernel and its image contains a power of `n`. -/
private theorem exists_ideal_ker_inf_eq_bot {D S : Type*} [CommRing D] [CommRing S]
    [IsNoetherianRing S] {π : D →+* S} (hπ : Function.Surjective π) {P Q : Ideal D}
    (hP : RingHom.ker π ⊓ P = ⊥) (hQ : RingHom.ker π ⊓ Q = ⊥) {n : Ideal S} {m : ℕ}
    (hn : n ^ m ≤ P.map π) :
    ∃ M : Ideal D, Q ≤ M ∧ RingHom.ker π ⊓ M = ⊥ ∧ ∃ j, m ≤ j ∧ n ^ j ≤ M.map π := by
  obtain ⟨j, hj, hjQ⟩ := exists_pow_inf_le_pow_mul n (Q.map π) m
  refine ⟨Q ⊔ (P ⊓ (n ^ j).comap π), le_sup_left, eq_bot_iff.mpr ?_, j, hj, fun t ht ↦ ?_⟩
  · rintro x ⟨hx, hxM⟩
    obtain ⟨y, hy, u, ⟨huP, hun⟩, rfl⟩ := Submodule.mem_sup.mp hxM
    have h0 : π y + π u = 0 := (map_add π y u).symm.trans hx
    have hyn : π y ∈ n ^ j ⊓ Q.map π :=
      ⟨eq_neg_of_add_eq_zero_left h0 ▸ neg_mem hun, Ideal.mem_map_of_mem π hy⟩
    have hle : n ^ m * Q.map π ≤ (P ⊓ Q).map π :=
      (Ideal.mul_mono_left hn).trans
        ((Ideal.map_mul π P Q).ge.trans (Ideal.map_mono Ideal.mul_le_inf))
    obtain ⟨z, ⟨hzP, hzQ⟩, hz⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp (hle (hjQ hyn))
    have hyz : y - z ∈ RingHom.ker π ⊓ Q :=
      ⟨(map_sub π y z).trans (by rw [hz, sub_self]), sub_mem hy hzQ⟩
    rw [hQ, Submodule.mem_bot, sub_eq_zero] at hyz
    exact hP ▸ ⟨hx, add_mem (hyz ▸ hzP) huP⟩
  · obtain ⟨p, hp, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective π hπ).mp (hn (Ideal.pow_le_pow_right hj ht))
    exact Ideal.mem_map_of_mem π (Ideal.mem_sup_right ⟨hp, ht⟩)

/-- Let `π : D → S` be a surjection of `R`-algebras with kernel of square zero, and `M` an ideal of
`D` which contains `I D`, has intersection zero with the kernel, and whose image contains a power of
`n`.  If lifts of homomorphisms from `S` which kill a power of `n` exist along square-zero
extensions of `R ⧸ I`-algebras, then `π` has a section over `R`. -/
private theorem exists_section_of_ker_inf_eq_bot {R : Type*} {S : Type v} {D : Type (max u v)}
    [CommRing R] [CommRing S] [CommRing D] {f : R →+* S} {I : Ideal R} {n : Ideal S}
    (H : ∀ (T : Type (max u v)) [CommRing T] (K : Ideal T), K ^ 2 = ⊥ →
      ∀ (α : R →+* T), I ≤ RingHom.ker α → ∀ (β : S →+* T ⧸ K),
        β.comp f = (Ideal.Quotient.mk K).comp α →
        (∃ j : ℕ, 1 ≤ j ∧ n ^ j ≤ RingHom.ker β) →
        ∃ γ : S →+* T, (Ideal.Quotient.mk K).comp γ = β ∧ γ.comp f = α)
    {ρ : R →+* D} {π : D →+* S} (hπ : Function.Surjective π) (hπρ : π.comp ρ = f)
    (hker : RingHom.ker π ^ 2 = ⊥) {M : Ideal D} (hIM : I.map ρ ≤ M) (hM : RingHom.ker π ⊓ M = ⊥)
    {j : ℕ} (hj : 1 ≤ j) (hn : n ^ j ≤ M.map π) :
    ∃ s : S →+* D, π.comp s = RingHom.id S ∧ s.comp f = ρ := by
  let K : Ideal (D ⧸ M) := (RingHom.ker π).map (Ideal.Quotient.mk M)
  have hK : K ^ 2 = ⊥ := by rw [← Ideal.map_pow, hker, Ideal.map_bot]
  let α : R →+* D ⧸ M := (Ideal.Quotient.mk M).comp ρ
  have hα : I ≤ RingHom.ker α := fun i hi ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (hIM (Ideal.mem_map_of_mem ρ hi))
  let β : S →+* (D ⧸ M) ⧸ K := π.liftOfSurjective hπ
    ⟨(Ideal.Quotient.mk K).comp (Ideal.Quotient.mk M), fun x hx ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)⟩
  have hβ (x : D) : β (π x) = Ideal.Quotient.mk K (Ideal.Quotient.mk M x) :=
    RingHom.liftOfSurjective_comp_apply π hπ _ x
  have hβn : n ^ j ≤ RingHom.ker β := hn.trans <| Ideal.map_le_iff_le_comap.mpr fun x hx ↦
    (hβ x).trans (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero])
  obtain ⟨γ, hγK, hγf⟩ := H (D ⧸ M) K hK α hα β
    (RingHom.ext fun r ↦ (congrArg β (RingHom.congr_fun hπρ r)).symm.trans (hβ (ρ r))) ⟨j, hj, hβn⟩
  obtain ⟨s, hsπ, hsM⟩ := RingHom.section_of_disjoint π hπ M hM γ fun e ↦
    (RingHom.congr_fun hγK (π e)).trans (hβ e)
  refine ⟨s, RingHom.ext hsπ, RingHom.ext fun r ↦ sub_eq_zero.mp ?_⟩
  have h : s (f r) - ρ r ∈ RingHom.ker π ⊓ M :=
    ⟨(map_sub π _ _).trans (sub_eq_zero.mpr ((hsπ (f r)).trans (RingHom.congr_fun hπρ r).symm)),
      Ideal.Quotient.eq.mp ((hsM (f r)).trans (RingHom.congr_fun hγf r))⟩
  rwa [hM] at h

/-- Let `S` be flat over `R`, and let lifts of homomorphisms from `S` which kill a power of `n`
exist along square-zero extensions of `R ⧸ I`-algebras.  Then they exist along surjections of
`R`-algebras whose kernel has square zero and is killed by `I`. -/
private theorem exists_lift_of_map_mul_ker_eq_bot {R : Type*} {S : Type v} {E C : Type (max u v)}
    [CommRing R] [CommRing S] [CommRing E] [CommRing C] [IsNoetherianRing S] {f : R →+* S}
    (hflat : f.Flat) {I : Ideal R} {n : Ideal S}
    (H : ∀ (T : Type (max u v)) [CommRing T] (K : Ideal T), K ^ 2 = ⊥ →
      ∀ (α : R →+* T), I ≤ RingHom.ker α → ∀ (β : S →+* T ⧸ K),
        β.comp f = (Ideal.Quotient.mk K).comp α →
        (∃ j : ℕ, 1 ≤ j ∧ n ^ j ≤ RingHom.ker β) →
        ∃ γ : S →+* T, (Ideal.Quotient.mk K).comp γ = β ∧ γ.comp f = α)
    {q : E →+* C} (hq : Function.Surjective q) (hL : RingHom.ker q ^ 2 = ⊥) {a : R →+* E}
    (haL : I.map a * RingHom.ker q = ⊥) {φ : S →+* C} (hcomm : φ.comp f = q.comp a)
    (hφ : ∃ m : ℕ, 1 ≤ m ∧ n ^ m ≤ RingHom.ker φ) :
    ∃ g : S →+* E, q.comp g = φ ∧ g.comp f = a := by
  obtain ⟨m, hm, hφ⟩ := hφ
  let D : Subring (E × S) := RingHom.eqLocus (q.comp (RingHom.fst E S)) (φ.comp (RingHom.snd E S))
  let π : D →+* S := (RingHom.snd E S).comp D.subtype
  let π₁ : D →+* E := (RingHom.fst E S).comp D.subtype
  let ρ : R →+* D := (a.prod f).codRestrict D fun r ↦ (RingHom.congr_fun hcomm r).symm
  have hπ : Function.Surjective π := fun s ↦ (hq (φ s)).elim fun e he ↦ ⟨⟨(e, s), he⟩, rfl⟩
  have hker {x : D} (hx : x ∈ RingHom.ker π) : π₁ x ∈ RingHom.ker q :=
    (x.2 : q x.1.1 = φ x.1.2).trans ((congrArg φ hx).trans (map_zero φ))
  have hext {x : D} (h₁ : π₁ x = 0) (h : π x = 0) : x = 0 := Subtype.ext (Prod.ext h₁ h)
  have hsq : RingHom.ker π ^ 2 = ⊥ := by
    rw [eq_bot_iff, pow_two, Ideal.mul_le]
    refine fun x hx y hy ↦ hext ?_ (by rw [map_mul, show π x = 0 from hx, zero_mul])
    have h := Ideal.mul_mem_mul (hker hx) (hker hy)
    rwa [← pow_two, hL, ← map_mul] at h
  have hI : RingHom.ker π * I.map ρ = ⊥ := by
    rw [eq_bot_iff, Ideal.mul_le]
    refine fun x hx y hy ↦ hext ?_ (by rw [map_mul, show π x = 0 from hx, zero_mul])
    have hρ : (I.map ρ).map π₁ = I.map a := Ideal.map_map ρ π₁
    have h := Ideal.mul_mem_mul (hρ ▸ Ideal.mem_map_of_mem π₁ hy) (hker hx)
    rwa [haL, mul_comm, ← map_mul] at h
  obtain ⟨M, hIM, hM, j, hj, hn⟩ := exists_ideal_ker_inf_eq_bot (P := RingHom.ker π₁) hπ
    (eq_bot_iff.mpr fun x hx ↦ hext hx.2 hx.1) (ker_inf_map_eq_bot hπ hflat hI) (n := n) (m := m)
    fun t ht ↦ Ideal.mem_map_of_mem π (x := ⟨(0, t), (map_zero q).trans (hφ ht).symm⟩) rfl
  obtain ⟨s, hs, hsf⟩ := exists_section_of_ker_inf_eq_bot.{u} H hπ rfl hsq hIM hM (hm.trans hj) hn
  refine ⟨π₁.comp s, RingHom.ext fun t ↦ ?_, by rw [RingHom.comp_assoc, hsf]; rfl⟩
  exact ((s t).2 : q (s t).1.1 = φ (s t).1.2).trans (congrArg φ (RingHom.congr_fun hs t))

/-- The same lifts exist along surjections whose kernel has square zero and is killed by a power of
`I`. -/
private theorem exists_lift_of_pow_mul_ker_eq_bot {R : Type*} {S : Type v} [CommRing R]
    [CommRing S] [IsNoetherianRing S] {f : R →+* S} (hflat : f.Flat) {I : Ideal R} {n : Ideal S}
    (H : ∀ (T : Type (max u v)) [CommRing T] (K : Ideal T), K ^ 2 = ⊥ →
      ∀ (α : R →+* T), I ≤ RingHom.ker α → ∀ (β : S →+* T ⧸ K),
        β.comp f = (Ideal.Quotient.mk K).comp α →
        (∃ j : ℕ, 1 ≤ j ∧ n ^ j ≤ RingHom.ker β) →
        ∃ γ : S →+* T, (Ideal.Quotient.mk K).comp γ = β ∧ γ.comp f = α)
    (t : ℕ) {E C : Type (max u v)} [CommRing E] [CommRing C] {q : E →+* C}
    (hq : Function.Surjective q) (hL : RingHom.ker q ^ 2 = ⊥) {a : R →+* E}
    (haL : I.map a ^ (t + 1) * RingHom.ker q = ⊥) {φ : S →+* C} (hcomm : φ.comp f = q.comp a)
    (hφ : ∃ m : ℕ, 1 ≤ m ∧ n ^ m ≤ RingHom.ker φ) :
    ∃ g : S →+* E, q.comp g = φ ∧ g.comp f = a := by
  induction t generalizing E C with
  | zero => exact exists_lift_of_map_mul_ker_eq_bot.{u} hflat H hq hL (by simpa using haL) hcomm hφ
  | succ t ih =>
    let L : Ideal E := I.map a ^ (t + 1) * RingHom.ker q
    have hLq : L ≤ RingHom.ker q := Ideal.mul_le_right
    let q' : E ⧸ L →+* C := Ideal.Quotient.lift L q hLq
    have hker : RingHom.ker q' = (RingHom.ker q).map (Ideal.Quotient.mk L) :=
      Ideal.ker_quotient_lift q hLq
    have hsq : RingHom.ker q' ^ 2 = ⊥ := by rw [hker, ← Ideal.map_pow, hL, Ideal.map_bot]
    have hL' : L ^ 2 = ⊥ := eq_bot_iff.mpr ((Ideal.pow_right_mono hLq 2).trans hL.le)
    have hann : I.map ((Ideal.Quotient.mk L).comp a) ^ (t + 1) * RingHom.ker q' = ⊥ := by
      rw [hker, ← Ideal.map_map, ← Ideal.map_pow, ← Ideal.map_mul]
      exact Ideal.map_quotient_self L
    obtain ⟨g', hg', hgf⟩ := ih (Ideal.Quotient.lift_surjective_of_surjective L hLq hq) hsq hann
      (hcomm.trans (RingHom.ext fun _ ↦ rfl)) hφ
    obtain ⟨m, hm, hφ⟩ := hφ
    obtain ⟨g, hg, hga⟩ := exists_lift_of_map_mul_ker_eq_bot.{u} (a := a) hflat H
      (Ideal.Quotient.mk_surjective (I := L)) (by rwa [Ideal.mk_ker])
      (by rw [Ideal.mk_ker, ← haL, ← mul_assoc, ← pow_succ']) hgf
      ⟨m * 2, Nat.mul_pos hm two_pos, RingHom.pow_le_ker_of_comp_eq hsq hφ hg'⟩
    exact ⟨g, (congrArg q'.comp hg).trans hg', hga⟩

/-! ### Local homomorphisms -/

/-- The kernel of the homomorphism from `B` to the special fibre is the extension of the maximal
ideal of `A`. -/
private theorem ker_includeRight_residueField (A B : Type*) [CommRing A] [IsLocalRing A]
    [CommRing B] [Algebra A B] :
    RingHom.ker (Algebra.TensorProduct.includeRight : B →ₐ[A] ResidueField A ⊗[A] B) =
      (maximalIdeal A).map (algebraMap A B) := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (maximalIdeal A)
  ext b
  have h : e (Ideal.Quotient.mk _ b) = 1 ⊗ₜ[A] b :=
    Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk B (maximalIdeal A) b
  rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem, ← e.map_eq_zero_iff]
  exact (Iff.of_eq (congrArg (· = 0) h)).symm

/-- If the special fibre is formally smooth for the topology of the maximal ideal, then lifts of
homomorphisms from `B` which kill a power of the maximal ideal exist along square-zero extensions of
algebras over the residue field of `A`. -/
private theorem exists_lift_of_maximalIdeal_le_ker
    {A : Type u} {B : Type v} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)]
    (hbar : RingHom.FormallySmoothNAdic.{max u v}
      (algebraMap (ResidueField A) (ResidueField A ⊗[A] B))
      (maximalIdeal (ResidueField A ⊗[A] B)))
    (T : Type (max u v)) [CommRing T] (K : Ideal T) (hK : K ^ 2 = ⊥)
    (α : A →+* T) (hα : maximalIdeal A ≤ RingHom.ker α) (β : B →+* T ⧸ K)
    (hβf : β.comp (algebraMap A B) = (Ideal.Quotient.mk K).comp α)
    (hβn : ∃ j : ℕ, 1 ≤ j ∧ maximalIdeal B ^ j ≤ RingHom.ker β) :
    ∃ γ : B →+* T, (Ideal.Quotient.mk K).comp γ = β ∧ γ.comp (algebraMap A B) = α := by
  let i : B →ₐ[A] ResidueField A ⊗[A] B := Algebra.TensorProduct.includeRight
  have hi : Function.Surjective i.toRingHom :=
    Algebra.TensorProduct.includeRight_surjective B residue_surjective
  have hker : RingHom.ker i.toRingHom ≤ RingHom.ker β :=
    (ker_includeRight_residueField A B).le.trans <| Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      (RingHom.congr_fun hβf x).trans ((congrArg (Ideal.Quotient.mk K) (hα hx)).trans
        (map_zero (Ideal.Quotient.mk K)))
  let β' : ResidueField A ⊗[A] B →+* T ⧸ K := i.toRingHom.liftOfSurjective hi ⟨β, hker⟩
  have hβ' : β'.comp i.toRingHom = β :=
    RingHom.ext (RingHom.liftOfSurjective_comp_apply _ hi ⟨β, hker⟩)
  have hik (x : A) : i (algebraMap A B x) =
      algebraMap (ResidueField A) (ResidueField A ⊗[A] B) (residue A x) :=
    (i.commutes x).trans (IsScalarTower.algebraMap_apply A (ResidueField A) _ x)
  obtain ⟨j, hj, hjβ⟩ := hβn
  obtain ⟨γ, hγ, hγα⟩ := hbar T K hK (Ideal.Quotient.lift (maximalIdeal A) α hα) β'
    (Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ (congrArg β' (hik x)).symm.trans
      ((RingHom.congr_fun hβ' _).trans (RingHom.congr_fun hβf x))))
    ⟨j, hj, by
      rw [← map_maximalIdeal_of_surjective i.toRingHom hi, ← Ideal.map_pow,
        Ideal.map_le_iff_le_comap]
      exact fun b hb ↦ (RingHom.congr_fun hβ' b).trans (hjβ hb)⟩
  exact ⟨γ.comp i.toRingHom, by rw [← RingHom.comp_assoc, hγ, hβ'],
    RingHom.ext fun x ↦ (congrArg γ (hik x)).trans (RingHom.congr_fun hγα (residue A x))⟩

/-- A flat local homomorphism of Noetherian local rings is formally smooth for the topology of the
maximal ideal if its special fibre is. -/
theorem formallySmoothNAdic_of_flat_of_specialFiber
    {A : Type u} {B : Type v} [CommRing A] [IsLocalRing A] [CommRing B] [IsNoetherianRing B]
    [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (hbar : RingHom.FormallySmoothNAdic.{max u v}
      (algebraMap (ResidueField A) (ResidueField A ⊗[A] B))
      (maximalIdeal (ResidueField A ⊗[A] B))) :
    RingHom.FormallySmoothNAdic.{max u v} (algebraMap A B) (maximalIdeal B) := by
  intro E _ J hJ a ψ hcomm ⟨m, hm, hk⟩
  have hle : (maximalIdeal A).map a ^ m ≤ J := by
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro x hx
    refine (Ideal.Quotient.eq_zero_iff_mem (I := J) (a := a x)).mp
      ((RingHom.congr_fun hcomm x).symm.trans (hk ?_))
    refine Ideal.pow_right_mono (map_maximalIdeal_le (algebraMap A B)) m ?_
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hx
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by lia⟩
  refine exists_lift_of_pow_mul_ker_eq_bot.{u} (RingHom.flat_algebraMap_iff.mpr inferInstance)
    (exists_lift_of_maximalIdeal_le_ker hbar) t Ideal.Quotient.mk_surjective
    (by rwa [Ideal.mk_ker]) ?_ hcomm ⟨t + 1, hm, hk⟩
  rw [Ideal.mk_ker, eq_bot_iff, ← hJ, pow_two]
  exact Ideal.mul_mono_left hle

/-- The special fibre of a local homomorphism which is formally smooth for the topology of the
maximal ideal is formally smooth. -/
private theorem formallySmoothNAdic_specialFiber {A : Type u} {B : Type v} [CommRing A]
    [IsLocalRing A] [CommRing B] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    (h : RingHom.FormallySmoothNAdic.{t} (algebraMap A B) (maximalIdeal B)) :
    RingHom.FormallySmoothNAdic.{t} (algebraMap (ResidueField A) (ResidueField A ⊗[A] B))
      (maximalIdeal (ResidueField A ⊗[A] B)) := by
  let k := ResidueField A
  let : Algebra k (B ⊗[A] k) := Algebra.TensorProduct.rightAlgebra
  let e : (B ⊗[A] k) ≃ₐ[k] k ⊗[A] B :=
    { (Algebra.TensorProduct.comm A B k).toRingEquiv with commutes' := fun _ ↦ rfl }
  have : IsLocalRing (B ⊗[A] k) := e.symm.toRingEquiv.isLocalRing
  refine .of_algEquiv e ?_
  rw [← map_maximalIdeal_of_surjective (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] k)
    fun x ↦ (Algebra.TensorProduct.includeRight_surjective B residue_surjective (e x)).imp
      fun _ hb ↦ e.injective hb]
  exact h.baseChange (R' := k) (maximalIdeal B)

/-- For a local homomorphism `f : A → B` of Noetherian local rings with special fibre `B̄` over the
residue field `k` of `A` the following are equivalent:

1. `f` is flat and `B̄` is geometrically regular over `k`;
2. `f` is flat and `k → B̄` is formally smooth for the topology of the maximal ideal;
3. `f` is formally smooth for the topology of the maximal ideal. -/
@[stacks 07NQ,
  ega "0 19.0.2" "I",
  ega "0 19.7.1" "more general",
  sga "1 III 1.7" "Noetherian local rings", sga "1 III 1.3" "more general"]
theorem flat_geometricallyRegular_specialFiber_formallySmooth_tfae {A : Type u} {B : Type v}
    [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [CommRing B] [IsNoetherianRing B]
    [IsLocalRing B] (f : A →+* B) [IsLocalHom f] :
    letI : Algebra A B := f.toAlgebra
    let k := ResidueField A
    let Bbar := k ⊗[A] B
    List.TFAE [
      Module.Flat A B ∧ Algebra.IsGeometricallyRegular k Bbar,
      Module.Flat A B ∧
        RingHom.FormallySmoothNAdic.{max u v}
          (algebraMap k Bbar) (maximalIdeal Bbar),
      RingHom.FormallySmoothNAdic.{max u v} f (maximalIdeal B)] := by
  let : Algebra A B := f.toAlgebra
  have : IsLocalHom (algebraMap A B) := ‹IsLocalHom f›
  have : IsNoetherianRing (ResidueField A ⊗[A] B) :=
    isNoetherianRing_of_surjective B _ Algebra.TensorProduct.includeRight.toRingHom
      (Algebra.TensorProduct.includeRight_surjective B residue_surjective)
  tfae_have 1 ↔ 2 := and_congr_right fun _ ↦ isGeometricallyRegular_iff_formallySmoothNAdic _ _
  tfae_have 2 → 3 := fun ⟨_, h⟩ ↦ formallySmoothNAdic_of_flat_of_specialFiber h
  tfae_have 3 → 2 := fun h ↦
    ⟨flat_of_isFormallySmooth_maximalIdeal_adic f h, formallySmoothNAdic_specialFiber h⟩
  tfae_finish

