/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GlobalDimension/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.Baer
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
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
public import Mathlib.RingTheory.LocalProperties.InjectiveDimension
public import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
public import Mathlib.RingTheory.Radical.NatInt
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
public import Mathlib.Topology.Sheaves.Init
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Global dimension of a Noetherian ring and its localizations

## Main results

* `Ring.forall_hasProjectiveDimensionLE_iff_forall_isLocalization_maximal`: a Noetherian ring has
  global dimension `≤ n` if and only if its localizations at the maximal ideals do.

## References

* [Stacks Project, Tag 00O8](https://stacks.math.columbia.edu/tag/00O8)
* [Stacks Project, Tag 00O9](https://stacks.math.columbia.edu/tag/00O9)
-/

@[expose] public section

universe u v

@[expose] public section

namespace DCAG.GlobalDimension.LocalGlobal

universe u' w w' x x'

open CategoryTheory ModuleCat

/-- If every cyclic module `A ⧸ I` has projective dimension `≤ n`, then every `A`-module has
injective dimension `≤ n`. This is Baer's criterion, in the Ext form
`ModuleCat.hasInjectiveDimensionLE_of_quotients`. -/
@[ega "0 17.2.8" "(a') ⇒ (b)"]
private lemma forall_hasInjectiveDimensionLE_of_forall_quotient
    (A : Type w) [CommRing A] [Small.{w'} A] (n : ℕ)
    (h : ∀ I : Ideal A, HasProjectiveDimensionLE
      (ModuleCat.of A (Shrink.{w'} (A ⧸ I))) n) (Y : ModuleCat.{w'} A) :
    HasInjectiveDimensionLE Y n := by
  refine ModuleCat.hasInjectiveDimensionLE_of_quotients Y n (fun I => ?_)
  have := h I
  exact subsingleton_of_forall_eq 0
    (fun e => e.eq_zero_of_hasProjectiveDimensionLT (n + 1) le_rfl)

/-- If every `A`-module has injective dimension `≤ n`, then every `A`-module has projective
dimension `≤ n`: both say that `Ext^i` vanishes for `i > n`. -/
@[ega "0 17.2.8" "(b) ⇒ (a)"]
private lemma hasProjectiveDimensionLE_of_forall_hasInjectiveDimensionLE
    (A : Type w) [CommRing A] [Small.{w'} A] (n : ℕ)
    (h : ∀ Y : ModuleCat.{w'} A, HasInjectiveDimensionLE Y n) (M : ModuleCat.{w'} A) :
    HasProjectiveDimensionLE M n := by
  refine hasProjectiveDimensionLT_of_enoughInjectives M (n + 1) (fun Y => ?_)
  have := h Y
  exact subsingleton_of_forall_eq 0
    (fun e => e.eq_zero_of_hasInjectiveDimensionLT (n + 1) le_rfl)

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- A bound on the global dimension is carried along a ring isomorphism, and across a change of
the universe the modules are taken in: it is enough to carry it on cyclic modules, and a cyclic
module of `B` is a cyclic module of `A` for the `A`-action obtained from `e`. -/
private lemma forall_hasInjectiveDimensionLE_of_ringEquiv
    {A : Type w} [CommRing A] [Small.{w'} A] {B : Type x} [CommRing B] [Small.{x'} B]
    (e : A ≃+* B) (n : ℕ)
    (h : ∀ M : ModuleCat.{w'} A, HasProjectiveDimensionLE M n) (Y : ModuleCat.{x'} B) :
    HasInjectiveDimensionLE Y n := by
  refine forall_hasInjectiveDimensionLE_of_forall_quotient B n (fun I => ?_) Y
  have hsB : Small.{w'} B := small_of_surjective e.surjective
  have hsQ : Small.{w'} (B ⧸ I) := small_of_surjective Ideal.Quotient.mk_surjective
  let _ : Module A (B ⧸ I) := Module.compHom _ (e : A →+* B)
  let eid : (B ⧸ I) ≃ₛₗ[(e : A →+* B)] (B ⧸ I) :=
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let e' : Shrink.{w'} (B ⧸ I) ≃ₛₗ[(e : A →+* B)] Shrink.{x'} (B ⧸ I) :=
    ((Shrink.linearEquiv.{w'} A (B ⧸ I)).trans eid).trans
      (Shrink.linearEquiv.{x'} B (B ⧸ I)).symm
  have := h (.of A (Shrink.{w'} (B ⧸ I)))
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv e
    (M := .of A (Shrink.{w'} (B ⧸ I))) (N := .of B (Shrink.{x'} (B ⧸ I))) e' n

/-- Stacks 00O8 (2). If every `R`-module has projective dimension `≤ n`, then so does every
module over a localization `S⁻¹R`: such a module is its own localization. -/
private lemma hasProjectiveDimensionLE_localization
    {R : Type u} [CommRing R] [Small.{u'} R] (S : Submonoid R) (n : ℕ)
    (h : ∀ M : ModuleCat.{u'} R, HasProjectiveDimensionLE M n)
    (Z : ModuleCat.{u'} (Localization S)) : HasProjectiveDimensionLE Z n := by
  have : Small.{u'} (Localization S) := small_of_surjective Localization.mkHom_surjective
  let M' := (Z : Type u')
  let _ : Module R M' := Module.compHom M' (algebraMap R (Localization S))
  have _ : IsScalarTower R (Localization S) M' := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have _ : IsLocalizedModule S (LinearMap.id : M' →ₗ[R] M') :=
    isLocalizedModule_id S M' (Localization S)
  let eA : ((ModuleCat.of R M').localizedModule S) ≃ₗ[Localization S] M' :=
    LinearEquiv.extendScalarsOfIsLocalization S (Localization S)
      (IsLocalizedModule.linearEquiv S ((ModuleCat.of R M').localizedModuleMkLinearMap S)
        (LinearMap.id : M' →ₗ[R] M'))
  have := h (ModuleCat.of R M')
  have : HasProjectiveDimensionLE ((ModuleCat.of R M').localizedModule S) n :=
    ModuleCat.localizedModule_hasProjectiveDimensionLE n S _
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
    (M := (ModuleCat.of R M').localizedModule S) (N := Z) eA n

/-- **Global dimension of a Noetherian ring is detected at the maximal ideals.** For a Noetherian
ring `R` and `n : ℕ`, every `R`-module has projective dimension `≤ n` if and only if, for every
maximal ideal `𝔪` of `R`, every module over the localization `R_𝔪` has projective dimension `≤ n`.
Taking `∃ n` on both sides gives the source's statement that `R` has finite global dimension iff
the global dimensions of the `R_𝔪` are bounded. -/
@[stacks 00O9]
public theorem _root_.Ring.forall_hasProjectiveDimensionLE_iff_forall_isLocalization_maximal
    {R : Type u} [CommRing R] [IsNoetherianRing R] (n : ℕ)
    (Rₘ : (𝔪 : Ideal R) → [𝔪.IsMaximal] → Type v)
    [∀ (𝔪 : Ideal R) [𝔪.IsMaximal], CommRing (Rₘ 𝔪)]
    [∀ (𝔪 : Ideal R) [𝔪.IsMaximal], Algebra R (Rₘ 𝔪)]
    [∀ (𝔪 : Ideal R) [𝔪.IsMaximal], IsLocalization.AtPrime (Rₘ 𝔪) 𝔪] :
    (∀ M : ModuleCat.{u} R, HasProjectiveDimensionLE M n) ↔
      ∀ (𝔪 : Ideal R) [𝔪.IsMaximal] (M : ModuleCat.{v} (Rₘ 𝔪)),
        HasProjectiveDimensionLE M n := by
  refine ⟨fun hR 𝔪 _ M => ?_, fun h => ?_⟩
  · exact hasProjectiveDimensionLE_of_forall_hasInjectiveDimensionLE (Rₘ 𝔪) n
      (forall_hasInjectiveDimensionLE_of_ringEquiv
        (IsLocalization.algEquiv 𝔪.primeCompl (Localization 𝔪.primeCompl) (Rₘ 𝔪)).toRingEquiv n
        (hasProjectiveDimensionLE_localization 𝔪.primeCompl n hR)) M
  · refine hasProjectiveDimensionLE_of_forall_hasInjectiveDimensionLE R n fun Y => ?_
    refine (ModuleCat.hasInjectiveDimensionLE_iff_forall_maximalSpectrum n Y).mpr fun m => ?_
    have := m.2
    exact forall_hasInjectiveDimensionLE_of_ringEquiv
      (IsLocalization.algEquiv m.1.primeCompl (Rₘ m.1) (Localization m.1.primeCompl)).toRingEquiv n
      (h m.1) _

end DCAG.GlobalDimension.LocalGlobal

end

@[expose] public section

open CategoryTheory

end
