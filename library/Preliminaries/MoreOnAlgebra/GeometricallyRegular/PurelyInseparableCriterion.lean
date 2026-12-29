/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyRegular/PurelyInseparableCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Order.SuccPred.Nat
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Abel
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
import Mathlib.Topology.Sheaves.Init
import Preliminaries.Tags.StacksAttribute
import Mathlib.RingTheory.RingHom.Etale
import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Mathlib
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.PerfectClosure
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Preliminaries.MoreOnAlgebra.KaehlerDifferential.CartierEquality
public import Preliminaries.CommutativeAlgebra.Flat.RegularSequence
public import Preliminaries.CommutativeAlgebra.FormallySmooth.Field
public import Preliminaries.CommutativeAlgebra.GeometricallyRegular.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyRegular.FieldExtension
public import Preliminaries.CommutativeAlgebra.NaiveCotangent.H1
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.CommutativeAlgebra.Cotangent.H1BaseChange

@[expose] public section

/-!
# Geometric regularity over an imperfect base field

Let `A` be a Noetherian local algebra over a field `k` of positive characteristic `p`, with residue
field `K`. This file characterizes geometric regularity of `A` over `k` by regularity after the
finite base changes inside `k^{1/p}`, and by injectivity of the canonical maps
`H₁(L_{K/k}) → 𝔪/𝔪²` and `Ω_{k/𝔽_p} ⊗_k K → Ω_{A/𝔽_p} ⊗_A K`. It also shows that lifts to `A` of
elements of the residue field whose differentials form a basis define a flat map from the
corresponding localized polynomial ring, with regular closed fibre.

## Main results

* `geometricallyRegular_tfae`: the four characterizations of geometric regularity.
* `isLocalRing_tensorProduct_of_isPurelyInseparable`: the base change of a local ring along a
  purely inseparable field extension is local.

## References

* [Stacks Project, Tag 07E5](https://stacks.math.columbia.edu/tag/07E5)
* [Stacks Project, Tag 07E6](https://stacks.math.columbia.edu/tag/07E6)
* [G. Faltings, *Ein einfacher Beweis, dass geometrische Regularität formale Glattheit
  impliziert*][Faltings-einfacher]
-/

/-! ### Characterizations of geometric regularity -/

section

set_option maxRecDepth 4096

open scoped TensorProduct
open Algebra KaehlerDifferential TensorProduct

universe u v w

private lemma isRegularLocalRing_of_first_root_baseChange
    (p : ℕ) [Fact p.Prime] (k : Type u) (A : Type v)
    [Field k] [CharP k p] [CommRing A] [Algebra k A] [IsLocalRing A]
    [Algebra k (PerfectClosure k p)]
    (h : ∀ (L : IntermediateField k (PerfectClosure k p)),
      FiniteDimensional k L →
      (∀ x : L, (x : PerfectClosure k p) ^ p ∈
        Set.range (algebraMap k (PerfectClosure k p))) →
      IsRegularRing (A ⊗[k] L)) : IsRegularLocalRing A := by
  have : IsRegularRing (A ⊗[k] (⊥ : IntermediateField k (PerfectClosure k p))) :=
    h ⊥ inferInstance fun x ↦ by
      obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp x.2
      exact ⟨a ^ p, by rw [map_pow, ha]⟩
  have : IsRegularRing A := IsRegularRing.of_ringEquiv
    ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := k) (A₁ := A))
      (IntermediateField.botEquiv k (PerfectClosure k p))).trans
      (Algebra.TensorProduct.rid k k A)).toRingEquiv
  exact IsRegularLocalRing.of_isRegularRing_of_isLocalRing A

private lemma injective_iff_of_exact_commutative_square
    {R U V U' V' W : Type*} [Ring R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup U'] [Module R U'] [AddCommGroup V'] [Module R V']
    [AddCommMonoid W] [Module R W]
    (i : U →ₗ[R] V) (j : U' →ₗ[R] V') (q : V →ₗ[R] W)
    (q' : V' →ₗ[R] W) (f : U →ₗ[R] U') (g : V →ₗ[R] V')
    (hi : Function.Injective i) (hj : Function.Injective j)
    (he : Function.Exact i q)
    (hs : g.comp i = j.comp f) (ht : q'.comp g = q) :
    Function.Injective f ↔ Function.Injective g := by
  constructor
  · intro hf
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx ↦ ?_)
    have hqx : q x = 0 := by
      rw [← ht, LinearMap.comp_apply, hx, map_zero]
    obtain ⟨u, rfl⟩ := (he x).mp hqx
    have hfu : f u = 0 := hj (by
      rw [← LinearMap.comp_apply, ← hs, LinearMap.comp_apply, hx, map_zero])
    rw [(map_eq_zero_iff f hf).mp hfu, map_zero]
  · exact fun hg x y hxy ↦ hi (hg ((DFunLike.congr_fun hs x).trans
      ((congrArg j hxy).trans (DFunLike.congr_fun hs y).symm)))

section Naturality
variable (R S A T : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing T]
  [Algebra R S] [Algebra R A] [Algebra R T] [Algebra S A] [Algebra S T] [Algebra A T]
  [IsScalarTower R S A] [IsScalarTower R S T] [IsScalarTower R A T]
  [IsScalarTower S A T]

set_option backward.isDefEq.respectTransparency false in
private lemma h1Cotangent_delta_naturality (x : H1Cotangent S T) :
    H1Cotangent.δ R A T (H1Cotangent.map S A T T x) =
      ((mapBaseChange R S A).baseChange T)
        ((AlgebraTensorModule.cancelBaseChange S A T T Ω[S⁄R]).symm
          (H1Cotangent.δ R S T x)) := by
  let P := Generators.self S T
  let Q := Generators.self A T
  let f : Generators.Hom P Q := Generators.defaultHom P Q
  have hf : ∀ z : MvPolynomial T S,
      f.toAlgHom z = MvPolynomial.map (algebraMap S A) z := by
    intro z
    have he : f.toAlgHom.toRingHom = MvPolynomial.map (algebraMap S A) := by
      ext i <;> simp [f, P, Q, Generators.defaultHom, Generators.self,
        Generators.σ]
    exact DFunLike.congr_fun he z
  let g := ((mapBaseChange R S A).baseChange T).comp
    (AlgebraTensorModule.cancelBaseChange S A T T Ω[S⁄R]).symm.toLinearMap
  have haux : ∀ z : MvPolynomial T S,
      Generators.H1Cotangent.δAux R Q (f.toAlgHom z) =
        g (Generators.H1Cotangent.δAux R P z) := by
    intro z
    rw [hf]
    induction z using MvPolynomial.induction_on' with
    | monomial n s =>
      simp [MvPolynomial.map_monomial, Generators.H1Cotangent.δAux_monomial,
        g, P, Q]
    | add z w hz hw => simp only [RingHom.map_add, LinearMap.map_add, hz, hw]
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, rfl⟩ := Extension.Cotangent.mk_surjective x
  change Generators.H1Cotangent.δ Q (Generators.self R A)
    (Extension.H1Cotangent.map f.toExtensionHom ⟨Extension.Cotangent.mk y, hx⟩) =
      g (Generators.H1Cotangent.δ P (Generators.self R S) ⟨Extension.Cotangent.mk y, hx⟩)
  change Generators.H1Cotangent.δ Q (Generators.self R A) ⟨_, _⟩ = _
  simp only [LinearMap.domRestrict_apply, Extension.Cotangent.map_mk,
    Generators.H1Cotangent.δ_eq_δAux]
  exact haux y.val

private lemma h1Cotangent_delta_injective [Subsingleton (H1Cotangent R T)] :
    Function.Injective (H1Cotangent.δ R S T) := by
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx ↦ ?_)
  obtain ⟨z, rfl⟩ := (H1Cotangent.exact_map_δ R S T x).mp hx
  rw [Subsingleton.elim z 0, map_zero]

private lemma h1Cotangent_map_injective_iff_baseChange_mapBaseChange
    [Subsingleton (H1Cotangent R T)] :
    Function.Injective (H1Cotangent.map S A T T) ↔
      Function.Injective ((mapBaseChange R S A).baseChange T) := by
  let e := AlgebraTensorModule.cancelBaseChange S A T T Ω[S⁄R]
  let g := ((mapBaseChange R S A).baseChange T).comp e.symm.toLinearMap
  have h := injective_iff_of_exact_commutative_square
    (H1Cotangent.δ R S T) (H1Cotangent.δ R A T)
    (mapBaseChange R S T) (mapBaseChange R A T)
    (H1Cotangent.map S A T T) g
    (h1Cotangent_delta_injective R S T) (h1Cotangent_delta_injective R A T)
    (H1Cotangent.exact_δ_mapBaseChange R S T)
    (by ext x; exact (h1Cotangent_delta_naturality R S A T x).symm)
    (by
      ext x
      simp [g, e, ← IsScalarTower.algebraMap_apply S A T])
  refine h.trans ⟨?_, fun hf ↦ hf.comp e.symm.injective⟩
  intro hg x y hxy
  obtain ⟨x, rfl⟩ := e.symm.surjective x
  obtain ⟨y, rfl⟩ := e.symm.surjective y
  exact congrArg e.symm (hg hxy)

end Naturality

private lemma subsingleton_h1Cotangent_of_perfectField
    (R T : Type*) [Field R] [PerfectField R] [Field T] [Algebra R T] :
    Subsingleton (H1Cotangent R T) := by
  have hsep : Algebra.IsSeparableExtension R T :=
    ⟨fun L _ ↦ by
      obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField R L
      exact ⟨⟨s, hs, hsep⟩⟩⟩
  exact
    ((Algebra.isSeparableExtension_of_charZero_and_tfae R T).2.out 1 5).mp hsep

private lemma h1Cotangent_map_injective_iff_of_perfectField
    (R S A T : Type*) [Field R] [PerfectField R] [CommRing S] [CommRing A] [Field T]
    [Algebra R S] [Algebra R A] [Algebra R T] [Algebra S A] [Algebra S T] [Algebra A T]
    [IsScalarTower R S A] [IsScalarTower R S T] [IsScalarTower R A T]
    [IsScalarTower S A T] :
    Function.Injective (H1Cotangent.map S A T T) ↔
      Function.Injective ((mapBaseChange R S A).baseChange T) := by
  have := subsingleton_h1Cotangent_of_perfectField R T
  exact h1Cotangent_map_injective_iff_baseChange_mapBaseChange R S A T

/-- An integral extension of a local ring whose induced map on spectra is injective is local. -/
lemma isLocalRing_of_isIntegral_of_injective_comap
    (R S : Type*) [CommRing R] [CommRing S] [IsLocalRing R] [Nontrivial S]
    [Algebra R S] [Algebra.IsIntegral R S]
    (hinj : Function.Injective (PrimeSpectrum.comap (algebraMap R S))) : IsLocalRing S := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (α := S)
  have : m.IsMaximal := hm
  apply IsLocalRing.of_unique_max_ideal
  refine ⟨m, hm, fun q hq ↦ ?_⟩
  have : q.IsMaximal := hq
  refine congrArg PrimeSpectrum.asIdeal
    (hinj (a₁ := ⟨q, inferInstance⟩) (a₂ := ⟨m, inferInstance⟩) (PrimeSpectrum.ext ?_))
  exact (IsLocalRing.isMaximal_iff R).mp
    (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) q) |>.trans
    ((IsLocalRing.isMaximal_iff R).mp
      (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) m)).symm

/-- The base change `A ⊗[k] L` of a local ring `A` along a purely inseparable field extension
`L / k` is local. -/
lemma isLocalRing_tensorProduct_of_isPurelyInseparable
    (k A L : Type*) [Field k] [CommRing A] [IsLocalRing A] [Field L]
    [Algebra k A] [Algebra k L] [IsPurelyInseparable k L] :
    IsLocalRing (A ⊗[k] L) :=
  isLocalRing_of_isIntegral_of_injective_comap A _
    (PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable k L A).injective

private lemma ringKrullDim_tensorProduct_of_isPurelyInseparable
    (k A L : Type*) [Field k] [CommRing A] [Field L]
    [Algebra k A] [Algebra k L] [IsPurelyInseparable k L] :
    ringKrullDim (A ⊗[k] L) = ringKrullDim A := by
  simpa only [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] using
    IsHomeomorph.topologicalKrullDim_eq _
      (PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable k L A)

private lemma finrank_comap_le
    {F V W : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (p : Submodule F W)
    [FiniteDimensional F p] [FiniteDimensional F f.ker] :
    Module.finrank F (p.comap f) ≤ Module.finrank F p + Module.finrank F f.ker := by
  have h := f.lift_rank_comap_le p
  simpa only [← Module.finrank_eq_rank, Cardinal.lift_natCast, ← Nat.cast_add,
    Nat.cast_le] using h

private lemma finrank_le_of_exact_of_injective
    {F C V C' V' W X X' : Type*} [DivisionRing F]
    [AddCommGroup C] [Module F C] [AddCommGroup V] [Module F V]
    [AddCommGroup C'] [Module F C'] [AddCommGroup V'] [Module F V']
    [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]
    [AddCommGroup X'] [Module F X']
    [FiniteDimensional F C']
    [FiniteDimensional F V] [FiniteDimensional F V']
    (i : C →ₗ[F] V) (d : V →ₗ[F] W) (q : W →ₗ[F] X)
    (i' : C' →ₗ[F] V') (d' : V' →ₗ[F] W) (q' : W →ₗ[F] X')
    (α : X →ₗ[F] X') [FiniteDimensional F α.ker]
    (hi : Function.Injective i) (hid : Function.Exact i d) (hdq : Function.Exact d q)
    (hid' : Function.Exact i' d') (hdq' : Function.Exact d' q')
    (hs : q' = α.comp q)
    (hnum : Module.finrank F C' + Module.finrank F α.ker ≤ Module.finrank F C) :
    Module.finrank F V' ≤ Module.finrank F V := by
  have : FiniteDimensional F C := FiniteDimensional.of_injective i hi
  have : FiniteDimensional F q.ker := by
    rw [hdq.linearMap_ker_eq]
    infer_instance
  have hq : Module.finrank F q'.ker ≤ Module.finrank F α.ker + Module.finrank F q.ker := by
    rw [hs, LinearMap.ker_comp]
    exact finrank_comap_le q α.ker
  have hd := d.finrank_range_add_finrank_ker
  have hd' := d'.finrank_range_add_finrank_ker
  rw [← hdq.linearMap_ker_eq, hid.linearMap_ker_eq] at hd
  rw [← hdq'.linearMap_ker_eq, hid'.linearMap_ker_eq] at hd'
  have hi' := LinearMap.finrank_range_le i'
  have hiRank := LinearMap.finrank_range_of_inj hi
  omega

private lemma finrank_add_finrank_ker_le_of_index
    {F C C' X X' : Type*} [DivisionRing F]
    [AddCommGroup C] [Module F C] [AddCommGroup C'] [Module F C']
    [AddCommGroup X] [Module F X] [AddCommGroup X'] [Module F X']
    [FiniteDimensional F C] (β : C →ₗ[F] C') (α : X →ₗ[F] X')
    [FiniteDimensional F (C' ⧸ β.range)]
    (h : (Module.finrank F α.ker : ℤ) - Module.finrank F β.ker +
      Module.finrank F (C' ⧸ β.range) ≤ 0) :
    Module.finrank F C' + Module.finrank F α.ker ≤ Module.finrank F C := by
  have : FiniteDimensional F C' := Module.Finite.of_submodule_quotient β.range
  have hβ := β.finrank_range_add_finrank_ker
  have hquot := Submodule.finrank_quotient_add_finrank β.range
  omega

private lemma geometricallyRegular_of_spanFinrank_tensorProduct_le
    (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A]
    [IsRegularLocalRing A]
    (h : ∀ (L : Type u) [Field L] [Algebra k L] [Module.Finite k L]
      [IsPurelyInseparable k L],
      letI := isLocalRing_tensorProduct_of_isPurelyInseparable k A L
      (IsLocalRing.maximalIdeal (A ⊗[k] L)).spanFinrank ≤
        (IsLocalRing.maximalIdeal A).spanFinrank) : Algebra.IsGeometricallyRegular k A := by
  constructor
  apply (Algebra.forall_isRegularRing_tensorProduct_essFiniteType_iff_finite_isPurelyInseparable
    k A).mpr
  intro L _ _ _ _
  have : IsLocalRing (A ⊗[k] L) := isLocalRing_tensorProduct_of_isPurelyInseparable k A L
  have : IsNoetherianRing (A ⊗[k] L) :=
    isNoetherian_of_tower A (S := A ⊗[k] L) (M := A ⊗[k] L) inferInstance
  have : IsRegularLocalRing (A ⊗[k] L) := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [ringKrullDim_tensorProduct_of_isPurelyInseparable k A L,
      ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)]
    exact_mod_cast h L
  have hiff : IsRegularLocalRing (A ⊗[k] L) ↔ IsRegularRing (A ⊗[k] L) :=
    (IsLocalRing.isRegularRing_tfae (R := A ⊗[k] L)).out 1 3
  have : IsRegularRing (A ⊗[k] L) := hiff.mp inferInstance
  exact IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm k A L).toRingEquiv

private noncomputable def h1CotangentResidueFieldEquiv
    (A : Type*) [CommRing A] [IsLocalRing A] :
    Algebra.H1Cotangent A (IsLocalRing.ResidueField A) ≃ₗ[IsLocalRing.ResidueField A]
      IsLocalRing.CotangentSpace A :=
  ((h1Cotangent_equiv_cotangent_of_surjective A (IsLocalRing.ResidueField A)
    IsLocalRing.residue_surjective).trans
    (Ideal.Cotangent.equivOfEq _ _ (IsLocalRing.ker_residue (R := A)))).extendScalarsOfSurjective
      IsLocalRing.residue_surjective

open IsLocalRing in
/-- The first cotangent homology `H₁(L_{κ/A})` of the residue field `κ` of a Noetherian local
ring `A` is finite-dimensional over `κ`. -/
lemma finite_h1Cotangent_residueField
    (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    Module.Finite (ResidueField A) (Algebra.H1Cotangent A (ResidueField A)) :=
  Module.Finite.equiv (h1CotangentResidueFieldEquiv A).symm

open IsLocalRing in
private lemma finrank_h1Cotangent_residueField
    (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    Module.finrank (ResidueField A) (Algebra.H1Cotangent A (ResidueField A)) =
      (maximalIdeal A).spanFinrank :=
  (h1CotangentResidueFieldEquiv A).finrank_eq.trans
    (spanFinrank_maximalIdeal_eq_finrank_cotangentSpace A).symm

open IsLocalRing in
private lemma spanFinrank_tensorProduct_le_of_injective_h1Cotangent_map
    (k A L : Type*) [Field k] [CommRing A] [Algebra k A]
    [IsNoetherianRing A] [IsLocalRing A] [Field L] [Algebra k L]
    [Module.Finite k L] [IsPurelyInseparable k L]
    (hinj : Function.Injective (H1Cotangent.map k A (ResidueField A) (ResidueField A))) :
    letI := isLocalRing_tensorProduct_of_isPurelyInseparable k A L
    (maximalIdeal (A ⊗[k] L)).spanFinrank ≤ (maximalIdeal A).spanFinrank := by
  let B := A ⊗[k] L
  have : IsLocalRing B := isLocalRing_tensorProduct_of_isPurelyInseparable k A L
  have : IsNoetherianRing B := isNoetherian_of_tower A (S := B) (M := B) inferInstance
  have : IsLocalHom (algebraMap A B) := DCAG.LocalHom.isLocalHom_of_isIntegral A B
  let K := ResidueField A
  let T := ResidueField B
  let : Algebra L B := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower k L B := inferInstance
  have : Algebra.IsPushout k L A B := Algebra.IsPushout.symm inferInstance
  let i := (H1Cotangent.map k A K K).baseChange T
  let d := (H1Cotangent.δ k A K).baseChange T
  let q := (mapBaseChange k A K).baseChange T
  let i' := H1Cotangent.map L B T T
  let d' := H1Cotangent.δ L B T
  let q' := mapBaseChange L B T
  let e : (T ⊗[K] (K ⊗[A] Ω[A⁄k])) ≃ₗ[T] (T ⊗[B] Ω[B⁄L]) :=
    (AlgebraTensorModule.cancelBaseChange A K T T Ω[A⁄k]).trans
      ((AlgebraTensorModule.cancelBaseChange A B T T Ω[A⁄k]).symm.trans
        ((tensorKaehlerEquiv k L A B).baseChange B T _ _))
  let α := (KaehlerDifferential.map k L K T).liftBaseChange T
  let β := (H1Cotangent.map k L K T).liftBaseChange T
  have hi : Function.Injective i :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := T) _ hinj
  have hid : Function.Exact i d := Module.Flat.lTensor_exact T
    (H1Cotangent.exact_map_δ k A K)
  have hdq : Function.Exact d q := Module.Flat.lTensor_exact T
    (H1Cotangent.exact_δ_mapBaseChange k A K)
  have hid' : Function.Exact i' (e.symm.toLinearMap.comp d') :=
    (H1Cotangent.exact_map_δ L B T).comp_injective e.symm e.symm.injective (map_zero _)
  have hdq' : Function.Exact (e.symm.toLinearMap.comp d') (q'.comp e.toLinearMap) :=
    (e.symm.conj_exact_iff_exact d' q').mpr (H1Cotangent.exact_δ_mapBaseChange L B T)
  have hs : q'.comp e.toLinearMap = α.comp q := by
    ext a
    simp [q', q, e, α, ← IsScalarTower.algebraMap_apply A K T,
      ← IsScalarTower.algebraMap_apply A B T]
  have hsurj : Function.Surjective α := by
    have h := (mapBaseChange_surjective L B T residue_surjective).comp e.surjective
    change Function.Surjective (q'.comp e.toLinearMap) at h
    rw [hs] at h
    exact Function.Surjective.of_comp h
  obtain ⟨hα, _, _, hβ, hnum⟩ :=
    finrank_ker_sub_finrank_coker_kaehlerDifferential_map_sub_h1Cotangent_map k K L T
  have : FiniteDimensional T α.ker := hα
  have : FiniteDimensional T (H1Cotangent L T ⧸ β.range) := hβ
  have : FiniteDimensional K (H1Cotangent A K) := finite_h1Cotangent_residueField A
  have : FiniteDimensional K (H1Cotangent k K) := FiniteDimensional.of_injective _ hinj
  have : FiniteDimensional T (H1Cotangent B T) := finite_h1Cotangent_residueField B
  have : FiniteDimensional T (H1Cotangent L T) := Module.Finite.of_submodule_quotient β.range
  have hn : Module.finrank T (H1Cotangent L T) + Module.finrank T α.ker ≤
      Module.finrank T (T ⊗[K] H1Cotangent k K) := by
    apply finrank_add_finrank_ker_le_of_index β α
    have hr : α.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
    change (Module.finrank T α.ker : ℤ) - Module.finrank T (Ω[T⁄L] ⧸ α.range) -
      Module.finrank T β.ker + Module.finrank T (H1Cotangent L T ⧸ β.range) = _ at hnum
    rw [hr] at hnum
    simpa only [Module.finrank_eq_zero_of_subsingleton, sub_zero,
      trdeg_eq_zero, map_zero, Nat.cast_zero] using hnum.le
  have h := finrank_le_of_exact_of_injective i d q i' (e.symm.toLinearMap.comp d')
    (q'.comp e.toLinearMap) α hi hid hdq hid' hdq' hs hn
  rw [Module.finrank_baseChange] at h
  change Module.finrank (ResidueField B) (H1Cotangent B (ResidueField B)) ≤
    Module.finrank (ResidueField A) (H1Cotangent A (ResidueField A)) at h
  simpa only [finrank_h1Cotangent_residueField] using h

private lemma index_eq_of_surjective_square
    {F V V' W W' : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F W']
    (q : V →ₗ[F] W) (q' : V' →ₗ[F] W') (β : V →ₗ[F] V') (γ : W →ₗ[F] W')
    (hq : Function.Surjective q) (hq' : Function.Surjective q')
    (hcomm : q'.comp β = γ.comp q)
    [FiniteDimensional F q.ker] [FiniteDimensional F q'.ker]
    [FiniteDimensional F β.ker] [FiniteDimensional F (V' ⧸ β.range)]
    [FiniteDimensional F γ.ker] [FiniteDimensional F (W' ⧸ γ.range)] :
    β.index = γ.index + Module.finrank F q.ker - Module.finrank F q'.ker := by
  have : FiniteDimensional F (W ⧸ q.range) := by
    rw [LinearMap.range_eq_top.mpr hq]; infer_instance
  have : FiniteDimensional F (W' ⧸ q'.range) := by
    rw [LinearMap.range_eq_top.mpr hq']; infer_instance
  have h := congrArg LinearMap.index hcomm
  rw [LinearMap.index_comp, LinearMap.index_comp,
    LinearMap.index_of_surjective hq, LinearMap.index_of_surjective hq'] at h
  omega

private lemma finiteDimensional_ker_of_surjective_square
    {F V V' W W' : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F W']
    (q : V →ₗ[F] W) (q' : V' →ₗ[F] W') (β : V →ₗ[F] V') (γ : W →ₗ[F] W')
    (hcomm : q'.comp β = γ.comp q)
    [FiniteDimensional F q.ker] [FiniteDimensional F γ.ker] :
    FiniteDimensional F β.ker := by
  have : FiniteDimensional F (γ.comp q).ker := by
    rw [LinearMap.ker_comp]; infer_instance
  exact Submodule.finiteDimensional_of_le (show β.ker ≤ (γ.comp q).ker by
    rw [← hcomm]; exact LinearMap.ker_le_ker_comp β q')

private lemma lTensor_exact_of_flat_cokernel
    {R M N P Q : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.Flat R Q]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (h : P →ₗ[R] Q)
    (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (hh : Function.Surjective h) (T : Type*) [AddCommGroup T] [Module R T] :
    Function.Exact (f.lTensor T) (g.lTensor T) := by
  have hsub : Function.Exact g.range.subtype h := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
    exact hgh.linearMap_ker_eq
  have hj : Function.Injective (g.range.subtype.lTensor T) :=
    LinearMap.lTensor_injective_of_exact_of_flat h hh g.range.subtype
      g.range.injective_subtype hsub T
  have hfg' : Function.Exact f g.rangeRestrict := by
    intro x
    rw [Subtype.ext_iff]
    exact hfg x
  have hg : g = g.range.subtype.comp g.rangeRestrict := rfl
  rw [hg, LinearMap.lTensor_comp]
  exact (lTensor_exact T hfg' g.surjective_rangeRestrict).comp_injective _ hj (map_zero _)

set_option backward.isDefEq.respectTransparency false in
private lemma h1Cotangent_delta_naturality_square
    (R S A T B : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing T] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra R T] [Algebra R B]
    [Algebra S A] [Algebra S T] [Algebra S B] [Algebra A B] [Algebra T B]
    [IsScalarTower R S A] [IsScalarTower R S T] [IsScalarTower R S B]
    [IsScalarTower R A B] [IsScalarTower R T B] [IsScalarTower S A B] [IsScalarTower S T B]
    (x : H1Cotangent S T) :
    H1Cotangent.δ R A B (H1Cotangent.map S A T B x) =
      ((mapBaseChange R S A).baseChange B)
        ((AlgebraTensorModule.cancelBaseChange S A B B Ω[S⁄R]).symm
          (TensorProduct.map (IsScalarTower.toAlgHom S T B).toLinearMap LinearMap.id
            (H1Cotangent.δ R S T x))) := by
  let P := Generators.self S T
  let Q := Generators.self A B
  let f : Generators.Hom P Q := Generators.defaultHom P Q
  have hf : ∀ z : MvPolynomial T S,
      f.toAlgHom z = MvPolynomial.map (algebraMap S A)
        (MvPolynomial.rename (algebraMap T B) z) := by
    intro z
    have he : f.toAlgHom.toRingHom = (MvPolynomial.map (algebraMap S A)).comp
        (MvPolynomial.rename (algebraMap T B)).toRingHom := by
      ext i <;> simp [f, P, Q, Generators.defaultHom, Generators.self, Generators.σ]
    exact DFunLike.congr_fun he z
  let g := (((mapBaseChange R S A).baseChange B).comp
    (AlgebraTensorModule.cancelBaseChange S A B B Ω[S⁄R]).symm.toLinearMap).restrictScalars S
  let t := TensorProduct.map (IsScalarTower.toAlgHom S T B).toLinearMap
    (LinearMap.id : Ω[S⁄R] →ₗ[S] Ω[S⁄R])
  have haux : ∀ z : MvPolynomial T S,
      Generators.H1Cotangent.δAux R Q (f.toAlgHom z) =
        g (t (Generators.H1Cotangent.δAux R P z)) := by
    intro z
    rw [hf]
    induction z using MvPolynomial.induction_on' with
    | monomial n s =>
      simp only [MvPolynomial.rename_monomial, MvPolynomial.map_monomial,
        Generators.H1Cotangent.δAux_monomial, Generators.self_val, id_eq,
        LinearMap.restrictScalars_comp, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        IsScalarTower.coe_toAlgHom', LinearMap.id_coe, LinearMap.coe_comp,
        LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, Function.comp_apply,
        AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearMap.baseChange_tmul,
        mapBaseChange_tmul, map_D, one_smul, Q, g, t, P]
      congr 1
      rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      simp [Finsupp.prod, map_prod, map_pow]
    | add z w hz hw =>
      rw [map_add (MvPolynomial.rename (R := S) ⇑(algebraMap T B)) z w]
      simp only [RingHom.map_add, LinearMap.map_add, hz, hw]
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, rfl⟩ := Extension.Cotangent.mk_surjective x
  change Generators.H1Cotangent.δ Q (Generators.self R A)
    (Extension.H1Cotangent.map f.toExtensionHom ⟨Extension.Cotangent.mk y, hx⟩) =
      g (t (Generators.H1Cotangent.δ P (Generators.self R S) ⟨Extension.Cotangent.mk y, hx⟩))
  change Generators.H1Cotangent.δ Q (Generators.self R A) ⟨_, _⟩ = _
  simp only [LinearMap.domRestrict_apply, Extension.Cotangent.map_mk,
    Generators.H1Cotangent.δ_eq_δAux]
  exact haux y.val

private lemma isBaseChange_h1Cotangent_tensorProduct
    (k L A : Type*) [CommRing k] [CommRing L] [CommRing A] [Algebra k L] [Algebra k A]
    [Module.Flat k A] :
    letI : Algebra L (A ⊗[k] L) := Algebra.TensorProduct.rightAlgebra
    IsBaseChange (A ⊗[k] L) (H1Cotangent.map k A L (A ⊗[k] L)) := by
  let : Algebra L (A ⊗[k] L) := Algebra.TensorProduct.rightAlgebra
  apply DCAG.Cotangent.H1BaseChange.isBaseChange_of_isBaseChange_of_isPushout
    (R := k) (R' := A)
  exact IsBaseChange.of_equiv (Algebra.tensorH1CotangentOfFlat k L A)
    (by intro x; simp [Algebra.tensorH1CotangentOfFlat_tmul])

private lemma finiteDimensional_coker_of_exact
    {F M N P : Type*} [DivisionRing F]
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [AddCommGroup P] [Module F P] [FiniteDimensional F P]
    (f : M →ₗ[F] N) (g : N →ₗ[F] P) (he : Function.Exact f g) :
    FiniteDimensional F (N ⧸ f.range) := by
  rw [← he.linearMap_ker_eq]
  exact FiniteDimensional.of_injective g.quotKerEquivRange.toLinearMap
    g.quotKerEquivRange.injective

private lemma finrank_coker_of_exact_of_surjective
    {F M N P : Type*} [DivisionRing F]
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [AddCommGroup P] [Module F P]
    (f : M →ₗ[F] N) (g : N →ₗ[F] P) (he : Function.Exact f g)
    (hg : Function.Surjective g) :
    Module.finrank F (N ⧸ f.range) = Module.finrank F P := by
  rw [← he.linearMap_ker_eq]
  exact (g.quotKerEquivOfSurjective hg).finrank_eq

private lemma injective_of_exact_of_finrank_eq
    {F M N P : Type*} [DivisionRing F]
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [AddCommGroup P] [Module F P] [FiniteDimensional F M]
    (f : M →ₗ[F] N) (g : N →ₗ[F] P) (he : Function.Exact f g)
    (hd : Module.finrank F g.ker = Module.finrank F M) : Function.Injective f := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  have h := f.finrank_range_add_finrank_ker
  rw [he.linearMap_ker_eq] at hd
  omega

open IsLocalRing in
private lemma injective_delta_baseChange_of_regular_tensorProduct
    (R k A L : Type*) [Field R] [PerfectField R] [Field k] [CommRing A] [Field L]
    [Algebra R k] [Algebra R A] [Algebra k A] [IsScalarTower R k A]
    [Algebra k L] [Module.Finite k L] [IsPurelyInseparable k L]
    [IsRegularLocalRing A] [IsRegularRing (A ⊗[k] L)] :
    letI := isLocalRing_tensorProduct_of_isPurelyInseparable k A L
    Function.Injective ((H1Cotangent.δ R A (A ⊗[k] L)).baseChange (ResidueField (A ⊗[k] L))) := by
  let B := A ⊗[k] L
  have : IsLocalRing B := isLocalRing_tensorProduct_of_isPurelyInseparable k A L
  have : IsRegularLocalRing B := IsRegularLocalRing.of_isRegularRing_of_isLocalRing B
  have : IsLocalHom (algebraMap A B) := DCAG.LocalHom.isLocalHom_of_isIntegral A B
  let K := ResidueField A
  let T := ResidueField B
  let : Algebra L B := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower k L B := inferInstance
  have : Subsingleton (H1Cotangent R K) := subsingleton_h1Cotangent_of_perfectField R K
  have : Subsingleton (H1Cotangent R T) := subsingleton_h1Cotangent_of_perfectField R T
  have : FiniteDimensional K (H1Cotangent A K) := finite_h1Cotangent_residueField A
  have : FiniteDimensional T (H1Cotangent B T) := finite_h1Cotangent_residueField B
  obtain ⟨hΩ, hH, hdim⟩ := trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent k L
  have : FiniteDimensional L Ω[L⁄k] := hΩ
  have : FiniteDimensional L (H1Cotangent k L) := hH
  let eΩ := tensorKaehlerEquiv k A L B
  have : Module.Finite B Ω[B⁄A] := Module.Finite.equiv eΩ
  have : Module.Flat B Ω[B⁄A] := Module.Flat.of_linearEquiv eΩ.symm
  let eH := (isBaseChange_h1Cotangent_tensorProduct k L A).equiv
  have : Module.Finite B (H1Cotangent A B) := Module.Finite.equiv eH
  let d := (H1Cotangent.δ R A B).baseChange T
  let β := (mapBaseChange R A B).baseChange T
  let r := (KaehlerDifferential.map R A B B).baseChange T
  have hdr : Function.Exact d β := lTensor_exact_of_flat_cokernel
    (H1Cotangent.δ R A B) (mapBaseChange R A B) (KaehlerDifferential.map R A B B)
    (H1Cotangent.exact_δ_mapBaseChange R A B) (exact_mapBaseChange_map R A B)
    (KaehlerDifferential.map_surjective R A B) T
  have hβr : Function.Exact β r := lTensor_exact T (exact_mapBaseChange_map R A B)
    (KaehlerDifferential.map_surjective R A B)
  have hr : Function.Surjective r :=
    LinearMap.lTensor_surjective T (KaehlerDifferential.map_surjective R A B)
  have : FiniteDimensional T (T ⊗[B] Ω[B⁄R] ⧸ β.range) :=
    finiteDimensional_coker_of_exact β r hβr
  let e : (T ⊗[K] (K ⊗[A] Ω[A⁄R])) ≃ₗ[T] (T ⊗[B] (B ⊗[A] Ω[A⁄R])) :=
    (AlgebraTensorModule.cancelBaseChange A K T T Ω[A⁄R]).trans
      (AlgebraTensorModule.cancelBaseChange A B T T Ω[A⁄R]).symm
  let q := ((mapBaseChange R A K).baseChange T).comp e.symm.toLinearMap
  let q' := mapBaseChange R B T
  let i := e.toLinearMap.comp ((H1Cotangent.δ R A K).baseChange T)
  let i' := H1Cotangent.δ R B T
  let γ := (KaehlerDifferential.map R R K T).liftBaseChange T
  have hi : Function.Injective i := e.injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := T) _
      (h1Cotangent_delta_injective R A K))
  have hi' : Function.Injective i' := h1Cotangent_delta_injective R B T
  have hiq : Function.Exact i q :=
    (e.conj_exact_iff_exact _ _).mpr
      (Module.Flat.lTensor_exact T (H1Cotangent.exact_δ_mapBaseChange R A K))
  have hiq' : Function.Exact i' q' := H1Cotangent.exact_δ_mapBaseChange R B T
  have hq : Function.Surjective q :=
    (LinearMap.lTensor_surjective T
      (mapBaseChange_surjective R A K residue_surjective)).comp e.symm.surjective
  have hq' : Function.Surjective q' := mapBaseChange_surjective R B T residue_surjective
  have hcomm : q'.comp β = γ.comp q := by
    ext a
    simp [q', β, γ, q, e, ← IsScalarTower.algebraMap_apply A B T,
      ← IsScalarTower.algebraMap_apply A K T]
  have : FiniteDimensional T q.ker := by rw [hiq.linearMap_ker_eq]; infer_instance
  have : FiniteDimensional T q'.ker := by rw [hiq'.linearMap_ker_eq]; infer_instance
  obtain ⟨hγ, hcγ, _, _, hindexγ⟩ :=
    finrank_ker_sub_finrank_coker_kaehlerDifferential_map_sub_h1Cotangent_map R K R T
  have : FiniteDimensional T γ.ker := hγ
  have : FiniteDimensional T (Ω[T⁄R] ⧸ γ.range) := hcγ
  have : FiniteDimensional T β.ker := finiteDimensional_ker_of_surjective_square q q' β γ hcomm
  have hγzero : γ.index = 0 := by
    simpa only [LinearMap.index_eq_finrank_sub, Module.finrank_eq_zero_of_subsingleton,
      trdeg_eq_zero, map_zero, Nat.cast_zero, sub_zero, add_zero] using hindexγ
  have hqrank : Module.finrank T q.ker = (maximalIdeal A).spanFinrank := by
    rw [hiq.linearMap_ker_eq, LinearMap.finrank_range_of_inj hi, Module.finrank_baseChange]
    exact finrank_h1Cotangent_residueField A
  have hqrank' : Module.finrank T q'.ker = (maximalIdeal B).spanFinrank := by
    rw [hiq'.linearMap_ker_eq, LinearMap.finrank_range_of_inj hi']
    exact finrank_h1Cotangent_residueField B
  have hsame : (maximalIdeal A).spanFinrank = (maximalIdeal B).spanFinrank := by
    have h := ringKrullDim_tensorProduct_of_isPurelyInseparable k A L
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := A),
      ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := B)] at h
    exact_mod_cast h.symm
  have hβzero : β.index = 0 := by
    rw [index_eq_of_surjective_square q q' β γ hq hq' hcomm, hγzero, hqrank, hqrank', hsame]
    omega
  apply injective_of_exact_of_finrank_eq d β hdr
  have hΩrank := (eΩ.baseChange B T _ _).finrank_eq
  have hHrank := (eH.baseChange B T _ _).finrank_eq
  rw [(AlgebraTensorModule.cancelBaseChange L B T T Ω[L⁄k]).finrank_eq,
    Module.finrank_baseChange] at hΩrank
  rw [(AlgebraTensorModule.cancelBaseChange L B T T (H1Cotangent k L)).finrank_eq,
    Module.finrank_baseChange] at hHrank
  rw [LinearMap.index_eq_finrank_sub, finrank_coker_of_exact_of_surjective β r hβr hr] at hβzero
  simp only [trdeg_eq_zero, map_zero, Nat.cast_zero] at hdim
  change Module.finrank L (H1Cotangent k L) = Module.finrank T (T ⊗[B] H1Cotangent A B) at hHrank
  omega

set_option maxHeartbeats 1000000 in
-- The `hcomm` square below elaborates a four-fold base-change composite, which exceeds the
-- default heartbeat budget.
set_option backward.isDefEq.respectTransparency false in
open IsLocalRing in
private lemma eq_zero_of_mapBaseChange_eq_zero_of_regular_tensorProduct
    (R k A L : Type*) [Field R] [PerfectField R] [Field k] [CommRing A] [Field L]
    [Algebra R k] [Algebra R A] [Algebra k A] [IsScalarTower R k A]
    [Algebra k L] [Algebra R L] [IsScalarTower R k L]
    [Module.Finite k L] [IsPurelyInseparable k L]
    [IsRegularLocalRing A] [IsRegularRing (A ⊗[k] L)] :
    letI := isLocalRing_tensorProduct_of_isPurelyInseparable k A L
    letI : Algebra L (A ⊗[k] L) := Algebra.TensorProduct.rightAlgebra
    let T := ResidueField (A ⊗[k] L)
    ∀ v : T ⊗[k] Ω[k⁄R],
      (mapBaseChange R k A).baseChange T
        ((AlgebraTensorModule.cancelBaseChange k A T T Ω[k⁄R]).symm v) = 0 →
      (mapBaseChange R k L).baseChange T
        ((AlgebraTensorModule.cancelBaseChange k L T T Ω[k⁄R]).symm v) = 0 → v = 0 := by
  have : IsLocalRing (A ⊗[k] L) := isLocalRing_tensorProduct_of_isPurelyInseparable k A L
  let B := A ⊗[k] L
  let : Algebra L B := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower k L B := inferInstance
  have : IsScalarTower R k B := IsScalarTower.to₁₂₄ R k A B
  have : IsScalarTower R L B := IsScalarTower.to₁₃₄ R k L B
  let T := ResidueField B
  let c := AlgebraTensorModule.cancelBaseChange k L T T Ω[k⁄R]
  let f := ((mapBaseChange R k A).baseChange T).comp
    (AlgebraTensorModule.cancelBaseChange k A T T Ω[k⁄R]).symm.toLinearMap
  let h := c.toLinearMap.comp ((H1Cotangent.δ R k L).baseChange T)
  let eH : B ⊗[L] H1Cotangent k L ≃ₗ[B] H1Cotangent A B :=
    (isBaseChange_h1Cotangent_tensorProduct k L A).equiv
  let e := (AlgebraTensorModule.cancelBaseChange L B T T (H1Cotangent k L)).symm.trans
    (eH.baseChange B T _ _)
  let d := (AlgebraTensorModule.cancelBaseChange A B T T Ω[A⁄R]).toLinearMap.comp
    ((H1Cotangent.δ R A B).baseChange T)
  have hd : Function.Injective d :=
    (AlgebraTensorModule.cancelBaseChange A B T T Ω[A⁄R]).injective.comp
      (injective_delta_baseChange_of_regular_tensorProduct R k A L)
  have heH (x : H1Cotangent k L) : eH (1 ⊗ₜ[L] x) = H1Cotangent.map k A L B x :=
    (isBaseChange_h1Cotangent_tensorProduct k L A).equiv_tmul 1 x |>.trans (one_smul _ _)
  have hcomm : d.comp e.toLinearMap = f.comp h := by
    ext x
    change d (e (1 ⊗ₜ[L] x)) = f (h (1 ⊗ₜ[L] x))
    simp only [d, e, f, h, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearEquiv.baseChange_tmul,
      LinearMap.baseChange_tmul]
    rw [heH, h1Cotangent_delta_naturality_square R k A L B]
    generalize H1Cotangent.δ R k L x = y
    induction y with
    | tmul a z => simp [c]
    | add x y hx hy => simpa [f, h, c, tmul_add] using congrArg₂ (· + ·) hx hy
  dsimp only
  intro v hv hw
  have hex : Function.Exact ((H1Cotangent.δ R k L).baseChange T)
      ((mapBaseChange R k L).baseChange T) :=
    Module.Flat.lTensor_exact T (H1Cotangent.exact_δ_mapBaseChange R k L)
  obtain ⟨x, hx⟩ := (hex (c.symm v)).mp hw
  have hh : h x = v := by dsimp [h]; rw [hx, c.apply_symm_apply]
  have he : e x = 0 := hd (by
    change d (e x) = d 0
    rw [map_zero]
    calc
      d (e x) = f (h x) := DFunLike.congr_fun hcomm x
      _ = 0 := by rw [hh]; exact hv)
  have hx0 : x = 0 := e.injective (he.trans (map_zero e).symm)
  rw [← hh, hx0, map_zero]

private lemma exists_finite_first_root_extension
    (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    [Algebra k (PerfectClosure k p)] (s : Finset k) :
    ∃ L : IntermediateField k (PerfectClosure k p), FiniteDimensional k L ∧
      (∀ x : L, (x : PerfectClosure k p) ^ p ∈ Set.range (algebraMap k (PerfectClosure k p))) ∧
      (∀ a ∈ s, ∃ b : L, b ^ p = algebraMap k L a) := by
  classical
  let E := PerfectClosure k p
  let b : k → E := fun a ↦ (frobeniusEquiv E p).symm (algebraMap k E a)
  have hb (a : k) : b a ^ p = algebraMap k E a :=
    (frobeniusEquiv E p).apply_symm_apply (algebraMap k E a)
  let U : IntermediateField k E :=
    { (algebraMap k E).fieldRange.comap (frobenius E p) with
      algebraMap_mem' := fun a ↦ ⟨a ^ p, by simp [frobenius_def]⟩ }
  let L := IntermediateField.adjoin k (b '' (s : Set k))
  have hle : L ≤ U := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, (hb a).symm⟩)
  have hfin : FiniteDimensional k L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨a, ha, rfl⟩
    exact IsIntegral.of_pow (Fact.out : p.Prime).pos (hb a ▸ isIntegral_algebraMap))
  refine ⟨L, hfin, fun x ↦ hle x.2, fun a ha ↦ ?_⟩
  exact ⟨⟨b a, IntermediateField.subset_adjoin k _ ⟨a, ha, rfl⟩⟩, Subtype.val_injective (hb a)⟩

private lemma isPurelyInseparable_of_first_root_extension
    (p : ℕ) [Fact p.Prime] (k E : Type*) [Field k] [CharP k p] [Field E] [Algebra k E]
    (L : IntermediateField k E)
    (h : ∀ x : L, (x : E) ^ p ∈ Set.range (algebraMap k E)) :
    IsPurelyInseparable k L := by
  apply (isPurelyInseparable_iff_pow_mem k p).mpr
  intro x
  obtain ⟨a, ha⟩ := h x
  refine ⟨1, a, ?_⟩
  apply Subtype.val_injective
  change algebraMap k E a = (x : E) ^ (p ^ 1)
  simpa only [pow_one] using ha

set_option maxHeartbeats 1500000 in
-- The proof builds a tower of tensor-product base changes over the residue field of `A ⊗[k] L`,
-- whose elaboration exceeds the default heartbeat budget.
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
open IsLocalRing in
private lemma injective_mapBaseChange_of_first_root_baseChange
    (p : ℕ) [Fact p.Prime] (k : Type u) (A : Type v)
    [Field k] [CharP k p] [CommRing A] [Algebra k A] [IsLocalRing A]
    [Algebra (ZMod p) k] [Algebra (ZMod p) A] [IsScalarTower (ZMod p) k A]
    [Algebra k (PerfectClosure k p)]
    (hreg : ∀ (L : IntermediateField k (PerfectClosure k p)),
      FiniteDimensional k L →
      (∀ x : L, (x : PerfectClosure k p) ^ p ∈ Set.range (algebraMap k (PerfectClosure k p))) →
      IsRegularRing (A ⊗[k] L)) :
    Function.Injective ((mapBaseChange (ZMod p) k A).baseChange (ResidueField A)) := by
  classical
  have : IsRegularLocalRing A := isRegularLocalRing_of_first_root_baseChange p k A hreg
  let R := ZMod p
  let K := ResidueField A
  let cA := AlgebraTensorModule.cancelBaseChange k A K K Ω[k⁄R]
  let f := ((mapBaseChange R k A).baseChange K).comp cA.symm.toLinearMap
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    have hspan : Submodule.span K (Set.range fun a : k ↦ (1 : K) ⊗ₜ[k] D R k a) = ⊤ := by
      simpa only [Submodule.baseChange_span, Submodule.baseChange_top, ← Set.range_comp,
        Function.comp_def, TensorProduct.mk_apply] using
        congrArg (Submodule.baseChange K) (span_range_derivation R k)
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (show u ∈ Submodule.span K (Set.range fun a : k ↦ (1 : K) ⊗ₜ[k] D R k a) by
        rw [hspan]; trivial)
    obtain ⟨L, hLfin, hLroot, hroots⟩ := exists_finite_first_root_extension p k c.support
    have : FiniteDimensional k L := hLfin
    have : IsPurelyInseparable k L := isPurelyInseparable_of_first_root_extension p k _ L hLroot
    have : IsRegularRing (A ⊗[k] L) := hreg L hLfin hLroot
    let B := A ⊗[k] L
    have : IsLocalRing B := isLocalRing_tensorProduct_of_isPurelyInseparable k A L
    have : IsLocalHom (algebraMap A B) := DCAG.LocalHom.isLocalHom_of_isIntegral A B
    let : Algebra L B := Algebra.TensorProduct.rightAlgebra
    let : Algebra R L := ((algebraMap k L).comp (algebraMap R k)).toAlgebra
    have : IsScalarTower R k L := IsScalarTower.of_algebraMap_eq' rfl
    have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
    let T := ResidueField B
    have : FaithfulSMul K T :=
      (faithfulSMul_iff_algebraMap_injective K T).mpr (algebraMap K T).injective
    let t : (K ⊗[k] Ω[k⁄R]) →ₗ[K] T ⊗[k] Ω[k⁄R] :=
      (AlgebraTensorModule.cancelBaseChange k K T T Ω[k⁄R]).toLinearMap.restrictScalars K ∘ₗ
        TensorProduct.mk K T (K ⊗[k] Ω[k⁄R]) 1
    have ht : Function.Injective t :=
      (AlgebraTensorModule.cancelBaseChange k K T T Ω[k⁄R]).injective.comp
        (Module.Flat.tensorProduct_mk_injective K (K ⊗[k] Ω[k⁄R]) T)
    let fT := ((mapBaseChange R k A).baseChange T).comp
      (AlgebraTensorModule.cancelBaseChange k A T T Ω[k⁄R]).symm.toLinearMap
    let gT := ((mapBaseChange R k L).baseChange T).comp
      (AlgebraTensorModule.cancelBaseChange k L T T Ω[k⁄R]).symm.toLinearMap
    have hv : fT (t u) = 0 := by
      have hcomm : ∀ x, fT (t x) =
          (AlgebraTensorModule.cancelBaseChange A K T T Ω[A⁄R]) (1 ⊗ₜ[K] f x) := by
        intro x
        induction x with
        | tmul a z => simp [t, fT, f, cA]
        | add x y hx hy => simpa [tmul_add] using congrArg₂ (· + ·) hx hy
      rw [hcomm, hu, tmul_zero, map_zero]
    have hw : gT (t u) = 0 := by
      rw [← hc]
      simp only [Finsupp.sum, smul_tmul', smul_eq_mul, mul_one, map_sum]
      apply Finset.sum_eq_zero
      intro a ha
      obtain ⟨b, hb⟩ := hroots a ha
      have hD : D R L (algebraMap k L a) = 0 := by
        rw [← hb, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul L, CharP.cast_eq_zero,
          zero_smul]
      simp [t, gT, hD]
    have hz : t u = 0 :=
      eq_zero_of_mapBaseChange_eq_zero_of_regular_tensorProduct R k A L (t u) hv hw
    exact ht (hz.trans (map_zero t).symm)
  intro x y hxy
  apply cA.injective
  apply hf
  simpa [f] using hxy

/-- Let `A` be a Noetherian local algebra over a field `k` of positive characteristic `p`.
The following are equivalent:

1. `A` is geometrically regular over `k`;
2. `A ⊗[k] k'` is regular for every finite intermediate field `k'` of `k¹ᵖ`;
3. `A` is regular and the canonical map from `H¹(L_(K/k))` to `𝔪/𝔪²` is injective;
4. `A` is regular and the canonical map from `Ω[k/ZMod p] ⊗[k] K` to
   `Ω[A/ZMod p] ⊗[A] K` is injective,

where `K` is the residue field of `A`. -/
@[stacks 07E5, ega "0 22.5.8" "b) ⇔ b'), char p"]
public theorem geometricallyRegular_tfae
    (p : ℕ) [Fact p.Prime] (k : Type u) (A : Type v)
    [Field k] [CharP k p] [CommRing A] [Algebra k A]
    [IsNoetherianRing A] [IsLocalRing A] :
    letI : Algebra (ZMod p) k := ZMod.algebra k p
    letI : Algebra (ZMod p) A :=
      ((algebraMap k A).comp (algebraMap (ZMod p) k)).toAlgebra
    letI : IsScalarTower (ZMod p) k A := IsScalarTower.of_algebraMap_eq' rfl
    letI : Algebra k (PerfectClosure k p) := (PerfectClosure.of k p).toAlgebra
    List.TFAE [
      Algebra.IsGeometricallyRegular k A,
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
            (IsLocalRing.ResidueField A))] := by
  let : Algebra (ZMod p) k := ZMod.algebra k p
  let : Algebra (ZMod p) A :=
    ((algebraMap k A).comp (algebraMap (ZMod p) k)).toAlgebra
  let : IsScalarTower (ZMod p) k A := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra k (PerfectClosure k p) := (PerfectClosure.of k p).toAlgebra
  tfae_have 1 → 2 := by
    intro h L hfin _
    have : Algebra.IsGeometricallyRegular k A := h
    have : FiniteDimensional k L := hfin
    have : IsRegularRing (L ⊗[k] A) :=
      Algebra.isRegularRing_tensorProduct_of_isGeometricallyRegular k A L
    exact IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm k L A).toRingEquiv
  tfae_have 2 → 4 := by
    intro h
    exact ⟨isRegularLocalRing_of_first_root_baseChange p k A h,
      injective_mapBaseChange_of_first_root_baseChange p k A h⟩
  tfae_have 3 → 1 := by
    rintro ⟨_, hinj⟩
    exact geometricallyRegular_of_spanFinrank_tensorProduct_le k A fun L _ _ _ _ ↦
      spanFinrank_tensorProduct_le_of_injective_h1Cotangent_map k A L hinj
  tfae_have 3 ↔ 4 := and_congr_right fun _ ↦
    h1Cotangent_map_injective_iff_of_perfectField (ZMod p) k A (IsLocalRing.ResidueField A)
  tfae_finish

end

end
