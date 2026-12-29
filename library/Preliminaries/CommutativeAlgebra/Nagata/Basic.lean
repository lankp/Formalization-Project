/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Nagata/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.AffineMonoid.Basic
public import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Field.Shrink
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
import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.IntegralClosure.AlmostIntegral
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.EssFiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.NagataScheme
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The conditions N-1 and N-2

A domain is N-1 if its integral closure in its fraction field is finite over it, and N-2 if this
holds in every finite extension of the fraction field.

## Main results

* `isN1_of_finite_of_isN1`: for a finite extension `R ⊆ S` of domains with `R` Noetherian, `R` is
  N-1 if `S` is.
* `isN2_of_finite_of_isN2`: the same for N-2.
* `N1_iff_N2`: a Noetherian domain with fraction field of characteristic zero is N-1 if and only if
  it is N-2.

## References

* [Stacks Project, Tag 032K](https://stacks.math.columbia.edu/tag/032K)
* [Stacks Project, Tag 032M](https://stacks.math.columbia.edu/tag/032M)
-/

@[expose] public section

open scoped Polynomial LaurentPolynomial

/-- Reduction lemma: over a Noetherian ring, if the integral closure of `R` in
`K` is contained (as an `R`-submodule) in a finitely generated `R`-submodule of
`K`, then the integral closure is itself a finite `R`-module. -/
theorem isN1_of_le_fg {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [IsNoetherianRing R] (M : Submodule R K) (hM : M.FG)
    (hsub : (integralClosure R K).toSubmodule ≤ M) :
    Module.Finite R (integralClosure R K) := by
  have hMnoeth : IsNoetherian R M := isNoetherian_of_fg_of_noetherian M hM
  exact Module.Finite.iff_fg.mpr (Submodule.FG.of_le_of_isNoetherian hsub)

/-! ### Decomposition of the main containment

Notation throughout: `K = Frac R`, `S = R[z,z⁻¹]`, `L = Frac S`,
`T = K[z,z⁻¹] = LaurentPolynomial K`, `S' = integralClosure S L` and
`R' = integralClosure R K`. The argument factors into four mathematically
independent pieces, which are the sub-lemmas below.
-/

/-! ### The containment `S' ⊆ K[z,z⁻¹]`

Every element of `L = Frac (R[z,z⁻¹])` integral over `S = R[z,z⁻¹]` lies in
`T = K[z,z⁻¹]`. Indeed `L = Frac S` is also the fraction field of `T`, both being
`K(z)`, because `T` is the localization of `S` obtained by inverting the nonzero
elements of `R`. Any element of `L` integral over `S` is a fortiori integral over
the larger ring `T`, and `T` is integrally closed in its fraction field `L`, so such
an element lies in `T`. Concretely a generator `f ∈ S'`, written in `L = K(z)`, is a
Laurent polynomial with coefficients in `K`, which turns a spanning set in `L` into
Laurent polynomials with `K`-coefficients and so allows coefficient extraction.

This step has no standalone statement of its own: a faithful one would first have to
fix the identification `Frac (R[z,z⁻¹]) ≃ K(z)` and the embedding `T ↪ L`, which are
set up inside `exists_fg_containing` itself.
-/

/-! ### The fraction-field identification `Frac(R[z,z⁻¹]) = Frac(K[z,z⁻¹]) = K(z)`

This namespace builds:
* the coefficient-change algebra `R[T;T⁻¹] → K[T;T⁻¹]` (`instAlg_S_T`) with its
  coefficient formula (`algST_coeff`);
* the scalar towers through `R[X]` (`instST1`, `instST2`);
* the fact that `K[T;T⁻¹]` is the localization of `R[T;T⁻¹]` obtained by inverting
  the nonzero constants of `R` (`instLoc_main`), by applying `IsLocalization.commutes`
  to the coefficient and `Away X` localizations of `R[X]`;
* the transfer lemma `isFractionRing_of_isLocalization_le`, that a fraction ring of a
  localization at `M ≤ nonZeroDivisors` is a fraction ring of the base;
* and hence that `Frac(K[T;T⁻¹])` is a fraction ring of `R[T;T⁻¹]`
  (`instFracRing_S_L`), the common field `L = K(z)`.

On top of these come the transfer of N-1 finiteness to `L`, the integral closure
containment `S' ⊆ K[T;T⁻¹]`, and the comparison of `z⁰`-coefficients.
-/
namespace exists_fg_containing

variable (R : Type*) [CommRing R] [IsDomain R]

/-- Coefficient-change algebra `R[T;T⁻¹] → K[T;T⁻¹]` (where `K = Frac R`). -/
noncomputable instance instAlg_S_T :
    Algebra (LaurentPolynomial R) (LaurentPolynomial (FractionRing R)) :=
  (AddMonoidAlgebra.mapRingHom ℤ (algebraMap R (FractionRing R))).toAlgebra

/-- The algebra `R[X] → K[T;T⁻¹]` given by the composite `R[X] → K[X] → K[T;T⁻¹]`
(where `K = Frac R`). -/
noncomputable instance instAlg_RX_T :
    Algebra (Polynomial R) (LaurentPolynomial (FractionRing R)) :=
  ((algebraMap (Polynomial (FractionRing R)) (LaurentPolynomial (FractionRing R))).comp
    (Polynomial.mapRingHom (algebraMap R (FractionRing R)))).toAlgebra

/-- The scalar tower `R[X] → K[X] → K[T;T⁻¹]`. -/
instance instST1 :
    IsScalarTower (Polynomial R) (Polynomial (FractionRing R))
    (LaurentPolynomial (FractionRing R)) := by
  apply IsScalarTower.of_algebraMap_eq; intro x; rfl

omit [IsDomain R] in
/-- The `n`-th coefficient of `algebraMap (R[T;T⁻¹]) (K[T;T⁻¹]) p` is the image of
the `n`-th coefficient of `p`. -/
lemma algST_coeff (p : LaurentPolynomial R) (n : ℤ) :
    (algebraMap (LaurentPolynomial R) (LaurentPolynomial (FractionRing R)) p).coeff n
      = algebraMap R (FractionRing R) (p.coeff n) := by
  change (AddMonoidAlgebra.mapRingHom ℤ (algebraMap R (FractionRing R)) p).coeff n = _
  rw [AddMonoidAlgebra.coeff_mapRingHom]

/-- The scalar tower `R[X] → R[T;T⁻¹] → K[T;T⁻¹]`. -/
instance instST2 :
    IsScalarTower (Polynomial R) (LaurentPolynomial R)
    (LaurentPolynomial (FractionRing R)) := by
  apply IsScalarTower.of_algebraMap_eq'
  apply Polynomial.ringHom_ext
  · intro a
    change (algebraMap (Polynomial (FractionRing R)) _).comp (Polynomial.mapRingHom _)
      (Polynomial.C a) = _
    rw [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
      LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C, RingHom.comp_apply]
    change _ = (algebraMap (LaurentPolynomial R) (LaurentPolynomial (FractionRing R)))
      ((algebraMap (Polynomial R) (LaurentPolynomial R)) (Polynomial.C a))
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C]
    ext n; rw [algST_coeff]; simp only [LaurentPolynomial.C_apply]; split_ifs <;> simp
  · change (algebraMap (Polynomial (FractionRing R)) _).comp (Polynomial.mapRingHom _)
      Polynomial.X = _
    rw [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
      LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X, RingHom.comp_apply]
    change _ = (algebraMap (LaurentPolynomial R) (LaurentPolynomial (FractionRing R)))
      ((algebraMap (Polynomial R) (LaurentPolynomial R)) Polynomial.X)
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
    ext n; rw [algST_coeff]; simp [LaurentPolynomial.T_apply]

/-- `K[X]` is the localization of `R[X]` obtained by inverting the nonzero constants
of `R`. -/
instance instLoc_KX :
    IsLocalization (Submonoid.map (Polynomial.C : R →+* Polynomial R) (nonZeroDivisors R))
      (Polynomial (FractionRing R)) :=
  Polynomial.isLocalization (nonZeroDivisors R) (FractionRing R)

/-- `K[T;T⁻¹]` is the localization of `K[X]` at the powers of `X`, transported along
the algebra map from `R[X]`. -/
instance instLoc_hyp :
    IsLocalization (Algebra.algebraMapSubmonoid (Polynomial (FractionRing R))
    (Submonoid.powers (Polynomial.X : (Polynomial R)))) (LaurentPolynomial (FractionRing R)) := by
  have heq : Algebra.algebraMapSubmonoid (Polynomial (FractionRing R))
      (Submonoid.powers (Polynomial.X : (Polynomial R)))
      = Submonoid.powers (Polynomial.X : Polynomial (FractionRing R)) := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]; congr 1
    change (algebraMap (Polynomial R) (Polynomial (FractionRing R))) Polynomial.X = _
    simp
  rw [heq]; exact LaurentPolynomial.isLocalization

/-- `K[T;T⁻¹]` is the localization of `R[T;T⁻¹]` inverting (the image of) the
nonzero constants of `R`. Proved via `IsLocalization.commutes`. -/
instance instLoc_main :
    IsLocalization (Algebra.algebraMapSubmonoid (LaurentPolynomial R)
      (Submonoid.map (Polynomial.C : R →+* Polynomial R) (nonZeroDivisors R)))
      (LaurentPolynomial (FractionRing R)) :=
  IsLocalization.commutes (LaurentPolynomial R) (Polynomial (FractionRing R))
    (LaurentPolynomial (FractionRing R)) (Submonoid.powers (Polynomial.X : Polynomial R))
    (Submonoid.map (Polynomial.C : R →+* Polynomial R) (nonZeroDivisors R))

/-- The submonoid of (images of) nonzero constants is contained in the nonzero
divisors of `R[T;T⁻¹]`. -/
lemma map_C_nzd_le :
    Algebra.algebraMapSubmonoid (LaurentPolynomial R)
      (Submonoid.map (Polynomial.C : R →+* Polynomial R) (nonZeroDivisors R))
    ≤ nonZeroDivisors (LaurentPolynomial R) := by
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨r, hr, rfl⟩ := hc
  rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C]
  rw [mem_nonZeroDivisors_iff_ne_zero, Ne, LaurentPolynomial.C_eq_algebraMap,
    (injective_iff_map_eq_zero' _).mp (FaithfulSMul.algebraMap_injective R (LaurentPolynomial R))]
  exact mem_nonZeroDivisors_iff_ne_zero.mp hr

/-- General transfer: if `S` is a localization of a domain `R` at a submonoid
`M ≤ nonZeroDivisors R`, and a field `T` is a fraction ring of `S`, then `T` is a
fraction ring of `R`. -/
lemma isFractionRing_of_isLocalization_le
    {R S T : Type*} [CommRing R] [CommRing S] [Field T] [IsDomain R]
    (M : Submonoid R) [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [IsLocalization M S] (hM : M ≤ nonZeroDivisors R) [IsFractionRing S T] :
    IsFractionRing R T := by
  have hSdom : IsDomain S := (IsFractionRing.injective S T).isDomain _
  have hinj : Function.Injective (algebraMap R T) := by
    rw [IsScalarTower.algebraMap_eq R S T]
    exact (IsFractionRing.injective S T).comp (IsLocalization.injective S hM)
  have hFS : FaithfulSMul R T := (faithfulSMul_iff_algebraMap_injective R T).mpr hinj
  have hMne : ∀ c : M, algebraMap R T (c : R) ≠ 0 := by
    intro c; rw [map_ne_zero_iff _ hinj]
    exact mem_nonZeroDivisors_iff_ne_zero.mp (hM c.property)
  have key : ∀ (x : S) (a : R) (m : M), x * (algebraMap R S) (m : R) = (algebraMap R S) a →
      algebraMap S T x = algebraMap R T a / algebraMap R T (m : R) := by
    intro x a m hxa
    rw [eq_div_iff (hMne m), IsScalarTower.algebraMap_apply R S T (m : R),
      ← map_mul, hxa, ← IsScalarTower.algebraMap_apply R S T]
  apply IsFractionRing.of_field R T
  intro z
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := S) z
  obtain ⟨⟨a, m⟩, hxa⟩ := IsLocalization.surj M x
  obtain ⟨⟨b, n⟩, hyb⟩ := IsLocalization.surj M y
  simp only at hxa hyb
  refine ⟨a * (n : R), b * (m : R), ?_⟩
  have hb0 : algebraMap S T y ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective S T)]
    exact mem_nonZeroDivisors_iff_ne_zero.mp hy
  rw [key x a m hxa, key y b n hyb]
  rw [key y b n hyb] at hb0
  rw [map_mul, map_mul]; field_simp

/-- `Frac(K[T;T⁻¹])` is a fraction ring of `R[T;T⁻¹]`: both are the field `K(z)`. -/
instance instFracRing_S_L :
    IsFractionRing (LaurentPolynomial R)
      (FractionRing (LaurentPolynomial (FractionRing R))) :=
  isFractionRing_of_isLocalization_le
    (R := LaurentPolynomial R) (S := LaurentPolynomial (FractionRing R))
    (T := FractionRing (LaurentPolynomial (FractionRing R)))
    (Algebra.algebraMapSubmonoid (LaurentPolynomial R)
      (Submonoid.map (Polynomial.C : R →+* Polynomial R) (nonZeroDivisors R)))
    (map_C_nzd_le R)

/-! ### The three intermediate pieces

With `K = FractionRing R`, `S = LaurentPolynomial R`, `T = LaurentPolynomial K` and
`L = FractionRing T` the common field `K(z)`, a fraction ring of `S` by
`instFracRing_S_L`, the three mathematical pieces of the argument are captured below,
and `exists_fg_containing` combines them.
-/

end exists_fg_containing

-- ===== merged from Sec161/Tag032K =====

@[expose] public section

universe u v w uR uS

/-- Core lemma: integral closure of `R` in a field `K` injects (as `R`-module) into the
integral closure of `S` in `L`, given an injective `R`-algebra map `K →ₐ[R] L`. -/
theorem isN_core
    (R S K L : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [Algebra R S]
    [Field K] [Algebra R K]
    [Field L] [Algebra R L] [Algebra S L] [IsScalarTower R S L]
    (hfin : Module.Finite R S)
    (φ : K →ₐ[R] L) (hφ : Function.Injective φ)
    (hS : Module.Finite S (integralClosure S L)) :
    Module.Finite R (integralClosure R K) := by
  -- `integralClosure S L` is finite over `R`, hence Noetherian over `R`.
  have : Module.Finite R (integralClosure S L) :=
    Module.Finite.trans S (integralClosure S L)
  have : IsNoetherian R (integralClosure S L) :=
    isNoetherian_of_isNoetherianRing_of_finite R (integralClosure S L)
  -- Membership: `φ` maps `integralClosure R K` into `integralClosure S L`.
  -- Build the `R`-linear map.
  let g : (integralClosure R K) →ₗ[R] L :=
    φ.toLinearMap.comp (integralClosure R K).val.toLinearMap
  have hmem (c : integralClosure R K) : g c ∈ Subalgebra.toSubmodule (integralClosure S L) :=
    (show IsIntegral S (φ c) from (IsIntegral.map φ c.property).tower_top)
  let f : (integralClosure R K) →ₗ[R] ↥(Subalgebra.toSubmodule (integralClosure S L)) :=
    { toFun := fun c => ⟨g c, hmem c⟩
      map_add' := by
        intro a b
        ext
        simp [g]
      map_smul' := by
        intro r a
        ext
        simp [g] }
  have hinjf : Function.Injective f := fun a b hab =>
    Subtype.ext (hφ (show φ a = φ b from congrArg Subtype.val hab))
  have : IsNoetherian R ↥(Subalgebra.toSubmodule (integralClosure S L)) := this
  exact Module.Finite.of_injective f hinjf

/-- An injective algebra map `R → S` of domains lifts to an injective `R`-algebra map
`Frac R → Frac S`. -/
private theorem exists_injective_algHom_fractionRing (R S : Type*) [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] (hinj : Function.Injective (algebraMap R S)) :
    ∃ φ : FractionRing R →ₐ[R] FractionRing S, Function.Injective φ := by
  have halg : Function.Injective (algebraMap R (FractionRing S)) := by
    rw [IsScalarTower.algebraMap_eq R S (FractionRing S)]
    exact (FaithfulSMul.algebraMap_injective S (FractionRing S)).comp hinj
  exact ⟨IsFractionRing.liftAlgHom (g := Algebra.ofId R (FractionRing S)) halg,
    RingHom.injective _⟩

/-- **Statement 1 (N-1 descends, part of Stacks Tag 032K).**
Let `R` be a Noetherian domain and `R ⊂ S` a finite extension of domains
(modelled by an injective algebra map `R → S` with `S` finite over `R`).
If `S` is N-1, then `R` is N-1. -/
@[stacks 032K "(1)"]
theorem isN1_of_finite_of_isN1
    (R S : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [Algebra R S]
    (hinj : Function.Injective (algebraMap R S))
    (hfin : Module.Finite R S)
    (hS : IsN1 S) : IsN1 R := by
  -- `L = FractionRing S` is an `R`-algebra and an `S`-algebra with a scalar tower.
  -- The fraction field `K = FractionRing R` embeds into `L` as an `R`-algebra map.
  obtain ⟨φ, hφ⟩ := exists_injective_algHom_fractionRing R S hinj
  exact isN_core R S (FractionRing R) (FractionRing S) hfin φ hφ hS

-- `small_of_finite_field` and `shrink_isScalarTower`, used just below, moved to
-- `Preliminaries.CommutativeAlgebra.Nagata.Shrink`: the transport lemmas of `Nagata.Japanese` came
-- to need
-- them, and that file is upstream of this one.

-- this proof's elaboration needs more than the default heartbeat budget
open scoped TensorProduct in
/-- **Per-extension reduction step for Statement 2 (Stacks Tag 032K, N-2 case).**

Fix a single finite field extension `L / K`, where `K = FractionRing R`.  This lemma
is the heart of the N-2 descent: it produces, for this `L`, the conclusion
`Module.Finite R (integralClosure R L)`.  Quantifying over all such `L` (done in
`isN2_of_finite_of_isN2` below by `intro`) gives `IsN2 R`.

Let `K = FractionRing R` and `E = FractionRing S`. The structure map `R → S → E` lifts
to an injective `R`-algebra, hence `K`-algebra, embedding `φ₀ : K →ₐ[R] E`, exactly as in
the N-1 case, making `E` a finite field extension of `K`. One then builds a compositum
`M` of `L` and `E` over `K`:

* form the finite `E`-algebra `T = E ⊗[K] L`, finite over `E` by base change of the
  finite `K`-module `L`;
* `T` is a nonzero commutative ring, so it has a maximal ideal `I`; set `M = T ⧸ I`, a
  field finite-dimensional over `E`;
* the right inclusion `L → T → M` gives an injective `K`-algebra, hence `R`-algebra,
  map `φ : L →ₐ[R] M`, injective because it is a ring homomorphism out of the field `L`.

Since `S` is N-2 and `M/E` is a finite field extension, `integralClosure S M` is a
finite `S`-module. The core lemma `isN_core` then transports finiteness back down:
`integralClosure R L` embeds as an `R`-submodule of `integralClosure S M`, which is
`R`-finite because it is `S`-finite and `S` is `R`-finite, and `R` Noetherian makes the
submodule finite. Hence `integralClosure R L` is a finite `R`-module. -/
theorem isN2_step
    (R S L : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [Algebra R S]
    [Field L] [Algebra (FractionRing R) L]
    [Algebra R L] [IsScalarTower R (FractionRing R) L]
    [FiniteDimensional (FractionRing R) L]
    (hinj : Function.Injective (algebraMap R S))
    (hfin : Module.Finite R S)
    (hS : IsN2 S) : Module.Finite R (integralClosure R L) := by
  -- `IsN2 S` unfolds to the universe-coupled `IsN2Aux S`, which quantifies over
  -- fields in `S`'s own universe -- exactly what the shrunk compositum `N` needs.
  change IsN2Aux S at hS
  -- E := FractionRing S receives K = FractionRing R via the lifted structure map (as in N-1).
  obtain ⟨φ₀, -⟩ := exists_injective_algHom_fractionRing R S hinj
  let : Algebra (FractionRing R) (FractionRing S) := φ₀.toRingHom.toAlgebra
  have htow : IsScalarTower R (FractionRing R) (FractionRing S) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change algebraMap R (FractionRing S) x = φ₀ (algebraMap R (FractionRing R) x)
    rw [AlgHom.commutes φ₀ x]
  -- Compositum T := E ⊗[K] L, finite over E; M := T ⧸ (maximal ideal) is a field.
  have : Module.Finite (FractionRing S) ((FractionRing S) ⊗[FractionRing R] L) :=
    Module.Finite.base_change (FractionRing R) (FractionRing S) L
  obtain ⟨I, hI⟩ := Ideal.exists_maximal ((FractionRing S) ⊗[FractionRing R] L)
  have : I.IsMaximal := hI
  let : Field (((FractionRing S) ⊗[FractionRing R] L) ⧸ I) := Ideal.Quotient.field I
  -- Embedding φ : L →ₐ[R] M (right inclusion into the tensor product, then quotient).
  let incR : L →ₐ[FractionRing R] ((FractionRing S) ⊗[FractionRing R] L) :=
    Algebra.TensorProduct.includeRight
  let φ : L →ₐ[R] (((FractionRing S) ⊗[FractionRing R] L) ⧸ I) :=
    ((Ideal.Quotient.mkₐ (FractionRing R) I).comp incR).restrictScalars R
  have hφinj : Function.Injective φ := φ.toRingHom.injective
  -- `M := T ⧸ I` lives in universe `max u_S u_L`, so `hS M` would fail the (monomorphic)
  -- universe check of `IsN2 S` (which only quantifies over fields in S's own universe).
  -- Since `M` is finite-dimensional over `FractionRing S : Type u_S`, it is `Small.{u_S}`;
  -- shrink it to `N : Type u_S` (a `FractionRing S`-algebra-isomorphic copy), apply `hS`
  -- there, and transport the embedding `φ` and the finiteness conclusion across the equiv.
  have hMfin : Module.Finite (FractionRing S)
      (((FractionRing S) ⊗[FractionRing R] L) ⧸ I) :=
    Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ (FractionRing S) I).toLinearMap Ideal.Quotient.mk_surjective
  have hsmall : Small.{_} (((FractionRing S) ⊗[FractionRing R] L) ⧸ I) :=
    small_of_finite_field (E := FractionRing S) (((FractionRing S) ⊗[FractionRing R] L) ⧸ I)
  -- universe-`u_S` model `N`, with the `FractionRing R`-algebra equivalence to `M`.
  let N := Shrink.{_} (((FractionRing S) ⊗[FractionRing R] L) ⧸ I)
  -- scalar towers on `N`, transported from the (universe-`max u_S u_L`) compositum.
  have towRFRN : IsScalarTower R (FractionRing R) N :=
    shrink_isScalarTower (R := R) (S := FractionRing R)
      (M := (((FractionRing S) ⊗[FractionRing R] L) ⧸ I))
  have towRSN : IsScalarTower R S N :=
    shrink_isScalarTower (R := R) (S := S) (M := (((FractionRing S) ⊗[FractionRing R] L) ⧸ I))
  have towSFSN : IsScalarTower S (FractionRing S) N :=
    shrink_isScalarTower (R := S) (S := FractionRing S)
      (M := (((FractionRing S) ⊗[FractionRing R] L) ⧸ I))
  let eFR : N ≃ₐ[FractionRing R] (((FractionRing S) ⊗[FractionRing R] L) ⧸ I) :=
    Shrink.algEquiv (FractionRing R) _
  -- transport the embedding `φ : L →ₐ[R] M` to `φN : L →ₐ[R] N`
  let φN : L →ₐ[R] N := (eFR.symm.toAlgHom.restrictScalars R).comp φ
  have hφNinj : Function.Injective φN := eFR.symm.injective.comp hφinj
  -- `N` is `FractionRing S`-algebra-isomorphic to the compositum, so it inherits its
  -- finite-dimensionality; this is the `[FiniteDimensional (FractionRing S) _]` argument
  -- of `IsN2Aux S`, which is not synthesized through `Shrink` on its own.
  have hNfin : Module.Finite (FractionRing S) N :=
    Module.Finite.equiv
      (Shrink.algEquiv (FractionRing S)
        (((FractionRing S) ⊗[FractionRing R] L) ⧸ I)).symm.toLinearEquiv
  -- now `N : Type u_S`, so S's N-2 hypothesis applies, and `isN_core` descends to `R ⊂ L`.
  have hSN : Module.Finite S (integralClosure S N) := @hS N _ _ _ towSFSN hNfin
  exact isN_core R S L N hfin φN hφNinj hSN

/-- **Statement 2 (N-2 descends, part of Stacks Tag 032K).**
Let `R` be a Noetherian domain and `R ⊂ S` a finite extension of domains
(modelled by an injective algebra map `R → S` with `S` finite over `R`).
If `S` is N-2, then `R` is N-2. -/
@[stacks 032K "(2)"]
theorem isN2_of_finite_of_isN2
    (R S : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [Algebra R S]
    (hinj : Function.Injective (algebraMap R S))
    (hfin : Module.Finite R S)
    (hS : IsN2 S) : IsN2 R := by
  -- N-2 means: for every finite field extension `L / FractionRing R`, the integral
  -- closure of `R` in `L` is `R`-finite.  Fix such an `L` and apply `isN2_step`.
  change IsN2Aux R
  intro L _ _ _ _ _
  exact isN2_step R S L hinj hfin hS

-- ===== merged from Sec161/Tag032M =====

@[expose] public section

-- Main Statement(s)

/-- Stacks Tag 032M, Lemma 10.161.11. For a Noetherian domain `R` whose fraction
field `K` has characteristic zero, `R` is N-1 if and only if `R` is N-2 (Japanese). -/
@[stacks 032M, ega "0 23.1.2" "special case"]
theorem N1_iff_N2 (R K : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CharZero K] :
    IsN1In R K ↔ IsN2In R K := by
  constructor
  · -- N1 → N2. Replace R by its normalization R' = integralClosure R K, which is
    -- module-finite over R (the N-1 hypothesis), hence integral over R, integrally
    -- closed in K, and Noetherian. For a finite extension L/K, the integral closure
    -- C' = integralClosure R' L is finite over R' (Stacks 032L,
    -- `IsIntegralClosure.finite`; char 0 supplies separability), hence finite over R.
    -- The inclusion `integralClosure R L ↪ C'` is an injective R-linear map, so
    -- `Module.Finite.of_injective` gives the result.
    intro h L _ _ _ _ _
    set R' := integralClosure R K with hR'
    have hfin : Module.Finite R R' := h
    have hint : Algebra.IsIntegral R R' := Algebra.IsIntegral.of_finite R R'
    have hic : IsIntegrallyClosed R' := by
      rw [isIntegrallyClosed_iff K]
      exact fun {x} hx => ⟨⟨x, isIntegral_trans x hx⟩, rfl⟩
    have hnoeth : IsNoetherianRing R' := IsNoetherianRing.of_finite R R'
    exact isN_core R R' L L hfin (AlgHom.id R L) Function.injective_id
      (IsIntegralClosure.finite R' K L _)
  · -- N2 → N1: instantiate the N-2 hypothesis at L = K.
    exact fun h => h K

end
end
end

@[expose] public section
set_option linter.unusedVariables false
set_option linter.style.show false

end
