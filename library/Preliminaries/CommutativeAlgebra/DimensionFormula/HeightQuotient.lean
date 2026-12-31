/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DimensionFormula/OneGeneratorStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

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
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.RingTheory.Ideal.Height
public import Preliminaries.CommutativeAlgebra.Catenary.Defs
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Topology.Dimension.CatenaryAdditive

/-!
# Heights in the quotient by a prime

## Main results

* `height_map_quotient_add_height_le`: `ht (Q ⧸ P) + ht P ≤ ht Q` for primes `P ≤ Q`.
* `height_eq_height_add_height_map_quotient`: equality in a Noetherian universally catenary domain.
* `topCodim_eq_coheight_of_isMax`: the codimension in the greatest irreducible closed subset is the
  coheight.

## References

* [Stacks Project, Tag 02IJ](https://stacks.math.columbia.edu/tag/02IJ)
-/

public section

open IrreducibleClosedsCodim PrimeSpectrum TopologicalSpace

universe u

variable {A : Type u} [CommRing A]

/-- A chain starting at `Y` and ending below `Y'` has length at most `topCodim Y Y'`. -/
private lemma length_le_topCodim_of_last_le {X : Type u} [TopologicalSpace X]
    (Y Y' : IrreducibleCloseds X)
    (p : LTSeries (IrreducibleCloseds X)) (hh : p.head = Y) (hle : p.last ≤ Y') :
    (p.length : ℕ∞) ≤ topCodim Y Y' := by
  by_cases hlast : p.last = Y'
  · exact length_le_topCodim Y Y' p hh hlast
  · refine le_trans ?_ (length_le_topCodim Y Y'
      (p.snoc Y' (lt_of_le_of_ne hle hlast)) (by rw [RelSeries.head_snoc]; exact hh)
      (RelSeries.last_snoc ..))
    rw [RelSeries.snoc_length]; exact_mod_cast Nat.le_succ _

/-- The codimension of `Y` in the greatest irreducible closed subset is the coheight of `Y`. -/
theorem topCodim_eq_coheight_of_isMax {X : Type u} [TopologicalSpace X]
    (Y Ymax : IrreducibleCloseds X) (hmax : ∀ z, z ≤ Ymax) :
    topCodim Y Ymax = Order.coheight Y := by
  apply le_antisymm
  · rw [topCodim_le_iff]
    exact fun p hh _ ↦ hh ▸ Order.length_le_coheight_head
  · rw [Order.coheight_eq_iSup_head_eq]
    refine iSup_le fun p ↦ iSup_le fun hh ↦ ?_
    exact length_le_topCodim_of_last_le Y Ymax p hh (hmax _)

/-- The codimension of the closure of `x` in the spectrum of a domain is the height of `x`. -/
private lemma topCodim_pointsEquiv_bot [IsDomain A] (x : PrimeSpectrum A) :
    topCodim (OrderDual.ofDual (PrimeSpectrum.pointsEquivIrreducibleCloseds A x))
      (OrderDual.ofDual (PrimeSpectrum.pointsEquivIrreducibleCloseds A ⊥)) = x.asIdeal.height := by
  rw [topCodim_eq_coheight_of_isMax, height_eq_orderHeight x, Order.coheight_ofDual,
    Order.height_orderIso]
  intro z
  have h := (PrimeSpectrum.pointsEquivIrreducibleCloseds A).monotone
    (bot_le (a := (PrimeSpectrum.pointsEquivIrreducibleCloseds A).symm (OrderDual.toDual z)))
  rwa [OrderIso.apply_symm_apply] at h

/-- For primes `p ≤ q`, the codimension of `V(q)` in `V(p)` is at most the height of `q` among the
primes that contain `p`. -/
private lemma topCodim_pointsEquiv_le (p q : PrimeSpectrum A)
    (h : q ∈ zeroLocus (p.asIdeal : Set A)) :
    topCodim (OrderDual.ofDual (PrimeSpectrum.pointsEquivIrreducibleCloseds A q))
      (OrderDual.ofDual (PrimeSpectrum.pointsEquivIrreducibleCloseds A p)) ≤
        Order.height (⟨q, h⟩ : zeroLocus (p.asIdeal : Set A)) := by
  have hmono := (PrimeSpectrum.pointsEquivIrreducibleCloseds A).symm.strictMono
  have hleft := (PrimeSpectrum.pointsEquivIrreducibleCloseds A).symm_apply_apply
  generalize (PrimeSpectrum.pointsEquivIrreducibleCloseds A).symm = f at hmono hleft
  rw [← Order.coheight_toDual, topCodim_le_iff]
  intro l hl hl'
  have hle (i) : f (OrderDual.toDual (l i)) ∈ zeroLocus (p.asIdeal : Set A) := by
    refine (hleft p).symm.trans_le (hmono.monotone ?_)
    exact (l.monotone (Fin.le_last i)).trans_eq hl'
  let l' : LTSeries (zeroLocus (p.asIdeal : Set A))ᵒᵈ := LTSeries.mk l.length
    (fun i ↦ OrderDual.toDual ⟨f (OrderDual.toDual (l i)), hle i⟩)
    fun i j hij ↦ hmono (l.strictMono hij)
  have hhead : l'.head = OrderDual.toDual ⟨q, h⟩ :=
    congrArg OrderDual.toDual <| Subtype.ext <|
      (congrArg (fun z ↦ f (OrderDual.toDual z)) hl).trans (hleft q)
  exact hhead ▸ Order.length_le_coheight_head (p := l')

/-- For primes `p ≤ q`, the height of the image of `q` in `A ⧸ p` is the height of `q` among the
primes that contain `p`. -/
private lemma height_map_quotientMk (p q : PrimeSpectrum A)
    (h : q ∈ zeroLocus (p.asIdeal : Set A)) :
    (q.asIdeal.map (Ideal.Quotient.mk p.asIdeal)).height =
      Order.height (⟨q, h⟩ : zeroLocus (p.asIdeal : Set A)) := by
  have : (q.asIdeal.map (Ideal.Quotient.mk p.asIdeal)).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime h
  rw [height_eq_orderHeight ⟨_, this⟩,
    ← Order.height_orderIso (Ideal.primeSpectrumQuotientOrderIsoZeroLocus p.asIdeal)]
  exact congrArg _ (Subtype.ext (PrimeSpectrum.ext (Ideal.comap_map_mk h)))

/-- For a chain `l`, the height of its last element is at least the length of `l` plus the height of
its first. -/
private lemma length_add_height_head_le {α : Type*} [Preorder α] (l : LTSeries α) :
    (l.length : ℕ∞) + Order.height l.head ≤ Order.height l.last := by
  have : Nonempty {p : LTSeries α // p.last = l.head} := ⟨RelSeries.singleton _ _, rfl⟩
  rw [Order.height_eq_iSup_last_eq, iSup_subtype', ENat.add_iSup]
  exact iSup_le fun p ↦ by
    simpa [add_comm] using Order.length_le_height_last (p := p.1.smash l p.2)

/-- For primes `n ≤ Q` of a commutative ring, `ht (Q ⧸ n) + ht n ≤ ht Q`, where `Q ⧸ n` is the image
of `Q` in the quotient by `n`. -/
@[ega "0 16.1.4" "special case"]
theorem height_map_quotient_add_height_le {B : Type u} [CommRing B] (n : Ideal B) [n.IsPrime]
    (Q : Ideal B) [Q.IsPrime] (h : n ≤ Q) :
    (Q.map (Ideal.Quotient.mk n)).height + n.height ≤ Q.height := by
  have : (Q.map (Ideal.Quotient.mk n)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime h
  have hQ : (Q.map (Ideal.Quotient.mk n)).comap (Ideal.Quotient.mk n) = Q := by
    rw [Ideal.comap_map_mk h]
  let φ := PrimeSpectrum.comap (Ideal.Quotient.mk n)
  have hφ : StrictMono φ := RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective
  rw [PrimeSpectrum.height_eq_orderHeight ⟨_, this⟩, PrimeSpectrum.height_eq_orderHeight ⟨n, ‹_›⟩,
    PrimeSpectrum.height_eq_orderHeight ⟨Q, ‹_›⟩,
    Order.height_eq_iSup_last_eq (⟨_, this⟩ : PrimeSpectrum (B ⧸ n)),
    iSup_subtype']
  have : Nonempty {l : LTSeries (PrimeSpectrum (B ⧸ n)) // l.last = ⟨_, this⟩} :=
    ⟨RelSeries.singleton _ _, rfl⟩
  rw [ENat.iSup_add]
  refine iSup_le fun ⟨l, hl⟩ ↦ ?_
  have hlast : (l.map φ hφ).last = ⟨Q, ‹_›⟩ := by
    rw [LTSeries.last_map, hl]
    exact PrimeSpectrum.ext hQ
  have hhead : (⟨n, ‹_›⟩ : PrimeSpectrum B) ≤ (l.map φ hφ).head := by
    rw [LTSeries.head_map]
    exact Ideal.mk_ker.symm.trans_le (Ideal.ker_le_comap _)
  rw [← hlast]
  exact (add_le_add_right (Order.height_mono hhead) _).trans (length_add_height_head_le _)

/-- In a Noetherian universally catenary domain `A`, one has `ht Q = ht P + ht (Q ⧸ P)` for primes
`P ≤ Q`, where `Q ⧸ P` is the image of `Q` in `A ⧸ P`. -/
@[ega "0 16.1.4" "partial, special case", ega "IV 10.7.2" "more general"]
theorem height_eq_height_add_height_map_quotient [IsDomain A]
    (hcat : IsUniversallyCatenary A) (P Q : Ideal A) [P.IsPrime] [Q.IsPrime] (h : P ≤ Q) :
    Q.height = P.height + (Q.map (Ideal.Quotient.mk P)).height := by
  refine le_antisymm ?_ ((add_comm _ _).trans_le (height_map_quotient_add_height_le P Q h))
  let p : PrimeSpectrum A := ⟨P, ‹_›⟩
  let q : PrimeSpectrum A := ⟨Q, ‹_›⟩
  have he := (PrimeSpectrum.pointsEquivIrreducibleCloseds A).monotone
  have hadd := topCodim_additive_of_catenary (hcat A inferInstance)
    (OrderDual.ofDual (PrimeSpectrum.pointsEquivIrreducibleCloseds A q))
    (OrderDual.ofDual (PrimeSpectrum.pointsEquivIrreducibleCloseds A p))
    (OrderDual.ofDual (PrimeSpectrum.pointsEquivIrreducibleCloseds A ⊥))
    (he (show p ≤ q from h)) (he bot_le)
  rw [topCodim_pointsEquiv_bot, topCodim_pointsEquiv_bot] at hadd
  rw [hadd, add_comm]
  gcongr
  exact (topCodim_pointsEquiv_le p q h).trans_eq (height_map_quotientMk p q h).symm
