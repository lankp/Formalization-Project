/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Smooth/SmoothAt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.CommutativeAlgebra.Etale.ResidueFieldExtension

/-!
# Smoothness at a prime

## Main results

* `Algebra.exists_notMem_smooth_of_isSmoothAt_fiber`: let `S` be of finite presentation over `R`
  near a prime `q` over `p`, with `S_q` flat over `R`. If the fibre over `p` is smooth at the point
  given by `q`, then `S_g` is smooth over `R` for some `g ∉ q`.

## References

* [Stacks Project, Tag 00TB](https://stacks.math.columbia.edu/tag/00TB)
* [Stacks Project, Tag 00TF](https://stacks.math.columbia.edu/tag/00TF)
-/

@[expose] public section

namespace DCAG.Smooth.FlatFibreCriterion

open TensorProduct IsLocalRing

/-- The local ring of the fibre `κ(p) ⊗_R S` at a prime `Q` is `κ(p) ⊗_{R_p} S_q`, where `q` is
the prime of `S` corresponding to `Q`. So smoothness of the fibre at `Q` is formal smoothness of
`κ(p) ⊗_{R_p} S_q` over `κ(p)`. -/
private lemma formallySmooth_residueField_tensor_of_isSmoothAt_fiber {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (p : Ideal R) [p.IsPrime] (Q : Ideal (p.Fiber S)) [Q.IsPrime]
    [Algebra.IsSmoothAt p.ResidueField Q] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
    (hq : Q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S) = q) :
    Algebra.FormallySmooth p.ResidueField
      (p.ResidueField ⊗[Localization.AtPrime p] Localization.AtPrime q) := by
  subst hq
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.extendScalarsOfSurjective residue_surjective
    ((((Ideal.Fiber.localizationAlgEquivQuotient p Q).trans
      (Ideal.quotientEquivAlgOfEq (Localization.AtPrime p)
        (DCAG.Etale.SeparableResidueAtPrime.map_algebraMap_eq_map_maximalIdeal p _))).trans
      ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot _
        (maximalIdeal (Localization.AtPrime p))).restrictScalars
          (Localization.AtPrime p))).trans (Algebra.TensorProduct.comm _ _ p.ResidueField)))

/-- A prime avoiding `a` stays prime in the localization away from `a`. -/
lemma isPrime_map_algebraMap_of_notMem {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] {a : A} [IsLocalization.Away a B] (p : Ideal A) [p.IsPrime]
    (ha : a ∉ p) : (p.map (algebraMap A B)).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint (.powers a) _ _ inferInstance
    ((Ideal.disjoint_powers_iff_notMem_of_isPrime a).mpr ha)

/-- Localizing away from `a ∉ p` and then at the extended prime is localizing at `p`: a model of
the localization of `A` at `p` is also a model of the localization of `A[1/a]` at `p·A[1/a]`. -/
lemma isLocalization_atPrime_map_of_notMem {A B C : Type*} [CommRing A] [CommRing B]
    [CommRing C] [Algebra A B] {a : A} [IsLocalization.Away a B] {p : Ideal A} [p.IsPrime]
    (ha : a ∉ p) [Algebra A C] [IsLocalization.AtPrime C p] [Algebra B C]
    [IsScalarTower A B C] [(p.map (algebraMap A B)).IsPrime] :
    IsLocalization.AtPrime C (p.map (algebraMap A B)) := by
  have hle : Submonoid.powers a ≤ p.primeCompl := Submonoid.powers_le.mpr ha
  have hcomap : (p.map (algebraMap A B)).comap (algebraMap A B) = p :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers a) _ inferInstance
      ((Ideal.disjoint_powers_iff_notMem_of_isPrime a).mpr ha)
  have : IsLocalization (Submonoid.map (algebraMap A B) p.primeCompl) C :=
    IsLocalization.isLocalization_of_submonoid_le B C (Submonoid.powers a) p.primeCompl hle
  refine IsLocalization.isLocalization_of_is_exists_mul_mem C
    (Submonoid.map (algebraMap A B) p.primeCompl) _ ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩ hmem
    exact hs (hcomap ▸ Ideal.mem_comap.mpr hmem)
  · intro x
    refine ⟨algebraMap A B (a ^ (IsLocalization.Away.sec a (x : B)).2), _, ?_,
      by rw [mul_comm]; exact (IsLocalization.Away.sec_spec a (x : B)).symm⟩
    intro hmem
    have hx : algebraMap A B (IsLocalization.Away.sec a (x : B)).1 ∈
        p.map (algebraMap A B) := Ideal.mem_map_of_mem _ hmem
    rw [← IsLocalization.Away.sec_spec a (x : B)] at hx
    rcases (inferInstance : (p.map (algebraMap A B)).IsPrime).mem_or_mem hx with h | h
    · exact x.2 h
    · exact hle ⟨_, rfl⟩ (hcomap ▸ Ideal.mem_comap.mpr h)

/-- Let `S` be of finite presentation over `R` and let `q` be a prime of `S` over `p`. If `S_q` is
flat over `R` and `κ(p) ⊗ S_q` is formally smooth over `κ(p)`, then `S_q` is formally smooth over
`R`. See also [EGA, 0 19.7.1]. -/
private lemma formallySmooth_of_flat_of_formallySmooth_residueField_tensor {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S] (p : Ideal R)
    [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p] (Sq : Type*) [CommRing Sq]
    [Algebra S Sq] [IsLocalization.AtPrime Sq q] [Algebra R Sq] [IsScalarTower R S Sq]
    [Algebra (Localization.AtPrime p) Sq] [IsScalarTower R (Localization.AtPrime p) Sq]
    [IsLocalRing Sq] [IsLocalHom (algebraMap (Localization.AtPrime p) Sq)] [Module.Flat R Sq]
    [Algebra.FormallySmooth (ResidueField (Localization.AtPrime p))
      (ResidueField (Localization.AtPrime p) ⊗[Localization.AtPrime p] Sq)] :
    Algebra.FormallySmooth R Sq := by
  let Rp := Localization.AtPrime p
  let Sp := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  have : Module.Flat Rp Sq := (Module.flat_iff_of_isLocalization Rp p.primeCompl Sq).mpr ‹_›
  let f : Sp →ₐ[S] Sq := IsLocalization.liftAlgHom
      (M := Algebra.algebraMapSubmonoid S p.primeCompl) (f := Algebra.ofId _ _) (by
    rintro ⟨_, x, hx, rfl⟩
    exact IsLocalization.map_units (M := q.primeCompl) Sq ⟨algebraMap R S x,
      by simp_all [q.over_def p]⟩)
  algebraize [f.toRingHom]
  have : IsScalarTower R Sp Sq := .to₁₃₄ _ S _ _
  have : IsScalarTower Rp Sp Sq := .of_algebraMap_eq' <| by
    apply IsLocalization.ringHom_ext p.primeCompl
    simp only [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  have : IsLocalization (Algebra.algebraMapSubmonoid Sp q.primeCompl) Sq :=
    .isLocalization_of_submonoid_le _ _ (Algebra.algebraMapSubmonoid S p.primeCompl) _
      (by rintro _ ⟨x, hx, rfl⟩; simp_all [q.over_def p])
  have : Algebra.FinitePresentation Rp Sp := by
    have : Algebra.IsPushout R Rp S Sp :=
      .symm <| Algebra.isPushout_of_isLocalization p.primeCompl _ _ _
    exact .equiv (Algebra.IsPushout.equiv R Rp S Sp)
  have := Algebra.FormallySmooth.of_formallySmooth_residueField_tensor
    (R := Rp) (S := Sq) (P := Sp) (Algebra.algebraMapSubmonoid _ q.primeCompl)
  exact .comp R Rp Sq

/-- Let `S_g` be of finite presentation over `R` for some `g ∉ q`, let `S_q` be flat over `R` and
let the fibre be smooth at the point of `q`. Then `S_g` is smooth over `R` at `q S_g`. -/
private lemma isSmoothAt_map_of_isSmoothAt_fiber {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (p : Ideal R) [p.IsPrime] (Q : Ideal (p.Fiber S)) [Q.IsPrime]
    [Algebra.IsSmoothAt p.ResidueField Q] (q : Ideal S) [q.IsPrime]
    [Module.Flat R (Localization.AtPrime q)]
    (hq : Q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S) = q)
    {g : S} (hgq : g ∉ q) [Algebra.FinitePresentation R (Localization.Away g)]
    [(Ideal.map (algebraMap S (Localization.Away g)) q).IsPrime] :
    Algebra.IsSmoothAt R (Ideal.map (algebraMap S (Localization.Away g)) q) := by
  have : q.LiesOver p := by subst hq; infer_instance
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver p q
  -- Hypothesis (3), read as formal smoothness of `κ(p) ⊗_{R_p} S_q` over `κ(p)`.
  have := formallySmooth_residueField_tensor_of_isSmoothAt_fiber p Q q hq
  -- The prime `q S_g` lies over `p`, and `S_q` is the local ring of `S_g` at it.
  have : (Ideal.map (algebraMap S (Localization.Away g)) q).LiesOver q :=
    IsLocalization.liesOver_map_of_isPrime_disjoint (Submonoid.powers g) _
      ((Ideal.disjoint_powers_iff_notMem_of_isPrime g).mpr hgq)
  have : (Ideal.map (algebraMap S (Localization.Away g)) q).LiesOver p := .trans _ q _
  let : Algebra (Localization.Away g) (Localization.AtPrime q) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ (Submonoid.powers g) q.primeCompl
      (Submonoid.powers_le.mpr hgq)
  have : IsScalarTower S (Localization.Away g) (Localization.AtPrime q) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le ..
  have : IsScalarTower R (Localization.Away g) (Localization.AtPrime q) := .to₁₃₄ _ S _ _
  have : IsLocalization.AtPrime (Localization.AtPrime q)
      (Ideal.map (algebraMap S (Localization.Away g)) q) :=
    isLocalization_atPrime_map_of_notMem (B := Localization.Away g)
      (C := Localization.AtPrime q) hgq
  have : Algebra.FormallySmooth R (Localization.AtPrime q) :=
    formallySmooth_of_flat_of_formallySmooth_residueField_tensor p
      (Ideal.map (algebraMap S (Localization.Away g)) q) (Localization.AtPrime q)
  exact .of_equiv ((IsLocalization.algEquiv
    (Ideal.map (algebraMap S (Localization.Away g)) q).primeCompl (Localization.AtPrime q)
      (Localization.AtPrime (Ideal.map (algebraMap S (Localization.Away g)) q))).restrictScalars R)

/-- If `S_g` is of finite presentation over `R` and smooth at `q S_g` for some `g ∉ q`, then `S_h`
is smooth over `R` for some `h ∉ q`. -/
private lemma exists_notMem_smooth_of_isSmoothAt_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (q : Ideal S) [q.IsPrime] {g : S} (hgq : g ∉ q)
    [Algebra.FinitePresentation R (Localization.Away g)]
    [(Ideal.map (algebraMap S (Localization.Away g)) q).IsPrime]
    [Algebra.IsSmoothAt R (Ideal.map (algebraMap S (Localization.Away g)) q)] :
    ∃ g ∉ q, Algebra.Smooth R (Localization.Away g) := by
  obtain ⟨f, hf, hfsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth R
    (Ideal.map (algebraMap S (Localization.Away g)) q)
  have hassoc := IsLocalization.Away.associated_sec_fst (S := Localization.Away g) g f
  have : IsLocalization.Away (g * (IsLocalization.Away.sec g f).1) (Localization.Away f) :=
    .mul_of_associated _ _ f hassoc
  exact ⟨g * (IsLocalization.Away.sec g f).1, ‹q.IsPrime›.mul_notMem hgq fun hmem ↦
    hf ((Ideal.mem_iff_of_associated hassoc).mp (Ideal.mem_map_of_mem _ hmem)),
    .of_equiv ((Localization.algEquiv (Submonoid.powers (g * (IsLocalization.Away.sec g f).1))
      (Localization.Away f)).restrictScalars R).symm⟩

/-- Let `q` be a prime of `S` over `p` and let `Q` be the prime of `κ(p) ⊗_R S` over `q`. Let `S_g`
be of finite presentation over `R` for some `g ∉ q` and let `S_q` be flat over `R`. If the fibre is
smooth over `κ(p)` at `Q`, then `S_h` is smooth over `R` for some `h ∉ q`. See also
[SGA, 3 VIB 3.10], [SGA, 1 II 2.1]. -/
@[stacks 00TF]
theorem _root_.Algebra.exists_notMem_smooth_of_isSmoothAt_fiber {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (p : Ideal R) [p.IsPrime] (Q : Ideal (p.Fiber S)) [Q.IsPrime]
    [Algebra.IsSmoothAt p.ResidueField Q] (q : Ideal S) [q.IsPrime]
    [Module.Flat R (Localization.AtPrime q)]
    (hq : Q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S) = q)
    (hfp : ∃ g ∉ q, Algebra.FinitePresentation R (Localization.Away g)) :
    ∃ g ∉ q, Algebra.Smooth R (Localization.Away g) := by
  obtain ⟨g, hgq, hfpg⟩ := hfp
  have : (Ideal.map (algebraMap S (Localization.Away g)) q).IsPrime :=
    isPrime_map_algebraMap_of_notMem q hgq
  have := isSmoothAt_map_of_isSmoothAt_fiber p Q q hq hgq
  exact exists_notMem_smooth_of_isSmoothAt_map q hgq

end DCAG.Smooth.FlatFibreCriterion
