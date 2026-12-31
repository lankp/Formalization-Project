/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/EssentialFiniteness/Composition.lean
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
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RingHom.EssFiniteType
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
# Ring maps essentially of finite presentation

## Main definitions

* `RingHom.EssentiallyOfFinitePresentation`: `S` is a localization of a finitely presented
  `R`-algebra.

## Main results

* `RingHom.EssentiallyOfFinitePresentation.comp`: the class is stable under composition.
* `RingHom.EssentiallyOfFinitePresentation.ulift`: it is preserved by lifting the rings to larger
  universes.

## References

* [Stacks Project, Tag 00QM](https://stacks.math.columbia.edu/tag/00QM)
* [Stacks Project, Tag 07DS](https://stacks.math.columbia.edu/tag/07DS)
-/

@[expose] public section

universe u v w uC

/-- A ring map `R → S` is *essentially of finite presentation* if `S` is a localization of an
`R`-algebra of finite presentation. -/
def RingHom.EssentiallyOfFinitePresentation {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) : Prop :=
  letI := f.toAlgebra
  ∃ (A : Type (max u v)) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra A S)
    (_ : IsScalarTower R A S) (_ : Algebra.FinitePresentation R A) (T : Submonoid A),
    IsLocalization T S

/-- Let `T` be a localization of a finitely presented `R`-algebra. Then it is one of a finitely
presented `R`-algebra in the universe of `R` and `T`. -/
theorem Algebra.FinitePresentation.exists_isLocalization_of_isLocalization
    {R : Type u} {T : Type w} [CommRing R] [CommRing T] [Algebra R T]
    (C : Type uC) [CommRing C] [Algebra R C] [Algebra C T]
    [IsScalarTower R C T] [Algebra.FinitePresentation R C]
    (U : Submonoid C) [IsLocalization U T] :
    ∃ (A' : Type (max u w)) (_ : CommRing A') (_ : Algebra R A') (_ : Algebra A' T)
      (_ : IsScalarTower R A' T) (_ : Algebra.FinitePresentation R A') (U' : Submonoid A'),
      IsLocalization U' T := by
  obtain ⟨n, I, fpIso, hIfg⟩ := Algebra.FinitePresentation.iff.mp ‹Algebra.FinitePresentation R C›
  let ue : ULift.{w} (MvPolynomial (Fin n) R ⧸ I) ≃ₐ[R] (MvPolynomial (Fin n) R ⧸ I) :=
    ULift.algEquiv
  let e : ULift.{w} (MvPolynomial (Fin n) R ⧸ I) ≃ₐ[R] C := ue.trans fpIso
  let eR : ULift.{w} (MvPolynomial (Fin n) R ⧸ I) ≃+* C := e.toRingEquiv
  let instA'T : Algebra (ULift.{w} (MvPolynomial (Fin n) R ⧸ I)) T :=
    ((algebraMap C T).comp
      (eR : ULift.{w} (MvPolynomial (Fin n) R ⧸ I) →+* C)).toAlgebra
  refine ⟨ULift.{w} (MvPolynomial (Fin n) R ⧸ I), inferInstance, inferInstance, instA'T, ?_,
    Algebra.FinitePresentation.equiv e.symm,
    Submonoid.comap (eR : ULift.{w} (MvPolynomial (Fin n) R ⧸ I) →+* C) U, ?_⟩
  · refine IsScalarTower.of_algebraMap_eq (fun a ↦ ?_)
    change algebraMap R T a =
      (algebraMap C T) (e (algebraMap R (ULift.{w} (MvPolynomial (Fin n) R ⧸ I)) a))
    rw [e.commutes, ← IsScalarTower.algebraMap_apply]
  · exact IsLocalization.of_ringEquiv_left (M₁ := U) (e := eR)
      (Submonoid.map_comap_eq_of_surjective eR.surjective _) fun _ ↦ rfl

open Pointwise in
/-- A finitely generated ideal of a localization is the extension of a finitely generated ideal. -/
private lemma _root_.IsLocalization.exists_fg_map_eq {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] (M : Submonoid A) [IsLocalization M S] {I : Ideal S} (hI : I.FG) :
    ∃ J : Ideal A, J.FG ∧ J.map (algebraMap A S) = I := by
  classical
  obtain ⟨s, rfl⟩ := hI
  refine ⟨Ideal.span (IsLocalization.finsetIntegerMultiple M s), ⟨_, rfl⟩, ?_⟩
  rw [Ideal.map_span, IsLocalization.finsetIntegerMultiple_image]
  refine Eq.trans (congrArg Ideal.span ?_) (Submodule.span_smul_eq_of_isUnit (s : Set S) _
    (IsLocalization.map_units S (IsLocalization.commonDenomOfFinset M s)))
  ext
  simp [Set.mem_smul_set, Submonoid.smul_def, Algebra.smul_def]

/-- Let `S` be a localization of `A` and `B` a finitely presented `S`-algebra. Then `B` is a
localization of a finitely presented `A`-algebra. -/
@[ega "IV 18.6.1" "partial"]
private theorem exists_finitePresentation_isLocalization
    {A : Type u} [CommRing A] (M : Submonoid A)
    {S : Type v} [CommRing S] [Algebra A S] [IsLocalization M S]
    (B : Type w) [CommRing B] [Algebra S B] [Algebra A B] [IsScalarTower A S B]
    [Algebra.FinitePresentation S B] :
    ∃ (B₀ : Type (max u w)) (_ : CommRing B₀) (_ : Algebra A B₀)
      (_ : Algebra.FinitePresentation A B₀) (_ : Algebra B₀ B)
      (_ : IsScalarTower A B₀ B) (N : Submonoid B₀),
      IsLocalization N B := by
  obtain ⟨n, f, hf, hfg⟩ := ‹Algebra.FinitePresentation S B›.out
  let : Algebra (MvPolynomial (Fin n) A) (MvPolynomial (Fin n) S) :=
    MvPolynomial.algebraMvPolynomial
  let W := M.map (MvPolynomial.C (σ := Fin n))
  have : IsLocalization W (MvPolynomial (Fin n) S) := MvPolynomial.isLocalization M S
  obtain ⟨J, hJ, hJf⟩ := IsLocalization.exists_fg_map_eq W hfg
  let φ : MvPolynomial (Fin n) A →ₐ[A] B :=
    (f.restrictScalars A).comp (MvPolynomial.mapAlgHom (Algebra.ofId A S))
  have hφ : ∀ x ∈ J, φ x = 0 := fun x hx ↦ RingHom.mem_ker.mp (hJf.le (Ideal.mem_map_of_mem _ hx))
  have : Algebra.FinitePresentation A (MvPolynomial (Fin n) A ⧸ J) := .quotient hJ
  let ψ : (MvPolynomial (Fin n) A ⧸ J) →ₐ[A] B := Ideal.Quotient.liftₐ J φ hφ
  let : Algebra (MvPolynomial (Fin n) A ⧸ J) B := ψ.toAlgebra
  have : IsScalarTower A (MvPolynomial (Fin n) A ⧸ J) B :=
    .of_algebraMap_eq fun x ↦ (ψ.commutes x).symm
  have : IsLocalization (W.map (Ideal.Quotient.mk J)) B :=
    IsLocalization.of_surjective W (MvPolynomial (Fin n) S) (Ideal.Quotient.mk J)
      Ideal.Quotient.mk_surjective (f : MvPolynomial (Fin n) S →+* B) hf rfl
      (by rw [Ideal.mk_ker, hJf]; rfl)
  obtain ⟨B₀, _, _, _, _, hfp, N, _⟩ :=
    Algebra.FinitePresentation.exists_isLocalization_of_isLocalization (R := A) (T := B)
      (MvPolynomial (Fin n) A ⧸ J) (W.map (Ideal.Quotient.mk J))
  exact ⟨B₀, inferInstance, inferInstance, hfp, inferInstance, inferInstance, N, inferInstance⟩

/-- **Stacks 07DS**, second assertion. The composite of ring maps essentially of finite presentation
is essentially of finite presentation. -/
@[stacks 07DS "(2)"]
theorem RingHom.EssentiallyOfFinitePresentation.comp {R : Type u} {S : Type v} {T : Type w}
    [CommRing R] [CommRing S] [CommRing T] {f : R →+* S} {g : S →+* T}
    (hf : f.EssentiallyOfFinitePresentation) (hg : g.EssentiallyOfFinitePresentation) :
    (g.comp f).EssentiallyOfFinitePresentation := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨A, instA, algRA, algAS, towerRAS, fpRA, M, locMS⟩ := hf
  obtain ⟨B, instB, algSB, algBT, towerSBT, fpSB, N₂, locN₂T⟩ := hg
  let : Algebra A B := ((algebraMap S B).comp (algebraMap A S)).toAlgebra
  have : IsScalarTower A S B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨B₀, instB₀, algAB₀, fpAB₀, algB₀B, towerAB₀B, N, locNB⟩ :=
    exists_finitePresentation_isLocalization (S := S) M B
  let : Algebra R B₀ := ((algebraMap A B₀).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra B₀ T := ((algebraMap B T).comp (algebraMap B₀ B)).toAlgebra
  have : IsScalarTower B₀ B T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FinitePresentation R B₀ := Algebra.FinitePresentation.trans R A B₀
  have : IsScalarTower R B₀ T := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change algebraMap R T x = algebraMap B T (algebraMap B₀ B (algebraMap A B₀ (algebraMap R A x)))
    rw [← IsScalarTower.algebraMap_apply A B₀ B, IsScalarTower.algebraMap_apply A S B,
      IsScalarTower.algebraMap_apply R S T, IsScalarTower.algebraMap_apply S B T,
      IsScalarTower.algebraMap_apply R A S]
  have := IsLocalization.localization_localization_isLocalization N N₂ T
  exact Algebra.FinitePresentation.exists_isLocalization_of_isLocalization B₀
    (IsLocalization.localizationLocalizationSubmodule N N₂)

/-! ### Transport along a lifting of universes -/

universe x y

/-- If `R → S` is essentially of finite presentation, so is `ULift R → ULift S`. -/
lemma RingHom.EssentiallyOfFinitePresentation.ulift {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (hS : (algebraMap R S).EssentiallyOfFinitePresentation) :
    letI : Algebra (ULift.{x} R) (ULift.{y} S) := ULift.algebra' R (ULift.{y} S)
    (algebraMap (ULift.{x} R) (ULift.{y} S)).EssentiallyOfFinitePresentation := by
  let algR'S' : Algebra (ULift.{x} R) (ULift.{y} S) := ULift.algebra' R (ULift.{y} S)
  let eS : ULift.{y} S ≃+* S := ULift.ringEquiv
  let algRS : Algebra R S := (algebraMap R S).toAlgebra
  obtain ⟨A, instA, instRA, instAS, instTow, instFP, T, instLoc⟩ := hS
  let eA : ULift.{max u v x y} A ≃+* A := ULift.ringEquiv
  let algR'A' : Algebra (ULift.{x} R) (ULift.{max u v x y} A) :=
    ULift.algebra' R (ULift.{max u v x y} A)
  let algA'S' : Algebra (ULift.{max u v x y} A) (ULift.{y} S) :=
    ULift.algebra' A (ULift.{y} S)
  let algR'S'' : Algebra (ULift.{x} R) (ULift.{y} S) :=
    (algebraMap (ULift.{x} R) (ULift.{y} S)).toAlgebra
  have hftRR' : Algebra.FiniteType R (ULift.{x} R) :=
    Algebra.FiniteType.of_surjective (Algebra.ofId R (ULift.{x} R)) fun z ↦ ⟨z.down, rfl⟩
  have hfpRA' : Algebra.FinitePresentation R (ULift.{max u v x y} A) :=
    Algebra.FinitePresentation.equiv (ULift.algEquiv (R := R) (A := A)).symm
  have htowRR'A' : IsScalarTower R (ULift.{x} R) (ULift.{max u v x y} A) :=
    ⟨fun a b c ↦ by
      ext
      exact mul_smul a b.down c.down⟩
  have hfpR'A' : Algebra.FinitePresentation (ULift.{x} R) (ULift.{max u v x y} A) :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R
      (ULift.{x} R) (ULift.{max u v x y} A)
  have hlocA' : IsLocalization
      (Submonoid.map (eA.symm : A →+* ULift.{max u v x y} A) T) (ULift.{y} S) :=
    IsLocalization.of_surjective T S (eA.symm : A →+* ULift.{max u v x y} A) eA.symm.surjective
      (eS.symm : S →+* ULift.{y} S) eS.symm.surjective rfl
      (((RingHom.injective_iff_ker_eq_bot _).mp eS.symm.injective).trans_le bot_le)
  refine ⟨ULift.{max u v x y} A, inferInstance, algR'A', algA'S', ?_, hfpR'A',
    Submonoid.map (eA.symm : A →+* ULift.{max u v x y} A) T, hlocA'⟩
  refine IsScalarTower.of_algebraMap_eq fun z ↦ ?_
  ext
  exact IsScalarTower.algebraMap_apply R A S z.down
