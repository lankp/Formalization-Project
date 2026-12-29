/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Defs
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CohenMacaulayLocus
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayRings
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedShift
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorProduct.Free
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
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
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama
public import Preliminaries.CommutativeAlgebra.Depth.ShortExact
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Serre.Criterion
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import Preliminaries.MoreOnAlgebra.LocalizedEquiv
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.InternalHomCoherent.LocalKernel
public import Preliminaries.Tags.Attribute
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.CohomologyOfSchemes.Coherent.Depth
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.Divisors.ModuleOrder.Defs
public import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
public import SchemeTheory.Divisors.WeilDivisor.Defs
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.Varieties.FiberRank.GenericPoint
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DualizingComplexRegularPoint
import SchemeTheory.Divisors.GenericFunctions.CodimensionOne
import SchemeTheory.Divisors.ModuleOrder.Basic

/-!
# The canonical divisor of a rational section: existence

At the points of codimension at most one of a normal locally Noetherian scheme a dualizing complex
is the local ring, placed in one degree, which depends only on the irreducible component.  Hence a
rational section has an order at every point of codimension one, and these orders form a divisor.

## Main results

* `AlgebraicGeometry.RationalSection.exists_degree`,
  `AlgebraicGeometry.RationalSection.existsUnique_degree`: the degree of a component.
* `AlgebraicGeometry.RationalSection.nonempty`: rational sections exist.
* `AlgebraicGeometry.RationalSection.existsUnique_divisor`: the canonical divisor.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (1).
-/

public section

open CategoryTheory CategoryTheory.Limits Order Topology
open DCAG.Duality DCAG.ModuleSkyscraper
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

universe w u

namespace AlgebraicGeometry

variable {W : Scheme.{u}} [HasDerivedCategory.{w} W.Modules]
  [IsNormal W] [IsLocallyNoetherian W] {ω : DerivedCategory W.Modules}

namespace RationalSection

/-- For a dualizing complex and an irreducible component there is an integer `m` such that, at all
points `x` of the component of codimension at most one, the stalk of $H^m(\omega)$ is isomorphic to
the local ring and the other cohomology sheaves have the stalk zero. -/
theorem exists_degree (hω : IsDualizingComplex ω) (η : genericPoints W) :
    ∃ m : ℤ, ∀ x : W, coheight x ≤ 1 → W.componentGenericPoint x = η →
      Nonempty ((modulesStalkFunctor W x).obj (cohomologySheaf ω m) ≅
        ModuleCat.of (W.presheaf.stalk x) (W.presheaf.stalk x)) ∧
      ∀ i ≠ m, Subsingleton ((modulesStalkFunctor W x).obj (cohomologySheaf ω i)) := by
  have hη : coheight η.1 ≤ 1 := coheight_le_one_of_mem_genericPoints η.2
  have := isRegularLocalRing_stalk_of_coheight_le_one hη
  obtain ⟨m, -, hm⟩ := hω.exists_stalk_homology_iso η.1
  refine ⟨m, fun x hx hxη ↦ ?_⟩
  have := isRegularLocalRing_stalk_of_coheight_le_one hx
  obtain ⟨n, ⟨e⟩, hn⟩ := hω.exists_stalk_homology_iso x
  obtain rfl : n = m := by
    by_contra hnm
    have := ModuleCat.subsingleton_of_isZero (hm n hnm)
    have := isCoherent_homology_of_isDualizingComplex hω n
    have := (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
      (cohomologySheaf ω n)).1
    have h : η.1 ⤳ x := hxη ▸ W.componentGenericPoint_specializes x
    obtain ⟨c, hc, hc'⟩ := exists_smul_eq_zero_of_specializationMap_eq_zero h
      (m := e.inv (1 : W.presheaf.stalk x)) (Subsingleton.elim _ _)
    have hc0 : c = 0 := by
      simpa using congrArg e.hom hc'
    rw [hc0, map_zero] at hc
    exact not_isUnit_zero hc
  exact ⟨⟨e⟩, fun i hi ↦ ModuleCat.subsingleton_of_isZero (hn i hi)⟩

/-- **Definition 9.9 (1)** (`def:pairs`), the integer `m` of an irreducible component: the stalks of
a dualizing complex at the points `x` of codimension at most one are free of rank one over the local
ring and lie in one degree, which is the same at `x` and at the generic point of the component.

Source statement: "Since $\eta$ is a generalization of $\xi$, we have $m^\prime = m$.  In
particular, $m$ depends only on $W_1$.  Thus, the coherent sheaf $\omega_{W_1} :=
\mathcal{H}^m(\omega^\bullet_W|_{W_1})$ is free of rank one at all points of codimension at most
one."

The connected components of the normal scheme `W` are its irreducible components. -/
@[paper Lan26m "def:pairs" "(1, the degree)"]
theorem existsUnique_degree (hω : IsDualizingComplex ω) (η : genericPoints W) :
    ∃! m : ℤ, ∀ x : W, coheight x ≤ 1 → W.componentGenericPoint x = η →
      Module.Free (W.presheaf.stalk x) ((modulesStalkFunctor W x).obj (cohomologySheaf ω m)) ∧
      Module.finrank (W.presheaf.stalk x)
        ((modulesStalkFunctor W x).obj (cohomologySheaf ω m)) = 1 ∧
      ∀ i ≠ m, Subsingleton ((modulesStalkFunctor W x).obj (cohomologySheaf ω i)) := by
  obtain ⟨m, hm⟩ := exists_degree hω η
  refine ⟨m, fun x hx hxη ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨⟨e⟩, h⟩ := hm x hx hxη
    exact ⟨.of_equiv e.toLinearEquiv.symm,
      e.toLinearEquiv.finrank_eq.trans (Module.finrank_self _), h⟩
  · by_contra h
    have h0 := coheight_le_one_of_mem_genericPoints η.2
    have := (hm η.1 h0 (componentGenericPoint_coe η)).2 n h
    exact absurd ((hn η.1 h0 (componentGenericPoint_coe η)).2.1.symm.trans
      Module.finrank_zero_of_subsingleton) one_ne_zero

/-- A dualizing complex has a rational section. -/
theorem nonempty (hω : IsDualizingComplex ω) : Nonempty (RationalSection ω) := by
  choose m hm using exists_degree hω
  have e (η : genericPoints W) :=
    (hm η η.1 (coheight_le_one_of_mem_genericPoints η.2)
      (componentGenericPoint_coe η)).1.some
  refine ⟨⟨m, fun η ↦ (e η).inv (1 : W.presheaf.stalk η.1), fun η h ↦ ?_⟩⟩
  exact one_ne_zero (α := W.presheaf.stalk η.1) ((e η).toLinearEquiv.symm.map_eq_zero_iff.1 h)

/-- The degree of a rational section of a dualizing complex is the degree of the complex at the
points of codimension at most one: there the stalk is free of rank one. -/
theorem nonempty_stalk_iso (hω : IsDualizingComplex ω) (s : RationalSection ω) {x : W}
    (hx : coheight x ≤ 1) :
    Nonempty ((modulesStalkFunctor W x).obj
      (cohomologySheaf ω (s.degree (W.componentGenericPoint x))) ≅
        ModuleCat.of (W.presheaf.stalk x) (W.presheaf.stalk x)) := by
  let η := W.componentGenericPoint x
  obtain ⟨m, hm⟩ := exists_degree hω η
  obtain rfl : s.degree η = m := by
    by_contra h
    have := (hm η.1 (coheight_le_one_of_mem_genericPoints η.2)
      (componentGenericPoint_coe η)).2 _ h
    exact s.ne_zero η (Subsingleton.elim _ _)
  exact (hm x hx rfl).1

/-- The stalks at the points of codimension at most one are generated by one element. -/
theorem exists_span_singleton_eq_top (hω : IsDualizingComplex ω) (s : RationalSection ω) {x : W}
    (hx : coheight x ≤ 1) :
    ∃ g : (modulesStalkFunctor W x).obj (cohomologySheaf ω (s.degree (W.componentGenericPoint x))),
      Submodule.span (W.presheaf.stalk x) {g} = ⊤ := by
  obtain ⟨e⟩ := s.nonempty_stalk_iso hω hx
  refine ⟨e.inv (1 : W.presheaf.stalk x), Submodule.eq_top_iff'.2 fun m ↦
    Submodule.mem_span_singleton.2 ⟨e.hom m, ?_⟩⟩
  rw [← _root_.map_smul]
  refine (congrArg e.inv ?_).trans (e.hom_inv_id_apply m)
  exact mul_one (M := W.presheaf.stalk x) _

/-- A rational section of a dualizing complex generates the stalks at the generic points. -/
theorem span_val_eq_top (hω : IsDualizingComplex ω) (s : RationalSection ω) (η : genericPoints W) :
    Submodule.span (W.presheaf.stalk η.1) {s.val η} = ⊤ := by
  have h := s.exists_span_singleton_eq_top hω (coheight_le_one_of_mem_genericPoints η.2)
  rw [componentGenericPoint_coe] at h
  obtain ⟨g, hg⟩ := h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hg ▸ Submodule.mem_top : s.val η ∈ _)
  have ha0 : a ≠ 0 := fun h0 ↦ s.ne_zero η (by rw [← ha, h0, zero_smul])
  let : Field (W.presheaf.stalk η.1) := (isField_stalk_of_mem_genericPoints η.2).toField
  rw [← ha]
  exact (Submodule.span_singleton_smul_eq ha0.isUnit g).trans hg

/-- **Definition 9.9 (1)** (`def:pairs`), the canonical divisor exists: there is exactly one Weil
divisor whose coefficient at every prime divisor `P` is the order of `s` along `P`, that is the
integer `n` with $s = \pi^n g$ for a uniformizer $\pi$ of the local ring at `P` and a generator `g`
of the stalk of $H^m(\omega)$ at `P`.

Source statement: "Since $s$ generates $\omega_{W_1}$ over a dense open subset, $n_P = 0$ for all
but finitely many $P$." -/
@[paper Lan26m "def:pairs" "(1, existence of the canonical divisor)"]
theorem existsUnique_divisor (hω : IsDualizingComplex ω) (s : RationalSection ω) :
    ∃! K : AlgebraicCycle W ℤ, K.IsWeilDivisor ∧ ∀ x : W, coheight x = 1 →
      IsOrderAt _ x (s.val (W.componentGenericPoint x)) (K x) := by
  classical
  have hcoh (m : ℤ) : (cohomologySheaf ω m).IsCoherent :=
    isCoherent_homology_of_isDualizingComplex hω m
  have hqc (m : ℤ) : (cohomologySheaf ω m).IsQuasicoherent :=
    (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
      (cohomologySheaf ω m)).1
  have h (x : W) : ∃ n : ℤ, (coheight x = 1 → IsOrderAt _ x (s.val (W.componentGenericPoint x)) n) ∧
      (coheight x ≠ 1 → n = 0) := by
    by_cases hx : coheight x = 1
    · obtain ⟨n, hn⟩ := exists_isOrderAt (s.ne_zero (W.componentGenericPoint x))
        (s.exists_span_singleton_eq_top hω hx.le)
      exact ⟨n, fun _ ↦ hn, fun h ↦ absurd hx h⟩
    · exact ⟨0, fun h ↦ absurd h hx, fun _ ↦ rfl⟩
  choose n hn hn' using h
  refine ⟨⟨n, Set.subset_univ _, fun w _ ↦ ?_⟩, ⟨fun x hx ↦ ?_, hn⟩, fun K hK ↦ ?_⟩
  · obtain ⟨t, ht, hfin⟩ := exists_mem_nhds_finite_not_isOrderAt_zero
      (fun η ↦ cohomologySheaf ω (s.degree η)) s.val (s.span_val_eq_top hω) w
    refine ⟨t, ht, hfin.subset fun x ⟨hxt, hx⟩ ↦ ?_⟩
    have hx1 : coheight x = 1 := not_not.1 fun h ↦ hx (hn' x h)
    exact ⟨hxt, hx1, fun h0 ↦ hx ((hn x hx1).unique (s.ne_zero _) h0)⟩
  · exact not_not.1 fun h ↦ hx (hn' x h)
  · ext x
    by_cases hx : coheight x = 1
    · exact (hK.2 x hx).unique (s.ne_zero _) (hn x hx)
    · exact (not_not.1 fun h ↦ hx (hK.1 h)).trans (hn' x hx).symm

end RationalSection

end AlgebraicGeometry
