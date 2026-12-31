/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.LocalRing.ResidueFieldSurjective
public import Preliminaries.CommutativeAlgebra.Regular.MaximalSequence
public import Preliminaries.CommutativeAlgebra.Sequence.Regular.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.AcyclicClosurePrescribed
public import Preliminaries.DividedPowerAlgebra.TateResolution.CoefficientChangeTensor
public import Preliminaries.DividedPowerAlgebra.TateResolution.RegularSequenceQuotient
public import Preliminaries.MoreOnAlgebra.Koszul.QuotientRelations
public import Preliminaries.MoreOnAlgebra.ProjectiveDimension.TorResidueField
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.AcyclicClosureDeviation
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.AcyclicClosureOrder
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.CoefficientChangeTor
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.CompleteIntersectionComplexity
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.MinimalGenerators
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.ProjectiveDimensionAnnihilator

/-!
# Local rings with finitely many deviations are complete intersections

Let `R` be a Noetherian local ring with residue field `k`.  If the deviations $\varepsilon_n(R)$
vanish for all large `n`, then `R` is a complete intersection ([Gul71]).  Hence `R` is a complete
intersection if and only if the Betti numbers of `k` have polynomial growth.

## Main results

* `LocalCompleteIntersection.exists_isAcyclicClosure_extending`: the extension of
  $R\otimes_{R'}F'$ to a minimal algebra resolution.
* `LocalCompleteIntersection.isCompleteIntersectionRing_of_deviation_eq_zero`: `R` is a complete
  intersection if its deviations vanish in large degrees.
* `LocalCompleteIntersection.isCompleteIntersectionRing_iff_hasPolynomialGrowth_bettiNumber`: the
  characterization by the Betti numbers ([Lan26l, Lemma 2.1]).

## References

* [Gul68] T. H. Gulliksen, *A proof of the existence of minimal R-algebra resolutions*.
* [Gul71] T. H. Gulliksen, *A homological characterization of local complete intersections*.
* [Gul80] T. H. Gulliksen, *On the deviations of a local ring*, Theorem 2.3.
* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Lemma 2.1.

## Tags

complete intersection, acyclic closure, deviations, polynomial growth
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing DividedPowers.TateResolution

namespace LocalCompleteIntersection

attribute [local instance] Resolution.ring Resolution.algebra Resolution.graded Resolution.strict
  Resolution.dga Resolution.compatible

/-- A minimal set of generators of the maximal ideal of a regular local ring is a regular sequence
(AxiomMath's `isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay`, Stacks, Tag
00NQ). -/
theorem isRegular_ofFn_of_span_eq_maximalIdeal {Q : Type u} [CommRing Q] [IsRegularLocalRing Q]
    {m : ℕ} (s : Fin m → Q) (hs : Ideal.span (Set.range s) = maximalIdeal Q)
    (hm : m = (maximalIdeal Q).spanFinrank) : RingTheory.Sequence.IsRegular Q (List.ofFn s) :=
  ((IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
    Q).1 (List.ofFn s) ((Ideal.ofList_ofFn s).trans hs) (by simp [hm])).1

/-- The first Koszul homology of a minimal set of generators of the maximal ideal of a regular local
ring vanishes. -/
theorem isH1Regular_of_span_eq_maximalIdeal {Q : Type u} [CommRing Q] [IsRegularLocalRing Q]
    {m : ℕ} (s : Fin m → Q) (hs : Ideal.span (Set.range s) = maximalIdeal Q)
    (hm : m = (maximalIdeal Q).spanFinrank) : Koszul.IsH1Regular s :=
  ((Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular (M := Q)).2.2
    (isRegular_ofFn_of_span_eq_maximalIdeal s hs hm)).isH1Regular

/-- Elements $f_1,\dots,f_c$ of the maximal ideal of a Noetherian local ring are combinations
$f_j=\sum_ia_{ij}s_i$ of a minimal set of generators $s_1,\dots,s_m$ of the maximal ideal. -/
theorem exists_generators_and_coefficients {Q : Type u} [CommRing Q] [IsNoetherianRing Q]
    [IsLocalRing Q] {c : ℕ} (f : Fin c → Q) (hf : ∀ j, f j ∈ maximalIdeal Q) :
    ∃ (s : Fin (maximalIdeal Q).spanFinrank → Q)
      (a : Fin (maximalIdeal Q).spanFinrank → Fin c → Q),
      Ideal.span (Set.range s) = maximalIdeal Q ∧ ∀ j, f j = ∑ i, a i j * s i := by
  obtain ⟨s, hs⟩ := exists_span_range_eq_maximalIdeal Q
  choose a ha using fun j ↦ (Submodule.mem_span_range_iff_exists_fun Q).1 (hs.ge (hf j))
  exact ⟨s, fun i j ↦ a j i, hs, fun j ↦ (ha j).symm⟩

/-- Let $R'\to R$ be a surjection of Noetherian local rings with residue field `k` such that every
element of its kernel is a zero-divisor in $R'$.  Let $F'$ be a Tate resolution of `k` over $R'$,
and let `X` be a minimal Tate resolution of `k` over `R` with finitely many variables which extends
$F'\otimes_{R'}R$ by variables of degree at least two.  Then $R'\to R$ is injective.

These are the steps of the proof of the theorem of [Gul71] from "Every sub-`R`-algebra of `X`
containing `F`" on: $H(F)=\operatorname{Tor}^{R'}(k,R)$ is bounded, so `R` has finite projective
dimension over $R'$, and by [Avr98, Proposition 1.2.7 (2)] the kernel is zero. -/
theorem ker_algebraMap_eq_bot_of_finite {R' R : Type u} [CommRing R'] [IsLocalRing R']
    [IsNoetherianRing R'] [CommRing R] [IsLocalRing R] [Algebra R' R]
    (hR : Function.Surjective (algebraMap R' R))
    (hmax : ∀ x ∈ RingHom.ker (algebraMap R' R), x ∉ nonZeroDivisors R')
    {φ' : MvPolynomial PEmpty.{u + 1} R' →ₐ[R'] ResidueField R}
    {φ : MvPolynomial PEmpty.{u + 1} R →ₐ[R] ResidueField R}
    {T' : Resolution R' (ResidueField R) PEmpty.{u + 1} φ'}
    {T : Resolution R (ResidueField R) PEmpty.{u + 1} φ}
    (hmin : ∀ x, T.differential x ∈ idealSubmodule T.coefficient
      (maximalIdeal (MvPolynomial PEmpty.{u + 1} R)))
    (hfin : Finite (Σ n, T.polynomialIndices n))
    {e : T'.polynomial.Variable ↪ T.polynomial.Variable} {θ : T'.A →+* T.A}
    (hθ : T'.polynomial.IsCoefficientChange T.polynomial
      (MvPolynomial.map (algebraMap R' R)) e θ)
    (hd : ∀ j, θ (T'.differential (T'.polynomial.generator j)) =
      T.differential (T.polynomial.generator (e j)))
    (h1 : ∀ i, T.polynomial.varDegree i = 1 → i ∈ Set.range e) :
    RingHom.ker (algebraMap R' R) = ⊥ := by
  have : IsNoetherianRing R := isNoetherianRing_of_surjective R' R _ hR
  have : Finite T.polynomial.Variable := hfin
  have hφ' : Function.Surjective φ' := fun x ↦ by
    obtain ⟨r, rfl⟩ := (residue_surjective.comp hR) x
    exact ⟨algebraMap R' _ r, φ'.commutes r⟩
  obtain ⟨N, hN⟩ := Resolution.exists_forall_isZero_tor_of_finite (T := T) hmin hφ' hR hθ hd h1
  have : Module.Finite R' R := .of_surjective (Algebra.linearMap R' R) hR
  have hpd := Module.projectiveDimension_ne_top_of_isZero_tor_residueField R N fun p hp ↦
      (hN p hp).of_iso (((Tor (ModuleCat.{u} R') p).obj _).mapIso
        (ResidueField.linearEquivOfSurjective hR).toModuleIso)
  have hann : Module.annihilator R' R = RingHom.ker (algebraMap R' R) := by
    ext r
    rw [Module.mem_annihilator, RingHom.mem_ker]
    exact ⟨fun h ↦ by rw [← mul_one (algebraMap R' R r), ← Algebra.smul_def, h],
      fun h x ↦ by rw [Algebra.smul_def, h, zero_mul]⟩
  rcases Module.annihilator_eq_bot_or_exists_mem_nonZeroDivisors _ hpd with h | ⟨r, hr, hr'⟩
  · rwa [hann] at h
  · exact (hmax r (hann ▸ hr) hr').elim

/-- Let $f_1,\dots,f_c$, $f_j=\sum_ia_{ij}s_i$, be a minimal set of generators of an ideal
$\mathfrak A'$ of a regular local ring `Q`, for a minimal set $s_1,\dots,s_m$ of generators of the
maximal ideal, and let $E'$ be the Koszul complex of the images of the $s_i$ in $R'=Q/\mathfrak A'$.
The classes of the cycles $\sum_ia_{ij}x_i$ form a basis of $H_1(E')$ over the residue field: they
generate it, and they are independent modulo the maximal ideal.

In the proof of the theorem of [Gul71]: "Let $s_1,\dots,s_c$ be cycles representing a basis for the
$k$-module $H_1(E')$." -/
theorem span_toH1_eq_top_and_independent {Q R' : Type u} [CommRing Q] [IsRegularLocalRing Q]
    [CommRing R'] [Algebra Q R'] (hR' : Function.Surjective (algebraMap Q R')) {m c : ℕ}
    (s : Fin m → Q) (hs : Ideal.span (Set.range s) = maximalIdeal Q)
    (hm : m = (maximalIdeal Q).spanFinrank) (w : Fin c → Koszul.liftedRelations R' s)
    (hw : RingHom.ker (algebraMap Q R') = Ideal.span (Set.range fun j ↦ Koszul.seqDual s (w j)))
    (hle : RingHom.ker (algebraMap Q R') ≤ maximalIdeal Q)
    (hind : ∀ r : Fin c → Q, ∑ j, r j * Koszul.seqDual s (w j) ∈
      maximalIdeal Q * RingHom.ker (algebraMap Q R') → ∀ j, r j ∈ maximalIdeal Q) :
    Submodule.span Q (Set.range fun j ↦ Koszul.toH1 R' s (w j)) = ⊤ ∧
      ∀ r : Fin c → Q, ∑ j, r j • Koszul.toH1 R' s (w j) = 0 → ∀ j, r j ∈ maximalIdeal Q :=
  have hreg := isH1Regular_of_span_eq_maximalIdeal s hs hm
  ⟨Koszul.span_range_toH1_eq_top s hR' hreg (hs ▸ hle) w hw.le,
    Koszul.mem_of_sum_smul_toH1_eq_zero s hR' hreg (hs ▸ hle) w (by rwa [hs])⟩

/-- **The extension of `F` to a minimal algebra resolution.**  Let $R'\to R$ be a surjection onto a
Noetherian local ring with residue field `k`.  Let $F'$ be a Tate resolution of `k` over $R'$ with
variables $x_1,\dots,x_m$ of degree one and $y_1,\dots,y_c$ of degree two only, with $\partial
x_i=s_i$ and $\partial y_j=\sum_ia_{ij}x_i$, where the images of the $s_i$ in `R` are a minimal set
of generators of the maximal ideal and those of the cycles $\partial y_j$ in $H_1(E)$ are linearly
independent, `E` being the Koszul complex over `R`.  Then $F=R\otimes_{R'}F'$ extends to a minimal
algebra resolution `X` of `k` over `R`, which is an acyclic closure: there is an injective
homomorphism of differential graded `R`-algebras $F\to X$ which maps the variables to variables,
among them all variables of degree one.

In the proof of the theorem of [Gul71]: "Consider the `R`-algebra $F:=F'\otimes_{R'}R$ which
contains the `R`-algebra `E`.  […] Therefore, by the theorem in [4], `F` can be extended to a
minimal `R`-algebra resolution `X` of `k`."  Here [4] is [Gul68]: Tate's construction, continued
from `F`, gives an algebra `X` with the properties (ii)–(v), and $dX\subseteq\mathfrak mX$ is the
theorem of [Gul68] (`Resolution.IsAcyclicClosure.differential_mem_idealSubmodule`). -/
theorem exists_isAcyclicClosure_extending {R' R : Type u} [CommRing R'] [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] [Algebra R' R] (hR : Function.Surjective (algebraMap R' R))
    {φ' : MvPolynomial PEmpty.{u + 1} R' →ₐ[R'] ResidueField R}
    (T' : Resolution R' (ResidueField R) PEmpty.{u + 1} φ') {m c : ℕ}
    (hT' : ∀ n, 2 ≤ n → IsEmpty (T'.polynomialIndices n))
    (e₀' : Fin m ≃ T'.polynomialIndices 0) (e₁' : Fin c ≃ T'.polynomialIndices 1)
    (s : Fin m → R') (a : Fin m → Fin c → R')
    (h₀' : ∀ i, T'.differential (T'.generator 0 (e₀' i)) = algebraMap R' T'.A (s i))
    (h₁' : ∀ j, T'.differential (T'.generator 1 (e₁' j)) = ∑ i, a i j • T'.generator 0 (e₀' i))
    (hs : Ideal.span (Set.range (algebraMap R' R ∘ s)) = maximalIdeal R)
    (hm : m = (maximalIdeal R).spanFinrank)
    (hcycle : ∀ j, ∑ i, algebraMap R' R (a i j) * algebraMap R' R (s i) = 0)
    (hind : ∀ r : Fin c → R, (fun i ↦ ∑ j, r j * algebraMap R' R (a i j)) ∈
      Koszul.relSpan (algebraMap R' R ∘ s) → ∀ j, r j ∈ maximalIdeal R) :
    ∃ (φ : MvPolynomial PEmpty.{u + 1} R →ₐ[R] ResidueField R)
      (T : Resolution R (ResidueField R) PEmpty.{u + 1} φ)
      (e : T'.polynomial.Variable ↪ T.polynomial.Variable) (θ : T'.A →+* T.A)
      (hθ : T'.polynomial.IsCoefficientChange T.polynomial
        (MvPolynomial.map (algebraMap R' R)) e θ),
      T.IsAcyclicClosure ∧ (∀ i, Finite (T.polynomialIndices i)) ∧
      (∀ x, T.differential x ∈ idealSubmodule T.coefficient
        (maximalIdeal (MvPolynomial PEmpty.{u + 1} R))) ∧
      (∀ j, θ (T'.differential (T'.polynomial.generator j)) =
        T.differential (T.polynomial.generator (e j))) ∧
      (∀ i, T.polynomial.varDegree i = 1 → i ∈ Set.range e) ∧
      Function.Injective (hθ.baseChangeHom fun r ↦ MvPolynomial.map_C _ r) ∧
      ∀ x, hθ.baseChangeHom (fun r ↦ MvPolynomial.map_C _ r) (T'.differential.baseChange R x) =
        T.differential (hθ.baseChangeHom (fun r ↦ MvPolynomial.map_C _ r) x) := by
  obtain ⟨φ, T, hT, hfin, e₀, e₁, h₀, h₁⟩ :=
    exists_isAcyclicClosure_residueField_of_linearIndependent R (algebraMap R' R ∘ s) hs hm
      (fun i j ↦ algebraMap R' R (a i j)) hcycle hind
  obtain ⟨e, θ, hθ, hd, h1⟩ := Resolution.exists_isCoefficientChange_of_indices T' T hT' e₀' e₁'
    e₀ e₁ s a h₀' h₁' h₀ h₁
  refine ⟨φ, T, e, θ, hθ, hT, hfin, hT.differential_mem_idealSubmodule, hd, h1,
    Resolution.injective_baseChangeHom_map hR hθ,
    hθ.baseChangeHom_baseChange_d _ _ _ (hθ.map_d T'.differential T.differential hd)⟩

/-- Let $f_j=\sum_ia_{ij}s_i$ be elements of the kernel $\mathfrak A$ of $Q\to R$ that are
independent modulo $\mathfrak m\mathfrak A$.  Then the images in `R` of the relations
$(a_{1j},\dots,a_{mj})$ are independent modulo the trivial relations of the images of the $s_i$. -/
private theorem mem_maximalIdeal_of_sum_coefficients_mem_relSpan {Q R : Type u} [CommRing Q]
    [IsRegularLocalRing Q] [CommRing R] [IsLocalRing R] [Algebra Q R]
    (hR : Function.Surjective (algebraMap Q R))
    (hI : RingHom.ker (algebraMap Q R) ≤ maximalIdeal Q) {c : ℕ} {f : Fin c → Q}
    (hfI : Ideal.span (Set.range f) ≤ RingHom.ker (algebraMap Q R))
    (hind : ∀ r : Fin c → Q, ∑ j, r j * f j ∈ maximalIdeal Q * RingHom.ker (algebraMap Q R) →
      ∀ j, r j ∈ maximalIdeal Q)
    [Algebra (Q ⧸ Ideal.span (Set.range f)) R] [IsScalarTower Q (Q ⧸ Ideal.span (Set.range f)) R]
    {s : Fin (maximalIdeal Q).spanFinrank → Q} {a : Fin (maximalIdeal Q).spanFinrank → Fin c → Q}
    (hs : Ideal.span (Set.range s) = maximalIdeal Q) (hfa : ∀ j, f j = ∑ i, a i j * s i)
    (r : Fin c → R) (hr : (fun i ↦ ∑ j, r j * algebraMap Q R (a i j)) ∈
      Koszul.relSpan (algebraMap Q R ∘ s)) : ∀ j, r j ∈ maximalIdeal R := by
  let R' := Q ⧸ Ideal.span (Set.range f)
  have hker' : RingHom.ker (algebraMap Q R') = Ideal.span (Set.range f) := Ideal.mk_ker
  have hw (j : Fin c) : Koszul.seqDual s (fun i ↦ a i j) = f j := by
    rw [Koszul.seqDual_apply, hfa]
  let w (j : Fin c) : Koszul.liftedRelations R' s := ⟨fun i ↦ a i j, by
    change Koszul.seqDual s (fun i ↦ a i j) ∈ RingHom.ker (algebraMap Q R')
    rw [hw, hker']
    exact Ideal.subset_span ⟨j, rfl⟩⟩
  have hle : RingHom.ker (algebraMap Q R') ≤ RingHom.ker (algebraMap Q R) := hker'.trans_le hfI
  have hbasis := span_toH1_eq_top_and_independent Ideal.Quotient.mk_surjective s hs rfl w
    (by simpa only [w, hw] using hker') (hle.trans hI) fun r hr ↦
      hind r (Ideal.mul_mono_right hle (by simpa only [w, hw] using hr))
  have hinj : Function.Injective (Koszul.h1Map R' R s) :=
    Koszul.h1Map_injective s Ideal.Quotient.mk_surjective hR
      (isH1Regular_of_span_eq_maximalIdeal s hs rfl) (hI.trans hs.ge) fun x hx hx' ↦ by
        rw [hs] at hx' ⊢
        rw [hker'] at hx ⊢
        obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Q).1 hx
        exact sum_mem fun j _ ↦ Ideal.mul_mem_mul (hind r hx' j) (Ideal.subset_span ⟨j, rfl⟩)
  exact Koszul.mem_maximalIdeal_of_sum_mem_relSpan s hR w hbasis.2 hinj r hr

/-- The images of generators of the maximal ideal of `Q` generate that of a quotient of `Q`. -/
private lemma span_range_algebraMap_eq_maximalIdeal {Q R : Type u} [CommRing Q] [IsLocalRing Q]
    [CommRing R] [IsLocalRing R] [Algebra Q R] (hR : Function.Surjective (algebraMap Q R))
    {ι : Type*} {s : ι → Q} (hs : Ideal.span (Set.range s) = maximalIdeal Q) :
    Ideal.span (Set.range (algebraMap Q R ∘ s)) = maximalIdeal R :=
  (Set.range_comp (algebraMap Q R) s ▸ Ideal.map_span (algebraMap Q R) _).symm.trans
    (by rw [hs, map_maximalIdeal_of_surjective _ hR])

/-- Let $Q\to R$ be a surjection from a regular local ring whose kernel $\mathfrak A$ lies in the
square of the maximal ideal, with $\varepsilon_n(R)=0$ for all large `n`.  Let $a_1,\dots,a_c$ be a
regular sequence in $\mathfrak A$, independent modulo $\mathfrak m\mathfrak A$, such that every
element of $\mathfrak A$ is a zero-divisor in $Q/(a_1,\dots,a_c)$.  Then $Q/(a_1,\dots,a_c)\to R$ is
injective. -/
private theorem ker_algebraMap_quotient_eq_bot {Q R : Type u} [CommRing Q]
    [IsRegularLocalRing Q] [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Algebra Q R]
    (hR : Function.Surjective (algebraMap Q R))
    (hker : RingHom.ker (algebraMap Q R) ≤ maximalIdeal Q ^ 2)
    (hε : ∃ N, ∀ n ≥ N, deviation R n = 0) {c : ℕ} {f : Fin c → Q}
    (hf : RingTheory.Sequence.IsRegular Q (List.ofFn f))
    (hfI : Ideal.span (Set.range f) ≤ RingHom.ker (algebraMap Q R))
    (hind : ∀ r : Fin c → Q, ∑ j, r j * f j ∈ maximalIdeal Q * RingHom.ker (algebraMap Q R) →
      ∀ j, r j ∈ maximalIdeal Q)
    (hmax : ∀ x ∈ RingHom.ker (algebraMap Q R), Ideal.Quotient.mk (Ideal.span (Set.range f)) x ∉
      nonZeroDivisors (Q ⧸ Ideal.span (Set.range f)))
    [Algebra (Q ⧸ Ideal.span (Set.range f)) R] [IsScalarTower Q (Q ⧸ Ideal.span (Set.range f)) R] :
    RingHom.ker (algebraMap (Q ⧸ Ideal.span (Set.range f)) R) = ⊥ := by
  have hI : RingHom.ker (algebraMap Q R) ≤ maximalIdeal Q := le_maximalIdeal (RingHom.ker_ne_top _)
  let R' := Q ⧸ Ideal.span (Set.range f)
  have hQ (x : Q) : algebraMap R' R (algebraMap Q R' x) = algebraMap Q R x :=
    (IsScalarTower.algebraMap_apply Q R' R x).symm
  have hR' : Function.Surjective (algebraMap R' R) := Function.Surjective.of_comp
    (g := algebraMap Q R') (by rwa [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq])
  have : Nontrivial R' := hR'.nontrivial
  have : IsLocalRing R' := .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  obtain ⟨s, a, hs, hfa⟩ := exists_generators_and_coefficients f fun j ↦
    hI (hfI (Ideal.subset_span ⟨j, rfl⟩))
  have hS : Function.Surjective (algebraMap Q (ResidueField R)) := residue_surjective.comp hR
  obtain ⟨φ', T', e₀', e₁', hempty, h₀', h₁'⟩ := exists_resolution_of_isRegular
    (R := R') (S := ResidueField R) s f a (isRegular_ofFn_of_span_eq_maximalIdeal s hs rfl) hf hfa
    Ideal.Quotient.mk_surjective Ideal.mk_ker hS (by
      rw [hs]; exact eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hS))
  have hmR := map_maximalIdeal_of_surjective _ hR
  obtain ⟨φ, T, e, θ, hθ, hT, hfin, hmin, hd, h1, -, -⟩ :=
    exists_isAcyclicClosure_extending hR' T' hempty e₀' e₁' (fun i ↦ algebraMap Q R' (s i))
      (fun i j ↦ algebraMap Q R' (a i j)) h₀' h₁'
    (by simpa only [Function.comp_def, hQ] using
      span_range_algebraMap_eq_maximalIdeal hR hs)
    (le_antisymm (DCAG.spanFinrank_maximalIdeal_le_of_ker_le_sq _ hR hker)
      (hmR ▸ Ideal.spanFinrank_map_le_of_fg _ (IsNoetherian.noetherian _)))
    (fun j ↦ by simpa only [hQ, ← map_mul, ← map_sum, ← hfa] using
      RingHom.mem_ker.1 (hfI (Ideal.subset_span (Set.mem_range_self j))))
    (by simpa only [Function.comp_def, hQ] using
      mem_maximalIdeal_of_sum_coefficients_mem_relSpan hR hI hfI hind hs hfa)
  exact ker_algebraMap_eq_bot_of_finite hR'
    (Ideal.Quotient.mk_surjective.forall.2 fun x hx ↦ hmax x ((hQ x).symm.trans hx)) hmin
    (hT.finite_iff_eventually_deviation_eq_zero.2 hε) hθ hd h1

/-- Let $Q\to R$ be a surjection from a regular local ring onto a local ring, whose kernel lies in
the square of the maximal ideal.  If $\varepsilon_n(R)=0$ for all large `n`, the kernel is generated
by a regular sequence.

This is the proof of the theorem of [Gul71] for a quotient `R` of a regular local ring, in the order
of the source: the maximal regular sequence $a_1,\dots,a_c$ in the kernel, $R'=Q/(a_1,\dots,a_c)$,
the cycles $s_1,\dots,s_c$, the resolution $F'$ of `k` over $R'$, the algebra $F=F'\otimes_{R'}R$,
and its extension `X`, which has finitely many variables by [Avr98, Theorem 7.1.3]. -/
theorem exists_isRegular_ofList_eq_ker_of_deviation_eq_zero {Q R : Type u} [CommRing Q]
    [IsRegularLocalRing Q] [CommRing R] [IsLocalRing R] [Algebra Q R]
    (hR : Function.Surjective (algebraMap Q R))
    (hker : RingHom.ker (algebraMap Q R) ≤ maximalIdeal Q ^ 2)
    (hε : ∃ N, ∀ n ≥ N, deviation R n = 0) :
    ∃ rs : List Q, RingTheory.Sequence.IsRegular Q rs ∧
      Ideal.ofList rs = RingHom.ker (algebraMap Q R) := by
  have : IsNoetherianRing R := isNoetherianRing_of_surjective Q R _ hR
  have hI : RingHom.ker (algebraMap Q R) ≤ maximalIdeal Q := le_maximalIdeal (RingHom.ker_ne_top _)
  obtain ⟨c, f, hf, hfI, hind, hmax⟩ :=
    RingTheory.Sequence.exists_isRegular_forall_notMem_nonZeroDivisors _ hI
  refine ⟨List.ofFn f, hf, (Ideal.ofList_ofFn f).trans ?_⟩
  let _ : Algebra (Q ⧸ Ideal.span (Set.range f)) R :=
    (Ideal.Quotient.lift _ (algebraMap Q R) hfI).toAlgebra
  have : IsScalarTower Q (Q ⧸ Ideal.span (Set.range f)) R := .of_algebraMap_eq fun _ ↦ rfl
  refine le_antisymm hfI fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.1 ?_
  have hx : Ideal.Quotient.mk (Ideal.span (Set.range f)) x ∈
    RingHom.ker (algebraMap (Q ⧸ Ideal.span (Set.range f)) R) := hx
  rwa [ker_algebraMap_quotient_eq_bot hR hker hε hf hfI hind hmax, Ideal.mem_bot] at hx

/-- **Theorem** ([Gul71]).  Let `R` be a Noetherian local ring.  If $\varepsilon_n(R)=0$ for all
large `n`, then `R` is a complete intersection.

Source statement: "If $\varepsilon_q(R)=0$ for all sufficiently large $q$, then $R$ is a local
complete intersection."

The deviations are defined by the product decomposition of the Poincaré series, as in the source;
the source numbers them from zero, so that its $\varepsilon_q(R)$ is `deviation R (q + 1)`.
Complete intersections are AxiomMath's (Stacks, Tag 09Q3). -/
@[paper Gul71 "Theorem"]
theorem isCompleteIntersectionRing_of_deviation_eq_zero (R : Type u) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hε : ∃ N, ∀ n ≥ N, deviation R n = 0) :
    IsCompleteIntersectionRing R := by
  obtain ⟨Q, _, _, f, hf, hrank⟩ := exists_isRegularLocalRing_surjective_spanFinrank_maximalIdeal_eq
    (AdicCompletion (maximalIdeal R) R)
  let _ : Algebra Q (AdicCompletion (maximalIdeal R) R) := f.toAlgebra
  exact ⟨Q, _, ‹_›, f, hf, hf.isLocalHom, exists_isRegular_ofList_eq_ker_of_deviation_eq_zero hf
    (DCAG.RegularLocalRing.SpanFinrank.ker_le_maximalIdeal_sq_of_surjective_of_spanFinrank_eq
      f hf hrank) (by simpa only [deviation_adicCompletion] using hε)⟩

/-- **[Gul80, Theorem 2.3], (iii) implies (i).**  A Noetherian local ring is a complete intersection
if the Betti numbers of its residue field have polynomial growth.

Source statement: "The following statements are equivalent (i) $R$ is a local complete intersection,
(ii) all finitely generated $R$-modules have polynomial growth, (iii) $R/\mathfrak m$ has polynomial
growth." -/
@[paper Gul80 "2.3" "(iii) implies (i)"]
theorem isCompleteIntersectionRing_of_hasPolynomialGrowth_bettiNumber
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (h : HasPolynomialGrowth (bettiNumber R (ResidueField R))) : IsCompleteIntersectionRing R := by
  obtain ⟨φ, T, hT, hfin⟩ := exists_isAcyclicClosure_residueField R
  exact isCompleteIntersectionRing_of_deviation_eq_zero R
    (hT.finite_iff_eventually_deviation_eq_zero.1 (hT.finite_of_hasPolynomialGrowth h))

/-- **Lemma 2.1** (`lem:gulliksen`).  A Noetherian local ring is a complete intersection if and only
if the Betti numbers of its residue field have polynomial growth.

Source statement: "A Noetherian local ring $R$ with residue field $\kappa$ is a complete
intersection if, and only if, the Betti numbers of $\kappa$ over $R$ have polynomial growth."

Complete intersections are AxiomMath's `LocalCompleteIntersection.IsCompleteIntersectionRing`
(Stacks, Tag 09Q3), the Betti numbers are `IsLocalRing.bettiNumber`, the lengths of
$\operatorname{Ext}^n_R(\kappa, \kappa)$, which are finite
(`IsLocalRing.isFiniteLength_ext_residueField`), and polynomial growth is
`HasPolynomialGrowth`. -/
@[paper Lan26l "lem:gulliksen"]
theorem isCompleteIntersectionRing_iff_hasPolynomialGrowth_bettiNumber
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    IsCompleteIntersectionRing R ↔ HasPolynomialGrowth (bettiNumber R (ResidueField R)) :=
  ⟨hasPolynomialGrowth_bettiNumber_of_isCompleteIntersectionRing R,
    isCompleteIntersectionRing_of_hasPolynomialGrowth_bettiNumber R⟩

end LocalCompleteIntersection
