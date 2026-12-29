/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardUFD/ProjectiveSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Preliminaries.ModulesOnSites.Sheaf.TensorConstructionsAgree
public import SchemeTheory.Divisors.TwistDegreeOne
public import SchemeTheory.Divisors.NormInvertible.TensorPowerGenerator
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistDegreeOneCover.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveChart.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.MoreOnAlgebra.PicardUFD.Affine
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.RingTheory.Localization.NumDen
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.StructureSheaf
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.SymmetricAway.DegreeOneChart

/-!
# Units on the standard charts and their overlaps in projective space

Grade `R[T₀, …, Tₙ]` by total degree, with `R` a domain. On the standard chart `D₊(Tᵢ)` of
`Proj R[T₀, …, Tₙ]` the ring of functions is a polynomial ring in `n` variables over `R`, so its
units are exactly the units of `R`; on an overlap `D₊(Tᵢ) ∩ D₊(Tⱼ) = D₊(TᵢTⱼ)` the ratio
`Tⱼ / Tᵢ` becomes invertible and the units become `R\* × (Tⱼ / Tᵢ)ᶻ`. This file proves both,
together with the ring-theoretic statement they rest on: in a localization `A[1/p]` of a domain
at a prime element, every unit is a unit of `A` times an integer power of `p`, and the integer is
determined.

## Main results

* `DCAG.PicardUFD.bijective_smul_trivializingFun`: multiplication by the trivializing section
  `f ^ m` of `𝒪(m)` is bijective on every open of `D₊(f)`, for `f` of degree one, with the twist
  degree `m` rather than `m * (1 : ℕ)`.
* `DCAG.PicardUFD.twistChartGenerator` and `DCAG.PicardUFD.chartGenerator`: the local
  generator `Tᵢ ^ m` of `𝒪(m)` on the standard chart `D₊(Tᵢ)`, and the local generator of an
  arbitrary invertible sheaf there.
* `DCAG.PicardUFD.generatorRatioUnit_twistChartGenerator`: **the Čech `1`-cocycle of `𝒪(m)`
  for the standard covering is `(Tᵢ / Tⱼ) ^ m`.**
* `DCAG.PicardUFD.twistPicardHom`: the homomorphism `ℤ ⟶ Pic(ℙⁿ_R)`, `m ↦ 𝒪(m)`, of
  Tag 0BXJ.
* `DCAG.PicardUFD.twistPicardHom_injective`: **that homomorphism is injective** for `R` a
  domain and `0 < n`.
* `DCAG.PicardUFD.exists_iso_twistingSheaf`: **every invertible module on the projective line
  over a unique factorization domain is a twist `𝒪(m)`**, and
  `DCAG.PicardUFD.twistPicardHom_surjective`: **the homomorphism is surjective for `n = 1`**,
  hence bijective there by `DCAG.PicardUFD.twistPicardHom_bijective`.
* `DCAG.SheafOfModules.isoOfTransitionEqPair`: two modules with local generators on a
  two-element covering family and the same transition unit over the single overlap are
  isomorphic, and `DCAG.SheafOfModules.generatorSmulUnit`: a unit multiple of a local
  generator is a local generator.
* `DCAG.PicardUFD.exists_eq_restrict_mul_overlapRatioUnit`: every invertible function on an
  overlap `D₊(TᵢTⱼ)` is the restriction of an invertible function on `D₊(Tᵢ)` times the
  transition unit of a twist.

## Implementation notes

The chart ring is `DCAG.ProjectiveChart.ChartRing R n i`, Mathlib's degree-zero homogeneous
localization at `Tᵢ`, identified with `R[Y₁, …, Yₙ]` by
`DCAG.ProjectiveChart.chartRingEquiv`, which carries the `j`-th variable to the ratio
`T_{σ j} / Tᵢ`. Primality of a ratio is therefore primality of a variable, transported along
that isomorphism, and the unit group of a chart is the unit group of a polynomial ring over a
reduced ring, `MvPolynomial.isUnit_iff_eq_C_of_isReduced`.

That the overlap ring is a localization of the chart ring at the ratio is Mathlib's
`HomogeneousLocalization.Away.isLocalization_mul`, whose distinguished element
`HomogeneousLocalization.Away.isLocalizationElem` is literally
`DCAG.ProjectiveChart.ratio`; the algebra structure it localizes along is the chart
restriction `HomogeneousLocalization.awayMap`, so no comparison of localization models is
needed.

The trivializing section of `𝒪(m)` on `D₊(Tᵢ)` is stated at the twist degree `m` and not at
`m * ((1 : ℕ) : ℤ)`, which is the degree Tag 01MS produces. The two are propositionally but not
definitionally equal — `Nat.mul` recurses on its second argument — and a transport along that
equality is an equality of *sheaves*, through which a transition unit cannot be computed. So the
whole fraction calculus of
`library/SchemeTheory/ConstructionsOfSchemes/ProjTrivialization/Basic.lean` is rerun here at degree
`m`
(`DCAG.PicardUFD.exists_isFraction_of_mem_degree_one` onwards); only
`DCAG.AlgebraicGeometry.ProjTrivialization.eq_of_val_mul_eq`, which never mentions the twist
degree, is reused verbatim.

The transition unit `(Tᵢ / Tⱼ) ^ m` is built as the single homogeneous fraction
`Tᵢ^{m⁺} Tⱼ^{m⁻} / (Tᵢ^{m⁻} Tⱼ^{m⁺})`, whose numerator and denominator both have degree
`m⁺ + m⁻`; it is therefore a section of the structure sheaf on any open inside both charts, and
the ratio law is a one-line cross-multiplication rather than a passage through the overlap ring.

Injectivity is proved at a single point rather than over the overlap ring. A trivialization of
`𝒪(m)` exhibits the transition unit `(Tᵢ / Tⱼ) ^ m` as a ratio of invertible functions on the two
charts (`DCAG.PicardUFD.exists_isUnit_mul_generatorRatioUnit`), those functions are units of
`R` (`DCAG.PicardUFD.exists_eq_sectionsChartEquiv_C_of_isUnit`), and evaluating at the generic
point `DCAG.PicardUFD.zeroPoint` — the zero ideal, which is prime because `R` is a domain and
lies on every chart — turns the identity into an equation between monomials of `R[T₀, …, Tₙ]`.
So only `IsDomain R` is used, and only the surjectivity of the chart identification at one
point, not its compatibility with restriction.

Tag 0BXJ is stated here with the hypothesis `0 < n`. The source states no restriction, but at
`n = 0` the map `m ↦ 𝒪(m)` is the zero map into the Picard group of
`ℙ⁰_R = Proj R[T₀] ≅ Spec R`, which is trivial for a unique factorization domain, so the map is
not injective. The hypothesis is exactly what supplies two distinct coordinates, which is where
the monomial identity above becomes a constraint on `m`.

Surjectivity is proved here by the two-chart route, available at `n = 1`. An
invertible module is trivial on each standard chart by Tag 0BDA, so it is described by the single
transition unit of `DCAG.PicardUFD.chartGenerator` on the one overlap; that unit is a unit of
the chart ring times an integer power of the ratio by
`DCAG.PicardUFD.exists_eq_unit_mul_ratio_zpow`, read on sections through
`DCAG.PicardUFD.sectionsInfEquiv_algebraMap`; rescaling the generator on `D₊(T₀)` by the chart
unit (`DCAG.SheafOfModules.generatorSmulUnit`) leaves exactly the transition unit of a twist,
and `DCAG.SheafOfModules.isoOfTransitionEqPair` glues that comparison back to an isomorphism of
modules.

Surjectivity for an arbitrary `n`, and with it the isomorphism `ℤ ≃+ Pic(ℙⁿ_R)` of Tag 0BXJ, is
in `StacksFrontier/AlgebraicGeometry/PicardUFD/ProjectiveSpaceCocycle.lean`: it runs the cocycle
argument over all `n + 1` charts on top of the overlap-unit calculus of this file, comparing the
exponents of the ratios on the triple overlaps. The `n = 1` case here is the one in which there
are no triple overlaps to compare.

## References

* [Stacks Project, Tag 0BXJ](https://stacks.math.columbia.edu/tag/0BXJ)
* [Stacks Project, Tag 01NG](https://stacks.math.columbia.edu/tag/01NG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.PicardUFD

/-! ### The standard charts of projective space -/

section Charts

open DCAG.ProjectiveChart MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] {n : ℕ}

/-! ### The overlap of two standard charts -/

/-- A power of a homogeneous coordinate is homogeneous of that degree. -/
theorem pow_X_mem_degree (i : Fin (n + 1)) (p : ℕ) :
    (MvPolynomial.X i ^ p : MvPolynomial (Fin (n + 1)) R) ∈
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R p := by
  simpa using DCAG.AlgebraicGeometry.ProjTrivialization.pow_toNat_mem
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X_mem_degree_one R i) p

/-- A monomial in two homogeneous coordinates is homogeneous of the total degree. -/
theorem X_pow_mul_X_pow_mem {p q N : ℕ} (hN : p + q = N) (i j : Fin (n + 1)) :
    (MvPolynomial.X i ^ p * MvPolynomial.X j ^ q : MvPolynomial (Fin (n + 1)) R) ∈
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R N := by
  subst hN
  exact SetLike.mul_mem_graded (pow_X_mem_degree R i p) (pow_X_mem_degree R j q)

end Charts

/-! ### Sections of a twist on a standard chart, at the twist degree on the nose -/

section DegreeOneSections

open DCAG.AlgebraicGeometry.ProjTrivialization TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

universe w

variable {S : Type u} [CommRing S] {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮] {f : S}

/-- Two fractions are equal when their numerators and denominators cross-multiply equally. -/
private theorem mk_eq_mk_of_mul_eq {M : Type*} [CommMonoid M] {T : Submonoid M} {a c : M}
    {b d : T} (h : (d : M) * a = b * c) : Localization.mk a b = Localization.mk c d :=
  Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq h)

/-- **Locally on `D₊(f)`, with `f` of degree one, a section of `𝒪(m)` is the trivializing value
`f ^ m` times a fraction of equal degrees.** This is
`DCAG.AlgebraicGeometry.ProjTrivialization.exists_isFraction_of_mem` at `d = 1`, with the twist
degree `m` rather than `m * (1 : ℕ)`, so that no transport enters the sections it speaks of. -/
theorem exists_isFraction_of_mem_degree_one (hf : f ∈ 𝒮 1) (m : ℤ)
    {W : Opens (ProjectiveSpectrum.top 𝒮)} (hW : W ≤ ProjectiveSpectrum.basicOpen 𝒮 f)
    (a : moduleSections 𝒮 (twistGrading 𝒮 m) W) (x : W) :
    ∃ (V : Opens (ProjectiveSpectrum.top 𝒮)) (_ : x.1 ∈ V) (i : V ⟶ W) (N : ℕ) (u v : S)
      (_ : u ∈ 𝒮 N) (_ : v ∈ 𝒮 N) (hv : ∀ y : V, v ∉ y.1.asHomogeneousIdeal),
      ∀ y : V, Localization.mk u ⟨v, hv y⟩ * trivializingFun 𝒮 m hW (i y) = a.1 (i y) := by
  obtain ⟨V, hxV, i, k, num, den, hnum, hden, hnin, heq⟩ := a.2 x
  refine ⟨V, hxV, i, k + m.toNat, num * f ^ (-m).toNat, den * f ^ m.toNat,
    mul_pow_mem_of_mem_integerGrading 𝒮 hf hnum (by push_cast; omega),
    SetLike.mul_mem_graded hden (by simpa using pow_toNat_mem 𝒮 hf m.toNat),
    fun y => y.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem (hnin y)
      (y.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hW (i y).2) _), fun y => ?_⟩
  have hy : a.1 (i y) = Localization.mk num ⟨den, hnin y⟩ := heq y
  rw [trivializingFun, Localization.mk_mul, hy]
  exact mk_eq_mk_of_mul_eq (by simp only [Submonoid.coe_mul]; ring)

/-- Pointwise, every section of `𝒪(m)` on an open of `D₊(f)` is the trivializing value `f ^ m`
times an element of the local ring. -/
theorem exists_val_mul_eq_degree_one (hf : f ∈ 𝒮 1) (m : ℤ)
    {W : Opens (ProjectiveSpectrum.top 𝒮)} (hW : W ≤ ProjectiveSpectrum.basicOpen 𝒮 f)
    (a : moduleSections 𝒮 (twistGrading 𝒮 m) W) (x : W) :
    ∃ ρ : HomogeneousLocalization.AtPrime 𝒮 x.1.asHomogeneousIdeal.toIdeal,
      HomogeneousLocalization.val ρ * trivializingFun 𝒮 m hW x = a.1 x := by
  obtain ⟨V, hxV, i, N, u, v, hu, hv, hvn, heq⟩ :=
    exists_isFraction_of_mem_degree_one 𝒮 hf m hW a x
  exact ⟨HomogeneousLocalization.mk ⟨N, ⟨u, hu⟩, ⟨v, hv⟩, hvn ⟨x.1, hxV⟩⟩, heq ⟨x.1, hxV⟩⟩

/-- **Multiplication by the trivializing section `f ^ m` is a bijection
`Γ(W, 𝒪) → Γ(W, 𝒪(m))`** on every open `W` of the standard chart `D₊(f)` of a degree-one
element `f`. The section is supplied together with the identification of its value, so that the
twist degree is `m` on the nose and no transport along `m * (1 : ℕ) = m` is involved. -/
theorem bijective_smul_trivializingFun (hf : f ∈ 𝒮 1) (m : ℤ)
    {W : Opens (ProjectiveSpectrum.top 𝒮)} (hW : W ≤ ProjectiveSpectrum.basicOpen 𝒮 f)
    (s : moduleSections 𝒮 (twistGrading 𝒮 m) W) (hs : s.1 = trivializingFun 𝒮 m hW) :
    Function.Bijective
      (fun r : (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj.obj (op W) => r • s) := by
  have hval : ∀ (r : (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj.obj (op W)) (x : W),
      (r • s).1 x = HomogeneousLocalization.val (r.1 x) * trivializingFun 𝒮 m hW x :=
    fun r x => congrArg (fun z => HomogeneousLocalization.val (r.1 x) * z)
      (congrFun hs x)
  refine ⟨fun r r' h => Subtype.ext (funext fun x => eq_of_val_mul_eq 𝒮 m hW x <|
    (hval r x).symm.trans ((congrFun (congrArg Subtype.val h) x).trans (hval r' x))), fun a => ?_⟩
  choose ρ hρ using exists_val_mul_eq_degree_one 𝒮 hf m hW a
  have hmem : (ProjectiveSpectrum.StructureSheaf.isLocallyFraction 𝒮).pred ρ := by
    intro x
    obtain ⟨V, hxV, i, N, u, v, hu, hv, hvn, heq⟩ :=
      exists_isFraction_of_mem_degree_one 𝒮 hf m hW a x
    refine ⟨V, hxV, i, N, ⟨u, hu⟩, ⟨v, hv⟩, hvn, fun y => eq_of_val_mul_eq 𝒮 m hW (i y) ?_⟩
    rw [hρ, HomogeneousLocalization.val_mk]
    exact (heq y).symm
  exact ⟨⟨ρ, hmem⟩, Subtype.ext (funext fun x => (hval _ x).trans (hρ x))⟩

end DegreeOneSections

/-! ### Local generators on the standard charts -/

section Generators

open DCAG.ProjectiveChart DCAG.SheafOfModules TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

variable (R : Type u) [CommRing R] {n : ℕ}

/-- The fraction `Tᵢ ^ m` is a section of `𝒪(m)` on every open of the standard chart `D₊(Tᵢ)`,
with the twist degree written as `m` rather than as `m * (1 : ℕ)`. This is
`DCAG.AlgebraicGeometry.ProjTrivialization.trivializingFun_mem` at `d = 1`, restated so that
no transport along `m * ((1 : ℕ) : ℤ) = m` enters the sections it describes. -/
theorem trivializingFun_mem_degree_one (m : ℤ) (i : Fin (n + 1))
    {W : Opens (ProjectiveSpectrum.top (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))}
    (hW : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)) :
    DCAG.AlgebraicGeometry.ProjTrivialization.trivializingFun
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m hW ∈
      moduleSections (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (twistGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m) W := by
  intro x
  refine ⟨W, x.2, 𝟙 _, (-m).toNat, MvPolynomial.X i ^ m.toNat,
    MvPolynomial.X i ^ (-m).toNat, ?_, pow_X_mem_degree R i _,
    fun y => y.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hW y.2) _, fun _ => rfl⟩
  change (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) ^ m.toNat ∈
    integerGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      ((((-m).toNat : ℕ) : ℤ) + m)
  rw [show ((((-m).toNat : ℕ) : ℤ) + m) = ((m.toNat : ℕ) : ℤ) by omega]
  exact DCAG.AlgebraicGeometry.ProjTrivialization.mem_integerGrading_natCast _
    (pow_X_mem_degree R i _)

/-- The trivializing section `Tᵢ ^ m` of `𝒪(m)` over an open of the standard chart `D₊(Tᵢ)`,
at twist degree `m` on the nose. -/
def trivializingSectionDegreeOne (m : ℤ) (i : Fin (n + 1))
    {W : Opens (ProjectiveSpectrum.top (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))}
    (hW : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)) :
    moduleSections (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      (twistGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m) W :=
  ⟨DCAG.AlgebraicGeometry.ProjTrivialization.trivializingFun
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m hW,
    trivializingFun_mem_degree_one R m i hW⟩

/-- **The twisting sheaf `𝒪(m)` has a local generator on every standard chart `D₊(Tᵢ)` of
projective `n`-space**, namely the trivializing section `Tᵢ ^ m`. -/
def twistChartGenerator (m : ℤ) (i : Fin (n + 1)) :
    GeneratorSections
      (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).toRingedSpace
      (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m)
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)) :=
  ⟨trivializingSectionDegreeOne R m i le_rfl,
    fun _ h => bijective_smul_trivializingFun _ (X_mem_degree_one R i) m (h.trans le_rfl) _ rfl⟩

/-! ### The transition units of the twisting sheaves -/

/-- The fraction `Tᵢ ^ m / Tⱼ ^ m`, written with numerator and denominator of the common degree
`m⁺ + m⁻`, as an element of the local ring at a point where both coordinates are invertible. -/
def ratioFun (m : ℤ) (i j : Fin (n + 1))
    {W : Opens (ProjectiveSpectrum.top (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))}
    (hWi : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i))
    (hWj : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j)) (x : W) :
    HomogeneousLocalization.AtPrime (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      x.1.asHomogeneousIdeal.toIdeal :=
  HomogeneousLocalization.mk
    ⟨m.toNat + (-m).toNat,
      ⟨MvPolynomial.X i ^ m.toNat * MvPolynomial.X j ^ (-m).toNat,
        X_pow_mul_X_pow_mem R rfl i j⟩,
      ⟨MvPolynomial.X i ^ (-m).toNat * MvPolynomial.X j ^ m.toNat,
        X_pow_mul_X_pow_mem R (Nat.add_comm _ _) i j⟩,
      x.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem
        (x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hWi x.2) _)
        (x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hWj x.2) _)⟩

/-- The fraction `Tᵢ ^ m / Tⱼ ^ m` is a section of the structure sheaf: it is a single
homogeneous fraction of equal numerator and denominator degrees. -/
theorem ratioFun_mem (m : ℤ) (i j : Fin (n + 1))
    {W : Opens (ProjectiveSpectrum.top (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))}
    (hWi : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i))
    (hWj : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j)) :
    (ProjectiveSpectrum.StructureSheaf.isLocallyFraction
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).pred (ratioFun R m i j hWi hWj) :=
  fun x => ⟨W, x.2, 𝟙 _, m.toNat + (-m).toNat,
    ⟨MvPolynomial.X i ^ m.toNat * MvPolynomial.X j ^ (-m).toNat,
      X_pow_mul_X_pow_mem R rfl i j⟩,
    ⟨MvPolynomial.X i ^ (-m).toNat * MvPolynomial.X j ^ m.toNat,
      X_pow_mul_X_pow_mem R (Nat.add_comm _ _) i j⟩,
    (fun y => y.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem
      (y.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hWi y.2) _)
      (y.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hWj y.2) _)), fun _ => rfl⟩

/-- The section `Tᵢ ^ m / Tⱼ ^ m` of the structure sheaf of projective `n`-space, on an open
contained in both standard charts `D₊(Tᵢ)` and `D₊(Tⱼ)`. -/
def ratioSection (m : ℤ) (i j : Fin (n + 1))
    {W : Opens (ProjectiveSpectrum.top (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))}
    (hWi : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i))
    (hWj : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j)) :
    (ProjectiveSpectrum.Proj.structureSheaf
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).obj.obj (op W) :=
  ⟨ratioFun R m i j hWi hWj, ratioFun_mem R m i j hWi hWj⟩

/-- The two fractions `Tᵢ ^ m / Tⱼ ^ m` and `Tⱼ ^ m / Tᵢ ^ m` are inverse in the local ring. -/
theorem ratioFun_mul (m : ℤ) (i j : Fin (n + 1))
    {W : Opens (ProjectiveSpectrum.top (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))}
    (hWi : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i))
    (hWj : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j))
    (x : W) :
    ratioFun R m i j hWi hWj x * ratioFun R m j i hWj hWi x = 1 := by
  refine HomogeneousLocalization.val_injective _ ?_
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one, ratioFun, ratioFun,
    HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk, Localization.mk_mul,
    ← Localization.mk_one]
  exact mk_eq_mk_of_mul_eq (by simp only [Submonoid.coe_mul, Submonoid.coe_one, one_mul]; ring)

/-- The two fractions `Tᵢ ^ m / Tⱼ ^ m` and `Tⱼ ^ m / Tᵢ ^ m` are inverse to one another. -/
theorem ratioSection_mul (m : ℤ) (i j : Fin (n + 1))
    {W : Opens (ProjectiveSpectrum.top (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))}
    (hWi : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i))
    (hWj : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j)) :
    ratioSection R m i j hWi hWj * ratioSection R m j i hWj hWi = 1 :=
  Subtype.ext (funext fun x => ratioFun_mul R m i j hWi hWj x)

/-- The unit `(Tᵢ / Tⱼ) ^ m` of the ring of functions on an open contained in both standard
charts `D₊(Tᵢ)` and `D₊(Tⱼ)`. -/
def ratioUnit (m : ℤ) (i j : Fin (n + 1))
    {W : Opens (ProjectiveSpectrum.top (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))}
    (hWi : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i))
    (hWj : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j)) :
    ((ProjectiveSpectrum.Proj.structureSheaf
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).obj.obj (op W))ˣ :=
  ⟨ratioSection R m i j hWi hWj, ratioSection R m j i hWj hWi,
    ratioSection_mul R m i j hWi hWj, ratioSection_mul R m j i hWj hWi⟩

/-- The fraction `Tᵢ ^ m / Tⱼ ^ m` carries the trivializing value `Tⱼ ^ m` of `𝒪(m)` to the
trivializing value `Tᵢ ^ m`. -/
theorem ratioFun_mul_trivializingFun (m : ℤ) (i j : Fin (n + 1))
    {W : Opens (ProjectiveSpectrum.top (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))}
    (hWi : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i))
    (hWj : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j))
    (x : W) :
    HomogeneousLocalization.val (ratioFun R m i j hWi hWj x) *
        DCAG.AlgebraicGeometry.ProjTrivialization.trivializingFun
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m hWj x =
      DCAG.AlgebraicGeometry.ProjTrivialization.trivializingFun
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m hWi x := by
  rw [ratioFun, HomogeneousLocalization.val_mk,
    DCAG.AlgebraicGeometry.ProjTrivialization.trivializingFun,
    DCAG.AlgebraicGeometry.ProjTrivialization.trivializingFun, Localization.mk_mul]
  exact mk_eq_mk_of_mul_eq (by simp only [Submonoid.coe_mul]; ring)

/-- **The transition unit of the trivializing sections `Tᵢ ^ m` and `Tⱼ ^ m` of `𝒪(m)` is
`(Tᵢ / Tⱼ) ^ m`.** This is the Čech `1`-cocycle of `𝒪(m)` for the standard covering of
projective `n`-space, and it is the computation Tag 0BXJ turns into the exponent. -/
theorem generatorRatioUnit_twistChartGenerator (m : ℤ) (i j : Fin (n + 1)) :
    generatorRatioUnit
        (X := (AlgebraicGeometry.Proj
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).toRingedSpace)
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m)
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i) ⊓
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j))
        (generatorRestrict _ inf_le_right (twistChartGenerator R m j))
        (generatorRestrict _ inf_le_left (twistChartGenerator R m i)) =
      ratioUnit R m i j inf_le_left inf_le_right := by
  refine generatorRatioUnit_eq
    (X := (AlgebraicGeometry.Proj
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).toRingedSpace)
    (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m)
    (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i) ⊓
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j))
    _ _ (ratioUnit R m i j inf_le_left inf_le_right) ?_
  exact Subtype.ext (funext fun x =>
    (ratioFun_mul_trivializingFun R m i j inf_le_left inf_le_right x).symm)

end Generators

/-! ### The homomorphism `ℤ ⟶ Pic(ℙⁿ_R)` -/

section PicardMap

open DCAG.ProjectiveChart DCAG.SheafOfModules TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The polynomial ring in `n + 1` variables is generated in degree one over its degree-zero
part. -/
theorem adjoin_degree_one_eq_top :
    Algebra.adjoin (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0)
        ((MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 1 :
          Set (MvPolynomial (Fin (n + 1)) R))) = ⊤ :=
  top_unique ((DCAG.AlgebraicGeometry.ProjPolyChart.adjoin_range_X_eq_top R n).ge.trans
    (Algebra.adjoin_mono (Set.range_subset_iff.mpr fun i => X_mem_degree_one R i)))

/-- **Projective `n`-space is covered by the standard opens of the degree-one elements**, which
is Tag 01MT's hypothesis. -/
theorem degreeOneCover :
    DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.DegreeOneCover
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
  DCAG.AlgebraicGeometry.ProjDegreeOne.iSup_basicOpen_degreeOne_eq_top _
    (adjoin_degree_one_eq_top R n)

/-- **Every twisting sheaf `𝒪(m)` on projective `n`-space over `R` is invertible.** -/
theorem isInvertible_twistingSheaf (m : ℤ) :
    DCAG.SheafOfModules.IsInvertible
      (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).presheaf
      (AlgebraicGeometry.Proj
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).ringCatIsSheaf
      (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m) :=
  DCAG.AlgebraicGeometry.ProjDegreeOne.isInvertible_twistingSheaf _
    (adjoin_degree_one_eq_top R n) m

/-- **The class of `𝒪(m)` in `Pic(ℙⁿ_R)` is additive in `m`**: the multiplication map of
Equation 01MO is an isomorphism `𝒪(m) ⊗ 𝒪(m') ≅ 𝒪(m + m')`. -/
theorem picardClass_twistingSheaf_add (m m' : ℤ) :
    (AlgebraicGeometry.Proj
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).picardClass
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (m + m'))
        (isInvertible_twistingSheaf R n (m + m')) =
      (AlgebraicGeometry.Proj
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).picardClass
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m)
        (isInvertible_twistingSheaf R n m) +
      (AlgebraicGeometry.Proj
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).picardClass
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m')
        (isInvertible_twistingSheaf R n m') := by
  have := isInvertible_twistingSheaf R n m
  have := isInvertible_twistingSheaf R n m'
  have htens := DCAG.SheafOfModules.isInvertible_tensorSheaf
    (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).presheaf
    (AlgebraicGeometry.Proj
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).ringCatIsSheaf
    (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m)
    (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m')
  refine Eq.trans ?_ (AlgebraicGeometry.Scheme.picardClass_tensorSheaf _ _ _ _ _ htens).symm
  refine (AlgebraicGeometry.Scheme.picardClass_eq_iff _ _ _
    (isInvertible_twistingSheaf R n (m + m')) htens).mpr ⟨?_⟩
  exact (DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (degreeOneCover R n) m m').symm

/-- **The homomorphism `ℤ ⟶ Pic(ℙⁿ_R)`, `m ↦ 𝒪(m)`.** It is additive because the multiplication
map `𝒪(m) ⊗ 𝒪(m') ⟶ 𝒪(m + m')` of Equation 01MO is an isomorphism. That it is injective, or
surjective, is not proved. -/
noncomputable def twistPicardHom :
    ℤ →+ (AlgebraicGeometry.Proj
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).picardGroup :=
  AddMonoidHom.mk'
    (fun m => (AlgebraicGeometry.Proj
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).picardClass
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m)
        (isInvertible_twistingSheaf R n m))
    (picardClass_twistingSheaf_add R n)

/-- The homomorphism `twistPicardHom R n` sends `m` to the class of `𝒪(m)` in `Pic(ℙⁿ_R)`. -/
@[simp]
theorem twistPicardHom_apply (m : ℤ) :
    twistPicardHom R n m =
      (AlgebraicGeometry.Proj
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).picardClass
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m)
        (isInvertible_twistingSheaf R n m) :=
  rfl

end PicardMap

/-! ### Injectivity of `m ↦ 𝒪(m)` -/

section Injectivity

open DCAG.ProjectiveChart DCAG.SheafOfModules TopologicalSpace Opposite
open DCAG.SheafOfModules.TensorStalkRingedSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

/-- **On the overlap of two opens, the transition unit of two local generators of a trivial
invertible sheaf is a ratio of invertible functions**, one on each of the two opens: compare
both generators with the global generator supplied by the trivialization. -/
theorem exists_isUnit_mul_generatorRatioUnit {X : RingedSpace.{u, u}}
    (L : _root_.SheafOfModules.{u} (structureSheaf X.sheaf))
    (e : L ≅ _root_.SheafOfModules.unit (structureSheaf X.sheaf))
    {U V : Opens X.carrier} (s : GeneratorSections X L U) (t : GeneratorSections X L V) :
    ∃ (a : (structureSheaf X.sheaf).obj.obj (op U))
        (b : (structureSheaf X.sheaf).obj.obj (op V)), IsUnit a ∧ IsUnit b ∧
      (generatorRatioUnit L (U ⊓ V) (generatorRestrict L inf_le_right t)
            (generatorRestrict L inf_le_left s)).val *
          (structureSheaf X.sheaf).obj.map (homOfLE inf_le_right).op b =
        (structureSheaf X.sheaf).obj.map (homOfLE inf_le_left).op a := by
  refine ⟨(generatorRatioUnit L U (generatorOfIso L e) s).val,
    (generatorRatioUnit L V (generatorOfIso L e) t).val, Units.isUnit _, Units.isUnit _, ?_⟩
  have key : ∀ {W : Opens X.carrier} (h : U ⊓ V ≤ W) (g : GeneratorSections X L W),
      generatorRatioUnit L (U ⊓ V) (generatorOfIso L e) (generatorRestrict L h g) =
        Units.map ((structureSheaf X.sheaf).obj.map (homOfLE h).op).hom
          (generatorRatioUnit L W (generatorOfIso L e) g) := fun h g =>
    (congrArg (fun g' => generatorRatioUnit L (U ⊓ V) g' (generatorRestrict L h g))
      (generatorOfIso_restrict L e h)).symm.trans
    (generatorRatioUnit_restrict L h (generatorOfIso L e) g)
  have hcomp := generatorRatioUnit_comp L (U ⊓ V) (generatorOfIso L e)
    (generatorRestrict L inf_le_right t) (generatorRestrict L inf_le_left s)
  rw [key inf_le_right t, key inf_le_left s] at hcomp
  exact congrArg Units.val hcomp

variable (R : Type u) [CommRing R] (n : ℕ)

/-- A constant is homogeneous of degree zero. -/
theorem C_mem_degree_zero (r : R) :
    (MvPolynomial.C r : MvPolynomial (Fin (n + 1)) R) ∈
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0 :=
  (MvPolynomial.mem_homogeneousSubmodule 0 _).2 (MvPolynomial.isHomogeneous_C _ r)

/-- The chart identification carries a constant `r` of `R` to the fraction `C r / 1`. -/
theorem chartRingEquiv_C (i : Fin (n + 1)) (r : R) :
    chartRingEquiv R i (MvPolynomial.C r) =
      HomogeneousLocalization.mk ⟨0, ⟨MvPolynomial.C r, C_mem_degree_zero R n r⟩,
        1, one_mem _⟩ := by
  simp [chartRingEquiv, chartRingEquivDeg0, chartHom, HomogeneousLocalization.algebraMap_eq,
    HomogeneousLocalization.fromZeroRingHom]
  rfl

/-- At every point of the standard chart `D₊(Tᵢ)`, the function corresponding to a constant `r`
of `R` takes the value `C r / 1`. -/
theorem sectionsChartEquiv_C_apply (i : Fin (n + 1)) (r : R)
    (x : (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      (MvPolynomial.X i) : Opens (ProjectiveSpectrum.top
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)))) :
    (sectionsChartEquiv R i (MvPolynomial.C r)).1 x =
      HomogeneousLocalization.mk ⟨0, ⟨MvPolynomial.C r, C_mem_degree_zero R n r⟩,
        1, one_mem _⟩ := by
  change ((Proj.basicOpenIsoAway (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      (MvPolynomial.X i) (X_mem_degree_one R i)
      (by omega)).commRingCatIsoToRingEquiv (chartRingEquiv R i (MvPolynomial.C r))).1 x = _
  rw [chartRingEquiv_C]
  rfl

/-- **Every invertible function on the standard chart `D₊(Tᵢ)` is a unit of `R`**, which is
`DCAG.PicardUFD.isUnit_chartRing_iff` read on sections. -/
theorem exists_eq_sectionsChartEquiv_C_of_isUnit [IsDomain R] (i : Fin (n + 1))
    {a : Γ(AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i))}
    (ha : IsUnit a) :
    ∃ r : R, IsUnit r ∧ a = sectionsChartEquiv R i (MvPolynomial.C r) := by
  obtain ⟨p, hp, hpa⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced
    (P := (sectionsChartEquiv R i).symm a)).mp (ha.map (sectionsChartEquiv R i).symm.toRingHom)
  exact ⟨p, hp, by rw [← hpa]; simp⟩

/-- **The generic point of projective `n`-space over a domain**: the zero ideal, which is prime
because `R` is a domain and relevant because the coordinates are nonzero. -/
noncomputable def zeroPoint [IsDomain R] :
    ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) where
  asHomogeneousIdeal := ⊥
  isPrime := by rw [HomogeneousIdeal.toIdeal_bot]; infer_instance
  not_irrelevant_le := fun h =>
    MvPolynomial.X_ne_zero (0 : Fin (n + 1))
      ((Submodule.mem_bot _).mp
        (h (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (X_mem_degree_one R 0))))

/-- The generic point lies on every standard chart. -/
theorem zeroPoint_mem_basicOpen [IsDomain R] (k : Fin (n + 1)) :
    zeroPoint R n ∈ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X k) :=
  fun hmem => MvPolynomial.X_ne_zero k ((Submodule.mem_bot _).mp hmem)

/-- **A trivialization of `𝒪(m)` forces a monomial identity.** The transition unit
`(Tᵢ / Tⱼ) ^ m` is a ratio of invertible functions on the two charts, those functions are units
of `R`, and evaluating at the generic point turns the identity into an equation between
monomials of `R[T₀, …, Tₙ]`. -/
theorem exists_isUnit_X_pow_mul_X_pow_mul_C_eq [IsDomain R] {m : ℤ}
    (h : twistPicardHom R n m = 0) (i j : Fin (n + 1)) :
    ∃ r s : R, IsUnit s ∧
      (MvPolynomial.X i ^ m.toNat * MvPolynomial.X j ^ (-m).toNat * MvPolynomial.C s :
          MvPolynomial (Fin (n + 1)) R) =
        MvPolynomial.C r * (MvPolynomial.X i ^ (-m).toNat * MvPolynomial.X j ^ m.toNat) := by
  rw [twistPicardHom_apply] at h
  obtain ⟨e⟩ := (AlgebraicGeometry.Scheme.picardClass_eq_zero_iff _ _
    (isInvertible_twistingSheaf R n m)).mp h
  obtain ⟨a, b, ha, hb, hab⟩ := exists_isUnit_mul_generatorRatioUnit
    (X := (AlgebraicGeometry.Proj
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).toRingedSpace)
    (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m) e
    (twistChartGenerator R m i) (twistChartGenerator R m j)
  rw [generatorRatioUnit_twistChartGenerator] at hab
  have hpt : ratioFun R m i j inf_le_left inf_le_right
        ⟨zeroPoint R n, ⟨zeroPoint_mem_basicOpen R n i, zeroPoint_mem_basicOpen R n j⟩⟩ *
      b.1 ⟨zeroPoint R n, zeroPoint_mem_basicOpen R n j⟩ =
        a.1 ⟨zeroPoint R n, zeroPoint_mem_basicOpen R n i⟩ :=
    congrArg (fun z => z.1 (⟨zeroPoint R n,
      ⟨zeroPoint_mem_basicOpen R n i, zeroPoint_mem_basicOpen R n j⟩⟩ : _)) hab
  have hconst : ∀ (k : Fin (n + 1)) (c : Γ(AlgebraicGeometry.Proj
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X k))),
      IsUnit c → ∃ r : R, IsUnit r ∧ c.1 ⟨zeroPoint R n, zeroPoint_mem_basicOpen R n k⟩ =
        HomogeneousLocalization.mk ⟨0, ⟨MvPolynomial.C r, C_mem_degree_zero R n r⟩, 1, one_mem _⟩ :=
    fun k c hc => by
      obtain ⟨r, hr, hv⟩ := exists_eq_sectionsChartEquiv_C_of_isUnit R n k hc
      exact ⟨r, hr,
        (congrArg (fun z => z.1 ⟨zeroPoint R n, zeroPoint_mem_basicOpen R n k⟩) hv).trans
          (sectionsChartEquiv_C_apply R n k r _)⟩
  obtain ⟨ri, -, hai⟩ := hconst i _ ha
  obtain ⟨rj, hrj, haj⟩ := hconst j _ hb
  have hkey := (congrArg (fun z => ratioFun R m i j inf_le_left inf_le_right
      ⟨zeroPoint R n, ⟨zeroPoint_mem_basicOpen R n i,
        zeroPoint_mem_basicOpen R n j⟩⟩ * z) haj).symm.trans (hpt.trans hai)
  have hval := congrArg HomogeneousLocalization.val hkey
  simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mk, ratioFun,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
  obtain ⟨c, hc⟩ := hval
  have hc0 : (c : MvPolynomial (Fin (n + 1)) R) ≠ 0 := fun h0 =>
    c.2 (by rw [h0]; exact Ideal.zero_mem _)
  refine ⟨ri, rj, hrj, mul_left_cancel₀ hc0 ?_⟩
  simp only [Submonoid.coe_mul, SetLike.GradeZero.coe_one, one_mul, mul_one] at hc
  linear_combination hc

/-- Two monomials in two distinct coordinates, with a unit constant coefficient, agree only when
their exponents do. -/
theorem eq_of_X_pow_mul_X_pow_mul_C_eq [IsDomain R] {i j : Fin (n + 1)} (hij : i ≠ j) {p q : ℕ}
    {r s : R} (hs : IsUnit s)
    (h : (MvPolynomial.X i ^ p * MvPolynomial.X j ^ q * MvPolynomial.C s :
        MvPolynomial (Fin (n + 1)) R) =
      MvPolynomial.C r * (MvPolynomial.X i ^ q * MvPolynomial.X j ^ p)) : p = q := by
  simp only [MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.monomial_zero',
    MvPolynomial.monomial_mul_monomial, one_mul, mul_one, zero_add, add_zero,
    MvPolynomial.monomial_eq_monomial_iff] at h
  rcases h with ⟨he, -⟩ | ⟨h1, -⟩
  · have hi := congrArg (fun f : Fin (n + 1) →₀ ℕ => f i) he
    simpa [Finsupp.single_apply, hij, Ne.symm hij] using hi
  · exact absurd h1 hs.ne_zero

/-- **The homomorphism `ℤ ⟶ Pic(ℙⁿ_R)`, `m ↦ 𝒪(m)`, is injective** for `R` a domain and
`0 < n`. A trivialization of `𝒪(m)` makes the transition unit `(T₀ / T₁) ^ m` a ratio of
constants, which at the generic point reads `T₀^{m⁺} T₁^{m⁻} · s = r · T₀^{m⁻} T₁^{m⁺}` and
forces `m⁺ = m⁻`, hence `m = 0`. -/
@[stacks 0BXJ "injectivity of m ↦ 𝒪(m), for 0 < n; the source states no restriction, but at \
  n = 0 the map is the zero map into the trivial Picard group of ℙ⁰_R ≅ Spec R and is not \
  injective"]
theorem twistPicardHom_injective [IsDomain R] (hn : 0 < n) :
    Function.Injective (twistPicardHom R n) := by
  refine (injective_iff_map_eq_zero (twistPicardHom R n)).mpr fun m hm => ?_
  have hij : (0 : Fin (n + 1)) ≠ ⟨1, by omega⟩ := by
    intro hEq
    simpa using congrArg Fin.val hEq
  obtain ⟨r, s, hs, hrs⟩ :=
    exists_isUnit_X_pow_mul_X_pow_mul_C_eq R n hm (0 : Fin (n + 1)) ⟨1, by omega⟩
  have := eq_of_X_pow_mul_X_pow_mul_C_eq R n hij hs hrs
  omega

end Injectivity

end DCAG.PicardUFD

end
