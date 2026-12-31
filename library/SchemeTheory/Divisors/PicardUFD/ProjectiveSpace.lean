/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardUFD/ProjectiveSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.SymmetricAway.DegreeOneChart
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.ModulesOnSites.Sheaf.TensorConstructionsAgree
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.SheavesOfModules.ProjTwistFunctor.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjTwistQuotient.Basic
public import SchemeTheory.ConstructionsOfSchemes.CommonDegreeTwist.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistDegreeOneCover.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveChart.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistFlatness.Basic
public import SchemeTheory.Divisors.AlgebraicGeometry.Blowup.Basic
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.NormInvertible.TensorPowerGenerator
public import SchemeTheory.Divisors.TwistDegreeOne
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
import Preliminaries.Tags.StacksAttribute

/-!
# The twisting sheaves in the Picard group of projective space

Let `R` be a ring and `m` an integer. On the chart `D₊(Tᵢ)` of projective space over `R`, the
section `Tᵢ ^ m` generates `𝒪(m)`, and the transition functions are `(Tᵢ / Tⱼ) ^ m`. The class of
`𝒪(m)` is additive in `m`. If `R` is a domain and the dimension is positive, then `m ↦ 𝒪(m)` is
injective: a trivialization of `𝒪(m)` makes `(T₀ / T₁) ^ m` a quotient of units of `R`.

## Main definitions

* `DCAG.PicardUFD.twistChartGenerator`: the generator of `𝒪(m)` on a chart.
* `DCAG.PicardUFD.ratioUnit`: the function `(Tᵢ / Tⱼ) ^ m`.
* `DCAG.PicardUFD.twistPicardHom`: the homomorphism from the integers to the Picard group.

## Main results

* `DCAG.PicardUFD.bijective_smul_trivializingFun`: an element `f` of degree one generates `𝒪(m)` on
  its basic open.
* `DCAG.PicardUFD.generatorRatioUnit_twistChartGenerator`: the transition functions of `𝒪(m)`.
* `DCAG.PicardUFD.twistPicardHom_injective`

## References

* [Stacks Project, Tag 0BXJ](https://stacks.math.columbia.edu/tag/0BXJ)
* [Stacks Project, Tag 01NG](https://stacks.math.columbia.edu/tag/01NG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.PicardUFD

section Charts

open DCAG.ProjectiveChart MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] {n : ℕ}

/-! ### Monomials in two coordinates -/

/-- The monomial `Tᵢ ^ p` has degree `p`. -/
theorem pow_X_mem_degree (i : Fin (n + 1)) (p : ℕ) :
    (MvPolynomial.X i ^ p : MvPolynomial (Fin (n + 1)) R) ∈
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R p := by
  simpa using DCAG.AlgebraicGeometry.ProjTrivialization.pow_toNat_mem
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X_mem_degree_one R i) p

/-- The monomial `Tᵢ ^ p * Tⱼ ^ q` has degree `p + q`. -/
theorem X_pow_mul_X_pow_mem {p q N : ℕ} (hN : p + q = N) (i j : Fin (n + 1)) :
    (MvPolynomial.X i ^ p * MvPolynomial.X j ^ q : MvPolynomial (Fin (n + 1)) R) ∈
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R N := by
  subst hN
  exact SetLike.mul_mem_graded (pow_X_mem_degree R i p) (pow_X_mem_degree R j q)

end Charts

/-! ### Generators of the twisting sheaves on a basic open -/

section DegreeOneSections

open DCAG.AlgebraicGeometry.ProjTrivialization TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

universe w

variable {S : Type u} [CommRing S] {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮] {f : S}

/-- Two fractions are equal if their cross products are. -/
private theorem mk_eq_mk_of_mul_eq {M : Type*} [CommMonoid M] {T : Submonoid M} {a c : M}
    {b d : T} (h : (d : M) * a = b * c) : Localization.mk a b = Localization.mk c d :=
  Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq h)

/-- Let `f` have degree one. On the basic open of `f`, a section of `𝒪(m)` is locally `f ^ m` times
a fraction of degree zero. -/
theorem exists_isFraction_of_mem_degree_one (hf : f ∈ 𝒮 1) (m : ℤ)
    {W : Opens (ProjectiveSpectrum.top 𝒮)} (hW : W ≤ ProjectiveSpectrum.basicOpen 𝒮 f)
    (a : moduleSections 𝒮 (twistGrading 𝒮 m) W) (x : W) :
    ∃ (V : Opens (ProjectiveSpectrum.top 𝒮)) (_ : x.1 ∈ V) (i : V ⟶ W) (N : ℕ) (u v : S)
      (_ : u ∈ 𝒮 N) (_ : v ∈ 𝒮 N) (hv : ∀ y : V, v ∉ y.1.asHomogeneousIdeal),
      ∀ y : V, Localization.mk u ⟨v, hv y⟩ * trivializingFun 𝒮 m hW (i y) = a.1 (i y) := by
  obtain ⟨V, hxV, i, k, num, den, hnum, hden, hnin, heq⟩ := a.2 x
  refine ⟨V, hxV, i, k + m.toNat, num * f ^ (-m).toNat, den * f ^ m.toNat,
    mul_pow_mem_of_mem_integerGrading 𝒮 hf hnum (by push_cast; lia),
    SetLike.mul_mem_graded hden (by simpa using pow_toNat_mem 𝒮 hf m.toNat),
    fun y ↦ y.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem (hnin y)
      (y.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hW (i y).2) _), fun y ↦ ?_⟩
  have hy : a.1 (i y) = Localization.mk num ⟨den, hnin y⟩ := heq y
  rw [trivializingFun, Localization.mk_mul, hy]
  exact mk_eq_mk_of_mul_eq (by simp only [Submonoid.coe_mul]; ring)

/-- Let `f` have degree one. At each point of the basic open of `f`, a section of `𝒪(m)` is `f ^ m`
times an element of the local ring. -/
theorem exists_val_mul_eq_degree_one (hf : f ∈ 𝒮 1) (m : ℤ)
    {W : Opens (ProjectiveSpectrum.top 𝒮)} (hW : W ≤ ProjectiveSpectrum.basicOpen 𝒮 f)
    (a : moduleSections 𝒮 (twistGrading 𝒮 m) W) (x : W) :
    ∃ ρ : HomogeneousLocalization.AtPrime 𝒮 x.1.asHomogeneousIdeal.toIdeal,
      HomogeneousLocalization.val ρ * trivializingFun 𝒮 m hW x = a.1 x := by
  obtain ⟨V, hxV, i, N, u, v, hu, hv, hvn, heq⟩ :=
    exists_isFraction_of_mem_degree_one 𝒮 hf m hW a x
  exact ⟨HomogeneousLocalization.mk ⟨N, ⟨u, hu⟩, ⟨v, hv⟩, hvn ⟨x.1, hxV⟩⟩, heq ⟨x.1, hxV⟩⟩

/-- Let `f` have degree one. On every open `W` of the basic open of `f`, multiplication by `f ^ m`
is a bijection from the functions to the sections of `𝒪(m)`. -/
theorem bijective_smul_trivializingFun (hf : f ∈ 𝒮 1) (m : ℤ)
    {W : Opens (ProjectiveSpectrum.top 𝒮)} (hW : W ≤ ProjectiveSpectrum.basicOpen 𝒮 f)
    (s : moduleSections 𝒮 (twistGrading 𝒮 m) W) (hs : s.1 = trivializingFun 𝒮 m hW) :
    Function.Bijective
      (fun r : (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj.obj (op W) ↦ r • s) := by
  have hval : ∀ (r : (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj.obj (op W)) (x : W),
      (r • s).1 x = HomogeneousLocalization.val (r.1 x) * trivializingFun 𝒮 m hW x :=
    fun r x ↦ congrArg (fun z ↦ HomogeneousLocalization.val (r.1 x) * z)
      (congrFun hs x)
  refine ⟨fun r r' h ↦ Subtype.ext (funext fun x ↦ eq_of_val_mul_eq 𝒮 m hW x <|
    (hval r x).symm.trans ((congrFun (congrArg Subtype.val h) x).trans (hval r' x))), fun a ↦ ?_⟩
  choose ρ hρ using exists_val_mul_eq_degree_one 𝒮 hf m hW a
  have hmem : (ProjectiveSpectrum.StructureSheaf.isLocallyFraction 𝒮).pred ρ := by
    intro x
    obtain ⟨V, hxV, i, N, u, v, hu, hv, hvn, heq⟩ :=
      exists_isFraction_of_mem_degree_one 𝒮 hf m hW a x
    refine ⟨V, hxV, i, N, ⟨u, hu⟩, ⟨v, hv⟩, hvn, fun y ↦ eq_of_val_mul_eq 𝒮 m hW (i y) ?_⟩
    rw [hρ, HomogeneousLocalization.val_mk]
    exact (heq y).symm
  exact ⟨⟨ρ, hmem⟩, Subtype.ext (funext fun x ↦ (hval _ x).trans (hρ x))⟩

end DegreeOneSections

/-! ### Generators on the charts of projective space -/

section Generators

open DCAG.ProjectiveChart DCAG.SheafOfModules TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

variable (R : Type u) [CommRing R] {n : ℕ}

/-- The fraction `Tᵢ ^ m` is a section of `𝒪(m)` on every open of `D₊(Tᵢ)`. -/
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
    fun y ↦ y.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hW y.2) _, fun _ ↦ rfl⟩
  change (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) ^ m.toNat ∈
    integerGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      ((((-m).toNat : ℕ) : ℤ) + m)
  rw [show ((((-m).toNat : ℕ) : ℤ) + m) = ((m.toNat : ℕ) : ℤ) by lia]
  exact DCAG.AlgebraicGeometry.ProjTrivialization.mem_integerGrading_natCast _
    (pow_X_mem_degree R i _)

/-- The section `Tᵢ ^ m` of `𝒪(m)` on an open of `D₊(Tᵢ)`. -/
def trivializingSectionDegreeOne (m : ℤ) (i : Fin (n + 1))
    {W : Opens (ProjectiveSpectrum.top (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))}
    (hW : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)) :
    moduleSections (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      (twistGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m) W :=
  ⟨DCAG.AlgebraicGeometry.ProjTrivialization.trivializingFun
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m hW,
    trivializingFun_mem_degree_one R m i hW⟩

/-- The generator `Tᵢ ^ m` of `𝒪(m)` on `D₊(Tᵢ)`. -/
def twistChartGenerator (m : ℤ) (i : Fin (n + 1)) :
    GeneratorSections
      (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).toRingedSpace
      (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m)
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)) :=
  ⟨trivializingSectionDegreeOne R m i le_rfl,
    fun _ h ↦ bijective_smul_trivializingFun _ (X_mem_degree_one R i) m (h.trans le_rfl) _ rfl⟩

/-! ### The transition functions of the twisting sheaves -/

/-- The fraction `Tᵢ ^ m / Tⱼ ^ m` in the local ring of a point of `D₊(Tᵢ) ∩ D₊(Tⱼ)`. -/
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

/-- The fractions `Tᵢ ^ m / Tⱼ ^ m` form a section of the structure sheaf. -/
theorem ratioFun_mem (m : ℤ) (i j : Fin (n + 1))
    {W : Opens (ProjectiveSpectrum.top (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))}
    (hWi : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i))
    (hWj : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j)) :
    (ProjectiveSpectrum.StructureSheaf.isLocallyFraction
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).pred (ratioFun R m i j hWi hWj) :=
  fun x ↦ ⟨W, x.2, 𝟙 _, m.toNat + (-m).toNat,
    ⟨MvPolynomial.X i ^ m.toNat * MvPolynomial.X j ^ (-m).toNat,
      X_pow_mul_X_pow_mem R rfl i j⟩,
    ⟨MvPolynomial.X i ^ (-m).toNat * MvPolynomial.X j ^ m.toNat,
      X_pow_mul_X_pow_mem R (Nat.add_comm _ _) i j⟩,
    (fun y ↦ y.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem
      (y.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hWi y.2) _)
      (y.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hWj y.2) _)), fun _ ↦ rfl⟩

/-- The function `Tᵢ ^ m / Tⱼ ^ m` on an open of `D₊(Tᵢ) ∩ D₊(Tⱼ)`. -/
def ratioSection (m : ℤ) (i j : Fin (n + 1))
    {W : Opens (ProjectiveSpectrum.top (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))}
    (hWi : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i))
    (hWj : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j)) :
    (ProjectiveSpectrum.Proj.structureSheaf
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).obj.obj (op W) :=
  ⟨ratioFun R m i j hWi hWj, ratioFun_mem R m i j hWi hWj⟩

/-- The fractions `Tᵢ ^ m / Tⱼ ^ m` and `Tⱼ ^ m / Tᵢ ^ m` are inverse to each other. -/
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

/-- The functions `Tᵢ ^ m / Tⱼ ^ m` and `Tⱼ ^ m / Tᵢ ^ m` are inverse to each other. -/
theorem ratioSection_mul (m : ℤ) (i j : Fin (n + 1))
    {W : Opens (ProjectiveSpectrum.top (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))}
    (hWi : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i))
    (hWj : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j)) :
    ratioSection R m i j hWi hWj * ratioSection R m j i hWj hWi = 1 :=
  Subtype.ext (funext fun x ↦ ratioFun_mul R m i j hWi hWj x)

/-- The invertible function `(Tᵢ / Tⱼ) ^ m` on an open of `D₊(Tᵢ) ∩ D₊(Tⱼ)`. -/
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

/-- The product of `Tᵢ ^ m / Tⱼ ^ m` and `Tⱼ ^ m` is `Tᵢ ^ m`. -/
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

/-- The transition function between the generators `Tᵢ ^ m` and `Tⱼ ^ m` of `𝒪(m)` is `(Tᵢ / Tⱼ) ^
m`. -/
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
  exact Subtype.ext (funext fun x ↦
    (ratioFun_mul_trivializingFun R m i j inf_le_left inf_le_right x).symm)

end Generators

/-! ### The homomorphism to the Picard group -/

section PicardMap

open DCAG.ProjectiveChart DCAG.SheafOfModules TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The polynomial ring is generated in degree one over its degree zero part. -/
theorem adjoin_degree_one_eq_top :
    Algebra.adjoin (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0)
        ((MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 1 :
          Set (MvPolynomial (Fin (n + 1)) R))) = ⊤ :=
  top_unique ((DCAG.AlgebraicGeometry.ProjPolyChart.adjoin_range_X_eq_top R n).ge.trans
    (Algebra.adjoin_mono (Set.range_subset_iff.mpr fun i ↦ X_mem_degree_one R i)))

/-- The basic opens of the elements of degree one cover projective space. -/
theorem degreeOneCover :
    DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.DegreeOneCover
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
  DCAG.AlgebraicGeometry.ProjDegreeOne.iSup_basicOpen_degreeOne_eq_top _
    (adjoin_degree_one_eq_top R n)

/-- The sheaf `𝒪(m)` on projective space is invertible. -/
theorem isInvertible_twistingSheaf (m : ℤ) :
    DCAG.SheafOfModules.IsInvertible
      (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).presheaf
      (AlgebraicGeometry.Proj
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).ringCatIsSheaf
      (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m) :=
  DCAG.AlgebraicGeometry.ProjDegreeOne.isInvertible_twistingSheaf _
    (adjoin_degree_one_eq_top R n) m

/-- The class of `𝒪(m + m')` in the Picard group is the sum of those of `𝒪(m)` and `𝒪(m')`. -/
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
  have htens := DCAG.SheafOfModules.tensorProduct_isInvertible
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

/-- The homomorphism from the integers to the Picard group of projective space that maps `m` to the
class of `𝒪(m)`. -/
noncomputable def twistPicardHom :
    ℤ →+ (AlgebraicGeometry.Proj
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).picardGroup :=
  AddMonoidHom.mk'
    (fun m ↦ (AlgebraicGeometry.Proj
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).picardClass
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m)
        (isInvertible_twistingSheaf R n m))
    (picardClass_twistingSheaf_add R n)

/-- The homomorphism `twistPicardHom R n` maps `m` to the class of `𝒪(m)`. -/
@[simp]
theorem twistPicardHom_apply (m : ℤ) :
    twistPicardHom R n m =
      (AlgebraicGeometry.Proj
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).picardClass
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m)
        (isInvertible_twistingSheaf R n m) :=
  rfl

end PicardMap

/-! ### Injectivity -/

section Injectivity

open DCAG.ProjectiveChart DCAG.SheafOfModules TopologicalSpace Opposite
open DCAG.SheafOfModules.TensorStalkRingedSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

/-- The transition function between two local generators of a trivial invertible module is a
quotient of invertible functions on the two opens. -/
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
          (generatorRatioUnit L W (generatorOfIso L e) g) := fun h g ↦
    (congrArg (fun g' ↦ generatorRatioUnit L (U ⊓ V) g' (generatorRestrict L h g))
      (generatorOfIso_restrict L e h)).symm.trans
    (generatorRatioUnit_restrict L h (generatorOfIso L e) g)
  have hcomp := generatorRatioUnit_comp L (U ⊓ V) (generatorOfIso L e)
    (generatorRestrict L inf_le_right t) (generatorRestrict L inf_le_left s)
  rw [key inf_le_right t, key inf_le_left s] at hcomp
  exact congrArg Units.val hcomp

variable (R : Type u) [CommRing R] (n : ℕ)

/-- A constant has degree zero. -/
theorem C_mem_degree_zero (r : R) :
    (MvPolynomial.C r : MvPolynomial (Fin (n + 1)) R) ∈
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0 :=
  (MvPolynomial.mem_homogeneousSubmodule 0 _).2 (MvPolynomial.isHomogeneous_C _ r)

/-- The isomorphism of the chart with the ring of fractions of degree zero maps a constant `r` to `r
/ 1`. -/
theorem chartRingEquiv_C (i : Fin (n + 1)) (r : R) :
    chartRingEquiv R i (MvPolynomial.C r) =
      HomogeneousLocalization.mk ⟨0, ⟨MvPolynomial.C r, C_mem_degree_zero R n r⟩,
        1, one_mem _⟩ := by
  have h : chartRingEquiv R i (MvPolynomial.C r) =
      HomogeneousLocalization.fromZeroRingHom _ _ ((degreeZeroEquiv R n).symm r) := by
    simp [chartRingEquiv, chartRingEquivDeg0, chartHom, HomogeneousLocalization.algebraMap_eq]
  exact h

/-- The function on `D₊(Tᵢ)` given by a constant `r` has the value `r / 1` at every point. -/
theorem sectionsChartEquiv_C_apply (i : Fin (n + 1)) (r : R)
    (x : (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      (MvPolynomial.X i) : Opens (ProjectiveSpectrum.top
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)))) :
    (sectionsChartEquiv R i (MvPolynomial.C r)).1 x =
      HomogeneousLocalization.mk ⟨0, ⟨MvPolynomial.C r, C_mem_degree_zero R n r⟩,
        1, one_mem _⟩ :=
  congrArg (fun z ↦ ((Proj.basicOpenIsoAway
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i) (X_mem_degree_one R i)
      Nat.one_pos).commRingCatIsoToRingEquiv z).1 x) (chartRingEquiv_C R n i r)

/-- Let `R` be a domain. An invertible function on `D₊(Tᵢ)` is a unit of `R`. -/
theorem exists_eq_sectionsChartEquiv_C_of_isUnit [IsDomain R] (i : Fin (n + 1))
    {a : Γ(AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i))}
    (ha : IsUnit a) :
    ∃ r : R, IsUnit r ∧ a = sectionsChartEquiv R i (MvPolynomial.C r) := by
  obtain ⟨p, hp, hpa⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced
    (P := (sectionsChartEquiv R i).symm a)).mp (ha.map (sectionsChartEquiv R i).symm.toRingHom)
  exact ⟨p, hp, by rw [← hpa]; simp⟩

/-- The generic point of projective space over a domain. -/
noncomputable def zeroPoint [IsDomain R] :
    ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) where
  asHomogeneousIdeal := ⊥
  isPrime := by rw [HomogeneousIdeal.toIdeal_bot]; infer_instance
  not_irrelevant_le := fun h ↦
    MvPolynomial.X_ne_zero (0 : Fin (n + 1))
      ((Submodule.mem_bot _).mp
        (h (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (X_mem_degree_one R 0))))

/-- The generic point lies in every chart. -/
theorem zeroPoint_mem_basicOpen [IsDomain R] (k : Fin (n + 1)) :
    zeroPoint R n ∈ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X k) :=
  fun hmem ↦ MvPolynomial.X_ne_zero k ((Submodule.mem_bot _).mp hmem)

/-- The value at the generic point of an invertible function on a chart is a unit of `R`. -/
private theorem exists_val_zeroPoint_eq_of_isUnit [IsDomain R] (k : Fin (n + 1))
    {c : Γ(AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X k))}
    (hc : IsUnit c) :
    ∃ r : R, IsUnit r ∧ c.1 ⟨zeroPoint R n, zeroPoint_mem_basicOpen R n k⟩ =
      HomogeneousLocalization.mk
        ⟨0, ⟨MvPolynomial.C r, C_mem_degree_zero R n r⟩, 1, one_mem _⟩ := by
  obtain ⟨r, hr, hv⟩ := exists_eq_sectionsChartEquiv_C_of_isUnit R n k hc
  exact ⟨r, hr, (congrArg (fun z ↦ z.1 ⟨zeroPoint R n, zeroPoint_mem_basicOpen R n k⟩) hv).trans
    (sectionsChartEquiv_C_apply R n k r _)⟩

/-- If `(Tᵢ / Tⱼ) ^ m * s = r` at a point, then the corresponding monomials agree. -/
private theorem X_pow_mul_C_eq_of_ratioFun_mul_eq [IsDomain R] {m : ℤ} {i j : Fin (n + 1)}
    {W : Opens (ProjectiveSpectrum.top (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))}
    {hWi : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)}
    {hWj : W ≤ ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j)} {x : W} {r s : R}
    (h : ratioFun R m i j hWi hWj x * HomogeneousLocalization.mk
        ⟨0, ⟨MvPolynomial.C s, C_mem_degree_zero R n s⟩, 1, one_mem _⟩ =
      HomogeneousLocalization.mk ⟨0, ⟨MvPolynomial.C r, C_mem_degree_zero R n r⟩, 1, one_mem _⟩) :
    (MvPolynomial.X i ^ m.toNat * MvPolynomial.X j ^ (-m).toNat * MvPolynomial.C s :
        MvPolynomial (Fin (n + 1)) R) =
      MvPolynomial.C r * (MvPolynomial.X i ^ (-m).toNat * MvPolynomial.X j ^ m.toNat) := by
  have hval := congrArg HomogeneousLocalization.val h
  simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mk, ratioFun,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
  obtain ⟨c, hc⟩ := hval
  have hc0 : (c : MvPolynomial (Fin (n + 1)) R) ≠ 0 := fun h0 ↦
    c.2 (by rw [h0]; exact Ideal.zero_mem _)
  refine mul_left_cancel₀ hc0 ?_
  simp only [Submonoid.coe_mul, SetLike.GradeZero.coe_one, one_mul, mul_one] at hc
  linear_combination hc

/-- If `𝒪(m)` is trivial, then the monomials with exponents the positive and negative parts of `m`
agree up to constants, one of them a unit. -/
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
    congrArg (fun z ↦ z.1 (⟨zeroPoint R n,
      ⟨zeroPoint_mem_basicOpen R n i, zeroPoint_mem_basicOpen R n j⟩⟩ : _)) hab
  obtain ⟨ri, -, hai⟩ := exists_val_zeroPoint_eq_of_isUnit R n i ha
  obtain ⟨rj, hrj, haj⟩ := exists_val_zeroPoint_eq_of_isUnit R n j hb
  exact ⟨ri, rj, hrj, X_pow_mul_C_eq_of_ratioFun_mul_eq R n
    ((congrArg (fun z ↦ ratioFun R m i j inf_le_left inf_le_right
      ⟨zeroPoint R n, ⟨zeroPoint_mem_basicOpen R n i,
        zeroPoint_mem_basicOpen R n j⟩⟩ * z) haj).symm.trans (hpt.trans hai))⟩

/-- If `Tᵢ ^ p * Tⱼ ^ q * s = r * Tᵢ ^ q * Tⱼ ^ p` for a unit `s` and `i ≠ j`, then `p = q`. -/
theorem eq_of_X_pow_mul_X_pow_mul_C_eq [IsDomain R] {i j : Fin (n + 1)} (hij : i ≠ j) {p q : ℕ}
    {r s : R} (hs : IsUnit s)
    (h : (MvPolynomial.X i ^ p * MvPolynomial.X j ^ q * MvPolynomial.C s :
        MvPolynomial (Fin (n + 1)) R) =
      MvPolynomial.C r * (MvPolynomial.X i ^ q * MvPolynomial.X j ^ p)) : p = q := by
  simp only [MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.monomial_zero',
    MvPolynomial.monomial_mul_monomial, one_mul, mul_one, zero_add, add_zero,
    MvPolynomial.monomial_eq_monomial_iff] at h
  rcases h with ⟨he, -⟩ | ⟨h1, -⟩
  · have hi := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f i) he
    simpa [Finsupp.single_apply, hij, Ne.symm hij] using hi
  · exact absurd h1 hs.ne_zero

/-- Let `R` be a domain and `n` positive. The homomorphism `m ↦ 𝒪(m)` from the integers to the
Picard group of projective space of dimension `n` is injective. -/
@[stacks 0BXJ "injectivity of m ↦ 𝒪(m), for 0 < n; the source states no restriction, but at \
  n = 0 the map is the zero map into the trivial Picard group of ℙ⁰_R ≅ Spec R and is not \
  injective"]
theorem twistPicardHom_injective [IsDomain R] (hn : 0 < n) :
    Function.Injective (twistPicardHom R n) := by
  refine (injective_iff_map_eq_zero (twistPicardHom R n)).mpr fun m hm ↦ ?_
  have hij : (0 : Fin (n + 1)) ≠ ⟨1, by lia⟩ := by
    intro hEq
    simpa using congrArg Fin.val hEq
  obtain ⟨r, s, hs, hrs⟩ :=
    exists_isUnit_X_pow_mul_X_pow_mul_C_eq R n hm (0 : Fin (n + 1)) ⟨1, by lia⟩
  have := eq_of_X_pow_mul_X_pow_mul_C_eq R n hij hs hrs
  lia

end Injectivity

end DCAG.PicardUFD

end
