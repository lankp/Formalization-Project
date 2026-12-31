/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistAwayBridge/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.Module.Localization.Exactness
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Mathlib.Tactic.ReduceModChar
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
public import Mathlib.Tactic.ENatToNat
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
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
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.Proj.StandardOpenBaseChange
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist

/-!
# Two descriptions of the degree-zero localization of a twist

Let `A` be a nonnegatively graded ring and `f` homogeneous of degree `d`. The sections of `𝒪(t)`
over `D₊(f)` are the fractions `x / f ^ k` with `x` homogeneous of degree `k * d + t`. They form a
submodule of the localized module `LocalizedModule.Away f A` and a submodule of the localized ring
`Localization.Away f`; the two are isomorphic over `A₍f₎`.

## Main definitions

* `localizedAwayEquiv`: the localization of `A` as a module is the localization of `A` as a ring.
* `twistAwayEquiv`: the two submodules are isomorphic over the degree-zero localization `A₍f₎`.

## Main results

* `localizedAwayEquiv_mk`: the isomorphism of the localized module with the localized ring is the
  identity on fractions.

## References

* [Stacks Project, Tag 01M6](https://stacks.math.columbia.edu/tag/01M6)
* [Stacks Project, Tag 01N0](https://stacks.math.columbia.edu/tag/01N0)
-/

@[expose] public noncomputable section

open HomogeneousLocalization AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u w

namespace DCAG.AlgebraicGeometry.TwistAwayBridge

variable {R : Type u} {A : Type w} [CommRing R] [CommRing A] [Algebra R A]

/-! ### The ambient comparison -/

/-- The localization of `A` as a module is the localization of `A` as a ring. -/
def localizedAwayEquiv (f : A) :
    LocalizedModule.Away (R := A) f A ≃ₗ[Localization.Away f] Localization.Away f :=
  LinearEquiv.extendScalarsOfIsLocalization (Submonoid.powers f) (Localization.Away f)
    (IsLocalizedModule.iso (Submonoid.powers f) (Algebra.linearMap A (Localization.Away f)))

/-- The isomorphism of the localized module with the localized ring is the identity on fractions. -/
theorem localizedAwayEquiv_mk (f x : A) (s : Submonoid.powers f) :
    localizedAwayEquiv f (LocalizedModule.mk x s) = Localization.mk x s := by
  have h : (IsLocalizedModule.iso (Submonoid.powers f)
      (Algebra.linearMap A (Localization.Away f))).symm (Localization.mk x s) =
      LocalizedModule.mk x s := by
    refine IsLocalizedModule.iso_symm_apply' _ _ _ x s ?_
    rw [Submonoid.smul_def, Localization.smul_mk]
    simp only [Algebra.linearMap_apply, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  change (IsLocalizedModule.iso (Submonoid.powers f)
    (Algebra.linearMap A (Localization.Away f))) (LocalizedModule.mk x s) = _
  rw [← h, LinearEquiv.apply_symm_apply]

/-! ### Generators -/

variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- A fraction with denominator a positive power of `f = 0` is zero. -/
theorem mk_eq_zero_of_den_eq_zero {f : A} (hf : f = 0) {n : ℕ} (hn : 0 < n) (x : A) :
    Localization.mk x (⟨f ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers f) n⟩ :
      Submonoid.powers f) = 0 := by
  have hfn : f ^ n = 0 := by rw [hf]; exact zero_pow hn.ne'
  rw [← Localization.mk_zero (1 : Submonoid.powers f), Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨⟨f ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers f) n⟩, by simp [hfn]⟩

/-- A fraction `x / f ^ n` with `x` homogeneous of degree `n * d + t` lies in the submodule of the
localized ring. -/
theorem mk_mem_twistAway (f : A) (d : ℕ) (t : ℤ) (n : ℕ) (x : A)
    (hx : x ∈ integerGrading (S := A) 𝒜 (((n * d : ℕ) : ℤ) + t)) :
    Localization.mk x (⟨f ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers f) n⟩ :
      Submonoid.powers f) ∈ DCAG.ProjStandardOpenBaseChange.twistAway 𝒜 f d t := by
  by_cases h : 0 ≤ ((n * d : ℕ) : ℤ) + t
  · have heq : integerGrading (S := A) 𝒜 (((n * d : ℕ) : ℤ) + t) =
        homogeneousSubmodule (S := A) 𝒜 ((((n * d : ℕ) : ℤ) + t).toNat) := by
      rw [← integerGrading_natCast, Int.toNat_of_nonneg h]
    rw [heq, mem_homogeneousSubmodule] at hx
    exact Submodule.subset_span ⟨n, (((n * d : ℕ) : ℤ) + t).toNat, x,
      (Int.toNat_of_nonneg h), hx, rfl⟩
  · rw [integerGrading_neg (S := A) 𝒜 _ (not_le.mp h)] at hx
    have hx0 : x = 0 := Submodule.mem_bot ℤ |>.mp hx
    subst hx0
    rw [Localization.mk_zero]
    exact Submodule.zero_mem _

/-! ### The bridge -/

/-- The fractions which span the submodule of the localized module. -/
private abbrev twistGenerators (f : A) (t : ℤ) : Set (LocalizedModule.Away (R := A) f A) :=
  {z | ∃ (e n : ℕ) (_ : f ∈ 𝒜 e) (x : A), x ∈ twistGrading (S := A) 𝒜 t (n • (e : ℤ)) ∧
    z = LocalizedModule.mk x ⟨f ^ n, by exact ⟨n, rfl⟩⟩}

/-- The isomorphism carries the submodule of the localized module into the one of the localized
ring. -/
theorem localizedAwayEquiv_mem_twistAway {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) (t : ℤ)
    {z : LocalizedModule.Away (R := A) f A}
    (hz : z ∈ GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := A) 𝒜 t) f) :
    localizedAwayEquiv f z ∈ DCAG.ProjStandardOpenBaseChange.twistAway 𝒜 f d t := by
  let inst := Module.compHom (R := Localization.Away f)
    (LocalizedModule.Away (R := A) f A)
    (algebraMap (HomogeneousLocalization.Away 𝒜 f) (Localization.Away f))
  have hle : @Submodule.span (HomogeneousLocalization.Away 𝒜 f) _ _ _ inst
      (twistGenerators 𝒜 f t) ≤
      Submodule.comap ((localizedAwayEquiv f).restrictScalars
          (HomogeneousLocalization.Away 𝒜 f)).toLinearMap
        (DCAG.ProjStandardOpenBaseChange.twistAway 𝒜 f d t) := by
    refine Submodule.span_le.mpr ?_
    rintro w ⟨e, n, hfe, x, hx, rfl⟩
    have hxi : x ∈ integerGrading (S := A) 𝒜 ((n : ℤ) * (e : ℤ) + t) := by
      simpa [twistGrading, nsmul_eq_mul] using hx
    have hmem : localizedAwayEquiv f (LocalizedModule.mk x
        (⟨f ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers f) n⟩ : Submonoid.powers f)) ∈
        DCAG.ProjStandardOpenBaseChange.twistAway 𝒜 f d t := by
      rw [localizedAwayEquiv_mk]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · refine mk_mem_twistAway 𝒜 f d t 0 x ?_
        simpa using hxi
      · rcases eq_or_ne d e with rfl | hne
        · refine mk_mem_twistAway 𝒜 f d t n x ?_
          push_cast
          exact hxi
        · have hf0 : f = 0 := by
            by_contra hne0
            exact hne (DirectSum.degree_eq_of_mem_mem 𝒜 hfe hf hne0).symm
          rw [mk_eq_zero_of_den_eq_zero hf0 hn]
          exact Submodule.zero_mem _
    exact hmem
  exact hle hz

/-- Every element of the submodule of the localized ring is the image of one of the submodule of the
localized module. -/
theorem exists_mem_of_mem_twistAway {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) (t : ℤ)
    {y : Localization (Submonoid.powers f)}
    (hy : y ∈ DCAG.ProjStandardOpenBaseChange.twistAway 𝒜 f d t) :
    ∃ z : LocalizedModule.Away (R := A) f A,
      z ∈ GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := A) 𝒜 t) f ∧
        localizedAwayEquiv f z = y := by
  let inst := Module.compHom (R := Localization.Away f)
    (LocalizedModule.Away (R := A) f A)
    (algebraMap (HomogeneousLocalization.Away 𝒜 f) (Localization.Away f))
  have hle : DCAG.ProjStandardOpenBaseChange.twistAway 𝒜 f d t ≤
      Submodule.map ((localizedAwayEquiv f).restrictScalars
          (HomogeneousLocalization.Away 𝒜 f)).toLinearMap
        (@Submodule.span (HomogeneousLocalization.Away 𝒜 f) _ _ _ inst
          (twistGenerators 𝒜 f t)) := by
    refine Submodule.span_le.mpr ?_
    rintro w ⟨k, e, x, he, hx, rfl⟩
    refine ⟨LocalizedModule.mk x ⟨f ^ k, ⟨k, rfl⟩⟩,
      Submodule.subset_span ⟨d, k, hf, x, ?_, rfl⟩, ?_⟩
    · have hdeg : (k : ℤ) * (d : ℤ) + t = (e : ℤ) := by rw [he]; push_cast; ring
      have : x ∈ integerGrading (S := A) 𝒜 ((e : ℤ)) := by simpa using hx
      simpa [twistGrading, nsmul_eq_mul, hdeg] using this
    · exact localizedAwayEquiv_mk f x _
  obtain ⟨z, hz, hzy⟩ := hle hy
  exact ⟨z, hz, hzy⟩

/-- The two submodules are isomorphic over the degree-zero localization `A₍f₎`. -/
def twistAwayEquiv {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) (t : ℤ) :
    GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := A) 𝒜 t) f ≃ₗ[Away 𝒜 f]
      DCAG.ProjStandardOpenBaseChange.twistAway 𝒜 f d t :=
  letI inst := Module.compHom (R := Localization.Away f)
    (LocalizedModule.Away (R := A) f A)
    (algebraMap (HomogeneousLocalization.Away 𝒜 f) (Localization.Away f))
  LinearEquiv.ofBijective
    (((localizedAwayEquiv f).restrictScalars (Away 𝒜 f)).toLinearMap.restrict
      (p := GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := A) 𝒜 t) f)
      (q := DCAG.ProjStandardOpenBaseChange.twistAway 𝒜 f d t)
      fun _ hx ↦ localizedAwayEquiv_mem_twistAway 𝒜 hf t hx)
    ⟨fun a b hab ↦ Subtype.ext ((localizedAwayEquiv f).injective
        (congrArg Subtype.val hab)),
      fun b ↦ by
        obtain ⟨z, hz, hzb⟩ := exists_mem_of_mem_twistAway 𝒜 hf t b.2
        exact ⟨⟨z, hz⟩, Subtype.ext hzb⟩⟩

/-- The isomorphism of the two submodules is the identity on fractions. -/
theorem twistAwayEquiv_apply_val {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) (t : ℤ)
    (z : GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := A) 𝒜 t) f) :
    ((twistAwayEquiv 𝒜 hf t z : DCAG.ProjStandardOpenBaseChange.twistAway 𝒜 f d t) :
      Localization (Submonoid.powers f)) = localizedAwayEquiv f (z : LocalizedModule.Away f A) :=
  rfl

end DCAG.AlgebraicGeometry.TwistAwayBridge

end
