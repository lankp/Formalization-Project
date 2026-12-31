/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/ChartSectionsComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.TwistWeights
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import SchemeTheory.CohomologyOfSchemes.LaurentGradedPiece
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistGradedPieces
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveCohomology.TwistSections
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveCohomology.WeightSplittingNaturality

/-!
# The sections of the twists of the structure sheaf of projective space and Laurent monomials

For a nonempty set `s` of indices, the sections of `𝒪(d)` over the open `D₊(∏_{i ∈ s} Tᵢ)` of `ℙⁿ_R`
are the free `R`-module on the Laurent monomials of degree `d` whose exponents outside `s` are
nonnegative.  For `s ⊆ t` the restriction of sections is the inclusion of these modules.

## Main definitions

* `DCAG.ProjectiveSpace.Cohomology.chartSheafSections`: the sections of `𝒪(d)` over `D₊(∏_{i ∈ s}
  Tᵢ)`.
* `DCAG.ProjectiveSpace.Cohomology.chartSectionsAddEquivTwistChart`: the isomorphism.
* `DCAG.ProjectiveSpace.Cohomology.chartLocalizedMap`,
  `DCAG.ProjectiveSpace.Cohomology.chartLocalizedLinearMap`: the morphism `R[T₀, …, Tₙ][1/∏_{i ∈ s}
  Tᵢ] → R[T₀, …, Tₙ][1/∏_{i ∈ t} Tᵢ]`.

## Main results

* `DCAG.ProjectiveSpace.Cohomology.chartSectionsAddEquivTwistChart_map_homOfLE`: the statement on
  the restrictions.

## References

* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
* [Stacks Project, Tag 01M4](https://stacks.math.columbia.edu/tag/01M4)
* [Stacks Project, Tag 01M6](https://stacks.math.columbia.edu/tag/01M6)
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj CategoryTheory TopologicalSpace
  Opposite

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.ProjectiveSpace.Cohomology

variable {R : Type u} [CommRing R] {n : ℕ} {d : ℤ}

/-! ### The inclusion of standard opens -/

/-- For `s ⊆ t`, `∏_{i ∈ t} Tᵢ = (∏_{i ∈ s} Tᵢ) · (∏_{i ∈ t \ s} Tᵢ)`. -/
theorem chartDenom_mul_sdiff (R : Type u) [CommRing R] (n : ℕ) (s t : Finset (Fin (n + 1)))
    (hst : s ⊆ t) :
    chartDenom R n t = chartDenom R n s * chartDenom R n (t \ s) := by
  rw [chartDenom, chartDenom, chartDenom, ← Finset.prod_sdiff hst, mul_comm]

/-- For `s ⊆ t`, `D₊(∏_{i ∈ t} Tᵢ) ⊆ D₊(∏_{i ∈ s} Tᵢ)`. -/
theorem basicOpen_chartDenom_le (R : Type u) [CommRing R] (n : ℕ) (s t : Finset (Fin (n + 1)))
    (hst : s ⊆ t) :
    ProjectiveSpectrum.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (chartDenom R n t)
      ≤ ProjectiveSpectrum.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (chartDenom R n s) := by
  rw [chartDenom_mul_sdiff R n s t hst]
  exact ProjectiveSpectrum.basicOpen_mul_le_left _ _ _

/-! ### The two descriptions of the degree-`d` part of the localization -/

/-- The two definitions of the part of degree `d` of `R[T₀, …, Tₙ][1/∏_{i ∈ s} Tᵢ]`, by fractions
with homogeneous numerator and as the part of a graded localization, agree. -/
theorem mem_awayGrading_iff_mem_twistSections (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (s : Finset (Fin (n + 1)))
    (y : LocalizedModule.Away (chartDenom R n s) (MvPolynomial (Fin (n + 1)) R)) :
    y ∈ DCAG.ProjectiveCohomology.awayGrading
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
          (chartDenom_mem_homogeneousSubmodule n s) d
      ↔ y ∈ twistSections R n d s :=
  ((DCAG.ProjectiveCohomology.mem_degreeZeroLocalization_twistGrading_iff
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      (chartDenom_mem_homogeneousSubmodule n s) d y).symm.trans
    (AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeZeroLocalization_twistGrading_eq
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      (chartDenom_mem_homogeneousSubmodule n s) d y)).trans mem_twistSections.symm

/-- The identity between the two definitions of the part of degree `d` of the localization, as an
isomorphism of groups. -/
def awayGradingAddEquivTwistSections (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (s : Finset (Fin (n + 1))) :
    DCAG.ProjectiveCohomology.awayGrading
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (chartDenom_mem_homogeneousSubmodule n s) d ≃+ twistSections R n d s where
  toFun z := ⟨z.1, (mem_awayGrading_iff_mem_twistSections R n d s z.1).1 z.2⟩
  invFun y := ⟨y.1, (mem_awayGrading_iff_mem_twistSections R n d s y.1).2 y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-! ### The sections of a twist over a standard open, as a monomial chart -/

/-- The module of sections of `𝒪(d)` over the standard open `D₊(∏_{i ∈ s} Tᵢ)` of `ℙⁿ_R`. -/
abbrev chartSheafSections (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (s : Finset (Fin (n + 1))) :=
  (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d).val.obj
    (op (ProjectiveSpectrum.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      (chartDenom R n s)))

/-- For a nonempty `s`, the sections of `𝒪(d)` over `D₊(∏_{i ∈ s} Tᵢ)` are the part of degree `d` of
`R[T₀, …, Tₙ][1/∏_{i ∈ s} Tᵢ]`. -/
def chartSectionsAddEquiv (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (s : Finset (Fin (n + 1)))
    (hs : s.Nonempty) : chartSheafSections R n d s ≃+ twistSections R n d s :=
  (DCAG.ProjectiveCohomology.sectionsTwistEquivAwayGrading
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      (chartDenom_mem_homogeneousSubmodule n s) (Finset.card_pos.2 hs) d).trans
    (awayGradingAddEquivTwistSections R n d s)

/-- For a nonempty `s`, the sections of `𝒪(d)` over `D₊(∏_{i ∈ s} Tᵢ)` are the free `R`-module on
the Laurent monomials of degree `d` whose exponents outside `s` are nonnegative. -/
def chartSectionsAddEquivTwistChart (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (s : Finset (Fin (n + 1))) (hs : s.Nonempty) :
    chartSheafSections R n d s ≃+ twistChart R n d (↑s : Set (Fin (n + 1))) :=
  (chartSectionsAddEquiv R n d s hs).trans
    (twistChartEquivTwistSections R n d s).symm.toAddEquiv

/-! ### The localization map between two chart denominators -/

/-- The morphisms of rings and modules which give the restriction from `D₊(∏_{i ∈ s} Tᵢ)` to
`D₊(∏_{i ∈ t} Tᵢ)`. -/
def chartRestrictionMaps (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (s t : Finset (Fin (n + 1)))
    (hs : s.Nonempty) (hst : s ⊆ t) :=
  ProjectiveSpectrum.moduleRestrictionMaps
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
    (twistGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d)
    (chartDenom R n s) (chartDenom R n t)
    ⟨s.card, Finset.card_pos.2 hs, chartDenom_mem_homogeneousSubmodule n s⟩
    ⟨t.card, Finset.card_pos.2 (hs.mono hst), chartDenom_mem_homogeneousSubmodule n t⟩
    (basicOpen_chartDenom_le R n s t hst)

/-- The morphism `R[T₀, …, Tₙ][1/∏_{i ∈ s} Tᵢ] → R[T₀, …, Tₙ][1/∏_{i ∈ t} Tᵢ]` over `R[T₀, …, Tₙ]`.
-/
def chartLocalizedMap (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (s t : Finset (Fin (n + 1)))
    (hs : s.Nonempty) (hst : s ⊆ t)
    (z : LocalizedModule.Away (chartDenom R n s) (MvPolynomial (Fin (n + 1)) R)) :
    LocalizedModule.Away (chartDenom R n t) (MvPolynomial (Fin (n + 1)) R) :=
  (chartRestrictionMaps R n d s t hs hst).localizedMap z

/-- The localization map is linear over the polynomial ring. -/
theorem chartLocalizedMap_smul_poly (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (s t : Finset (Fin (n + 1))) (hs : s.Nonempty) (hst : s ⊆ t)
    (c : MvPolynomial (Fin (n + 1)) R)
    (z : LocalizedModule.Away (chartDenom R n s) (MvPolynomial (Fin (n + 1)) R)) :
    chartLocalizedMap R n d s t hs hst (c • z) = c • chartLocalizedMap R n d s t hs hst z := by
  simp only [chartLocalizedMap]
  exact LinearMap.CompatibleSMul.map_smul _ c z

/-- The morphism of localizations is the identity on polynomials. -/
theorem chartLocalizedMap_mk_one (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (s t : Finset (Fin (n + 1))) (hs : s.Nonempty) (hst : s ⊆ t)
    (m : MvPolynomial (Fin (n + 1)) R) :
    chartLocalizedMap R n d s t hs hst (LocalizedModule.mk m 1) = LocalizedModule.mk m 1 :=
  (chartRestrictionMaps R n d s t hs hst).map_mk m

/-- The localization map is additive. -/
theorem chartLocalizedMap_add (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (s t : Finset (Fin (n + 1))) (hs : s.Nonempty) (hst : s ⊆ t)
    (z w : LocalizedModule.Away (chartDenom R n s) (MvPolynomial (Fin (n + 1)) R)) :
    chartLocalizedMap R n d s t hs hst (z + w)
      = chartLocalizedMap R n d s t hs hst z + chartLocalizedMap R n d s t hs hst w :=
  map_add (chartRestrictionMaps R n d s t hs hst).localizedMap z w

/-- For `s ⊆ t`, `(∏_{i ∈ t} Tᵢ) ^ N = (∏_{i ∈ s} Tᵢ) ^ N · (∏_{i ∈ t \ s} Tᵢ) ^ N`. -/
private theorem chartDenom_pow_eq_mul_sdiff (R : Type u) [CommRing R] (n : ℕ)
    (s t : Finset (Fin (n + 1))) (hst : s ⊆ t) (N : ℕ) :
    chartDenom R n t ^ N = chartDenom R n s ^ N * chartDenom R n (t \ s) ^ N := by
  rw [chartDenom_mul_sdiff R n s t hst, mul_pow]

/-- Multiplication by a power of `∏_{i ∈ t} Tᵢ` is injective on the localization at it. -/
theorem chartDenom_pow_smul_injective_self (R : Type u) [CommRing R] (n : ℕ)
    (t : Finset (Fin (n + 1))) (N : ℕ) :
    Function.Injective fun z : LocalizedModule.Away (chartDenom R n t)
        (MvPolynomial (Fin (n + 1)) R) => chartDenom R n t ^ N • z := by
  refine Function.LeftInverse.injective
    (g := LocalizedModule.divBy (chartPow R n t N)) fun z => ?_
  have h := LocalizedModule.divBy_mul_by (chartPow R n t N) z
  rwa [Module.algebraMap_end_apply] at h

/-- For `s ⊆ t`, multiplication by a power of `∏_{i ∈ s} Tᵢ` is injective on `R[T₀, …, Tₙ][1/∏_{i ∈
t} Tᵢ]`. -/
theorem chartDenom_pow_smul_injective (R : Type u) [CommRing R] (n : ℕ)
    (s t : Finset (Fin (n + 1))) (hst : s ⊆ t) (N : ℕ) :
    Function.Injective fun z : LocalizedModule.Away (chartDenom R n t)
        (MvPolynomial (Fin (n + 1)) R) => chartDenom R n s ^ N • z := by
  intro z₁ z₂ h
  have h' : chartDenom R n s ^ N • z₁ = chartDenom R n s ^ N • z₂ := h
  refine chartDenom_pow_smul_injective_self R n t N ?_
  change chartDenom R n t ^ N • z₁ = chartDenom R n t ^ N • z₂
  rw [chartDenom_pow_eq_mul_sdiff R n s t hst, mul_comm, mul_smul, mul_smul, h']

/-- The morphism of localizations sends `x / (∏_{i ∈ s} Tᵢ) ^ N` to `(∏_{i ∈ t \ s} Tᵢ) ^ N x /
(∏_{i ∈ t} Tᵢ) ^ N`. -/
theorem chartLocalizedMap_mk (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (s t : Finset (Fin (n + 1))) (hs : s.Nonempty) (hst : s ⊆ t)
    (x : MvPolynomial (Fin (n + 1)) R) (N : ℕ) :
    chartLocalizedMap R n d s t hs hst (LocalizedModule.mk x (chartPow R n s N))
      = LocalizedModule.mk (x * chartDenom R n (t \ s) ^ N) (chartPow R n t N) := by
  have hsrc : chartDenom R n s ^ N • chartLocalizedMap R n d s t hs hst
        (LocalizedModule.mk x (chartPow R n s N))
      = (LocalizedModule.mk x 1 :
          LocalizedModule.Away (chartDenom R n t) (MvPolynomial (Fin (n + 1)) R)) :=
    ((chartLocalizedMap_smul_poly R n d s t hs hst _ _).symm.trans
      (congrArg (chartLocalizedMap R n d s t hs hst)
        (DCAG.ProjectiveCohomology.pow_smul_mk_pow (chartDenom R n s) x N))).trans
      (chartLocalizedMap_mk_one R n d s t hs hst x)
  have htgt : chartDenom R n s ^ N •
        (LocalizedModule.mk (x * chartDenom R n (t \ s) ^ N) (chartPow R n t N) :
          LocalizedModule.Away (chartDenom R n t) (MvPolynomial (Fin (n + 1)) R))
      = LocalizedModule.mk x 1 := by
    rw [LocalizedModule.smul'_mk]
    have harith : chartDenom R n s ^ N • (x * chartDenom R n (t \ s) ^ N)
        = (chartPow R n t N) • x := by
      change chartDenom R n s ^ N * (x * chartDenom R n (t \ s) ^ N) = chartDenom R n t ^ N * x
      rw [chartDenom_pow_eq_mul_sdiff R n s t hst]
      ring
    rw [harith, LocalizedModule.mk_cancel]
  exact chartDenom_pow_smul_injective R n s t hst N (hsrc.trans htgt.symm)

/-- The morphism of localizations is `R`-linear. -/
theorem chartLocalizedMap_smul (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (s t : Finset (Fin (n + 1))) (hs : s.Nonempty) (hst : s ⊆ t) (r : R)
    (z : LocalizedModule.Away (chartDenom R n s) (MvPolynomial (Fin (n + 1)) R)) :
    chartLocalizedMap R n d s t hs hst (r • z) = r • chartLocalizedMap R n d s t hs hst z := by
  induction z using LocalizedModule.induction_on with
  | h x u =>
    obtain ⟨N, hN⟩ := u.2
    obtain rfl : u = chartPow R n s N := Subtype.ext hN.symm
    rw [LocalizedModule.smul'_mk, chartLocalizedMap_mk, chartLocalizedMap_mk,
      LocalizedModule.smul'_mk, smul_mul_assoc]

/-- The morphism of localizations as an `R`-linear map. -/
def chartLocalizedLinearMap (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (s t : Finset (Fin (n + 1))) (hs : s.Nonempty) (hst : s ⊆ t) :
    LocalizedModule.Away (chartDenom R n s) (MvPolynomial (Fin (n + 1)) R) →ₗ[R]
      LocalizedModule.Away (chartDenom R n t) (MvPolynomial (Fin (n + 1)) R) where
  toFun := chartLocalizedMap R n d s t hs hst
  map_add' := chartLocalizedMap_add R n d s t hs hst
  map_smul' := chartLocalizedMap_smul R n d s t hs hst

/-! ### The localization map on Laurent monomials -/

/-- For `s ⊆ t`, the numerator of a Laurent monomial for the denominator `(∏_{i ∈ t} Tᵢ) ^ N` is
`(∏_{i ∈ t \ s} Tᵢ) ^ N` times that for `(∏_{i ∈ s} Tᵢ) ^ N`. -/
theorem numExp_add_shiftExp_sdiff {s t : Finset (Fin (n + 1))} (hst : s ⊆ t)
    {e : Fin (n + 1) → ℤ} (hout : ∀ i ∉ s, 0 ≤ e i) (N : ℕ) :
    numExp s e N + shiftExp n (t \ s) N = numExp t e N := by
  classical
  refine Finsupp.ext fun i => ?_
  rw [Finsupp.add_apply, numExp_apply, numExp_apply, shiftExp_apply]
  by_cases his : i ∈ s
  · simp [his, hst his]
  · have := hout i his
    by_cases hit : i ∈ t <;> simp [his, hit]
    lia

/-- The morphism of localizations sends a Laurent monomial to the same Laurent monomial. -/
theorem chartLocalizedMap_laurentFrac (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (s t : Finset (Fin (n + 1))) (hs : s.Nonempty) (hst : s ⊆ t) {e : Fin (n + 1) → ℤ}
    (he : e ∈ laurentMonomials n d (↑s : Set (Fin (n + 1)))) :
    chartLocalizedMap R n d s t hs hst (laurentFrac R n s e) = laurentFrac R n t e := by
  have houts : ∀ i ∉ s, 0 ≤ e i := fun i hi => he.2 i (by simpa using hi)
  have houtt : ∀ i ∉ t, 0 ≤ e i := fun i hi => houts i fun h => hi (hst h)
  have hint : ∀ i ∈ t, 0 ≤ e i + (clearDen t e : ℤ) := le_add_clearDen t e
  have hins : ∀ i ∈ s, 0 ≤ e i + (clearDen t e : ℤ) := fun i hi => hint i (hst hi)
  rw [laurentFrac_eq_mk (R := R) houts hins, laurentFrac_eq_mk (R := R) houtt hint,
    chartLocalizedMap_mk]
  congr 1
  rw [chartDenom_pow, MvPolynomial.monomial_mul_monomial, one_mul,
    numExp_add_shiftExp_sdiff hst houts]

/-! ### Naturality in the standard open -/

/-- The restriction of the sections of `𝒪(d)` is the morphism of localizations. -/
theorem coe_chartSectionsAddEquiv_map_homOfLE (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (s t : Finset (Fin (n + 1))) (hs : s.Nonempty) (hst : s ⊆ t)
    (x : chartSheafSections R n d s) :
    ((chartSectionsAddEquiv R n d t (hs.mono hst)
        (((twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d).val.map
          (homOfLE (basicOpen_chartDenom_le R n s t hst)).op).hom x) :
        LocalizedModule.Away (chartDenom R n t) (MvPolynomial (Fin (n + 1)) R)))
      = chartLocalizedMap R n d s t hs hst
          ((chartSectionsAddEquiv R n d s hs x :
            LocalizedModule.Away (chartDenom R n s) (MvPolynomial (Fin (n + 1)) R))) :=
  DCAG.ProjectiveCohomology.coe_sectionsTwistEquivAwayGrading_map_homOfLE
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
    (chartDenom_mem_homogeneousSubmodule n s) (Finset.card_pos.2 hs)
    (chartDenom_mem_homogeneousSubmodule n t) (Finset.card_pos.2 (hs.mono hst))
    (basicOpen_chartDenom_le R n s t hst) d x

/-- The isomorphism from the free module on the exponents to the part of degree `d` of the
localization, in terms of the basis. -/
theorem coe_twistChartEquivTwistSections_apply (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (s : Finset (Fin (n + 1))) (w : twistChart R n d (↑s : Set (Fin (n + 1)))) :
    twistChartEquivTwistSections R n d s w
      = (twistSectionsBasis R n d s).repr.symm
          (Finsupp.supportedEquivFinsupp (M := R) (R := R)
            (laurentMonomials n d (↑s : Set (Fin (n + 1)))) w) := rfl

/-- The inverse isomorphism, in terms of the basis. -/
theorem coe_twistChartEquivTwistSections_symm_apply (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (s : Finset (Fin (n + 1))) (y : twistSections R n d s) :
    (((twistChartEquivTwistSections R n d s).symm y :
        twistChart R n d (↑s : Set (Fin (n + 1)))) : (Fin (n + 1) → ℤ) →₀ R)
      = (((Finsupp.supportedEquivFinsupp (M := R) (R := R)
          (laurentMonomials n d (↑s : Set (Fin (n + 1))))).symm
            ((twistSectionsBasis R n d s).repr y)) : (Fin (n + 1) → ℤ) →₀ R) := rfl

/-- The isomorphism sends the basis vector of an exponent to the Laurent monomial. -/
theorem coe_twistChartEquivTwistSections_single (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (s : Finset (Fin (n + 1))) {e : Fin (n + 1) → ℤ}
    (he : e ∈ laurentMonomials n d (↑s : Set (Fin (n + 1))))
    (w : twistChart R n d (↑s : Set (Fin (n + 1))))
    (hw : (w : (Fin (n + 1) → ℤ) →₀ R) = Finsupp.single e 1) :
    ((twistChartEquivTwistSections R n d s w :
        LocalizedModule.Away (chartDenom R n s) (MvPolynomial (Fin (n + 1)) R)))
      = laurentFrac R n s e := by
  have hw' : w = (Finsupp.supportedEquivFinsupp (M := R) (R := R)
      (laurentMonomials n d (↑s : Set (Fin (n + 1))))).symm
        (Finsupp.single (⟨e, he⟩ : laurentMonomials n d (↑s : Set (Fin (n + 1)))) 1) :=
    Subtype.ext (by rw [hw, Finsupp.supportedEquivFinsupp_symm_single])
  rw [coe_twistChartEquivTwistSections_apply, hw', LinearEquiv.apply_symm_apply,
    Module.Basis.repr_symm_single_one]
  simp only [twistSectionsBasis, Module.Basis.coe_mk]

/-- The inverse isomorphism sends a Laurent monomial to the basis vector of its exponent. -/
theorem coe_twistChartEquivTwistSections_symm_basis (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (s : Finset (Fin (n + 1))) (e : laurentMonomials n d (↑s : Set (Fin (n + 1)))) :
    (((twistChartEquivTwistSections R n d s).symm (twistSectionsBasis R n d s e) :
        twistChart R n d (↑s : Set (Fin (n + 1)))) : (Fin (n + 1) → ℤ) →₀ R)
      = Finsupp.single (e : Fin (n + 1) → ℤ) 1 := by
  rw [coe_twistChartEquivTwistSections_symm_apply, Module.Basis.repr_self,
    Finsupp.supportedEquivFinsupp_symm_single]

/-- For `s ⊆ t`, the inclusion of the free modules on the exponents is the morphism of
localizations. -/
theorem coe_twistChartEquivTwistSections_inclusion (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (s t : Finset (Fin (n + 1))) (hs : s.Nonempty) (hst : s ⊆ t) (z : twistSections R n d s) :
    ((twistChartEquivTwistSections R n d t
        (Submodule.inclusion (twistChart_mono (R := R) (d := d) (Finset.coe_subset.2 hst))
          ((twistChartEquivTwistSections R n d s).symm z)) :
        LocalizedModule.Away (chartDenom R n t) (MvPolynomial (Fin (n + 1)) R)))
      = chartLocalizedMap R n d s t hs hst
          (z : LocalizedModule.Away (chartDenom R n s) (MvPolynomial (Fin (n + 1)) R)) := by
  have key :
      ((twistSections R n d t).subtype.comp
          ((twistChartEquivTwistSections R n d t).toLinearMap.comp
            ((Submodule.inclusion (twistChart_mono (R := R) (d := d)
                (Finset.coe_subset.2 hst))).comp
              (twistChartEquivTwistSections R n d s).symm.toLinearMap)))
        = (chartLocalizedLinearMap R n d s t hs hst).comp (twistSections R n d s).subtype := by
    refine (twistSectionsBasis R n d s).ext fun e => ?_
    have hw : ((Submodule.inclusion (twistChart_mono (R := R) (d := d)
            (Finset.coe_subset.2 hst))
          ((twistChartEquivTwistSections R n d s).symm (twistSectionsBasis R n d s e)) :
          twistChart R n d (↑t : Set (Fin (n + 1)))) : (Fin (n + 1) → ℤ) →₀ R)
        = Finsupp.single (e : Fin (n + 1) → ℤ) 1 := by
      rw [Submodule.coe_inclusion, coe_twistChartEquivTwistSections_symm_basis]
    have hb : ((twistSectionsBasis R n d s e : twistSections R n d s) :
        LocalizedModule.Away (chartDenom R n s) (MvPolynomial (Fin (n + 1)) R))
        = laurentFrac R n s (e : Fin (n + 1) → ℤ) := by
      simp only [twistSectionsBasis, Module.Basis.coe_mk]
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
      chartLocalizedLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [coe_twistChartEquivTwistSections_single R n d t
      (laurentMonomials_mono (Finset.coe_subset.2 hst) e.2) _ hw, hb,
      chartLocalizedMap_laurentFrac R n d s t hs hst e.2]
  exact DFunLike.congr_fun key z

/-- For `s ⊆ t`, the restriction of the sections of `𝒪(d)` from `D₊(∏_{i ∈ s} Tᵢ)` to `D₊(∏_{i ∈ t}
Tᵢ)` is the inclusion `twistChart R n d s ≤ twistChart R n d t`. -/
theorem chartSectionsAddEquivTwistChart_map_homOfLE (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (s t : Finset (Fin (n + 1))) (hs : s.Nonempty) (hst : s ⊆ t)
    (x : chartSheafSections R n d s) :
    chartSectionsAddEquivTwistChart R n d t (hs.mono hst)
        (((twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d).val.map
          (homOfLE (basicOpen_chartDenom_le R n s t hst)).op).hom x)
      = Submodule.inclusion (twistChart_mono (R := R) (d := d) (Finset.coe_subset.2 hst))
          (chartSectionsAddEquivTwistChart R n d s hs x) := by
  have hA : chartSectionsAddEquiv R n d t (hs.mono hst)
        (((twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d).val.map
          (homOfLE (basicOpen_chartDenom_le R n s t hst)).op).hom x)
      = twistChartEquivTwistSections R n d t
          (Submodule.inclusion (twistChart_mono (R := R) (d := d) (Finset.coe_subset.2 hst))
            ((twistChartEquivTwistSections R n d s).symm
              (chartSectionsAddEquiv R n d s hs x))) :=
    Subtype.ext ((coe_chartSectionsAddEquiv_map_homOfLE R n d s t hs hst x).trans
      (coe_twistChartEquivTwistSections_inclusion R n d s t hs hst
        (chartSectionsAddEquiv R n d s hs x)).symm)
  exact (congrArg (fun y : twistSections R n d t =>
      (twistChartEquivTwistSections R n d t).symm y) hA).trans
    ((twistChartEquivTwistSections R n d t).symm_apply_apply _)

end DCAG.ProjectiveSpace.Cohomology

end
