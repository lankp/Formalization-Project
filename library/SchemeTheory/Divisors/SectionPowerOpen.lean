/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/SectionPowerOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.NonvanishingLocusRestrict
public import SchemeTheory.PropertiesOfSchemes.TensorSectionPower.Basic
public import SchemeTheory.PropertiesOfSchemes.TensorSectionProduct.Basic

/-!
# Powers of a section over an open, and the affineness of its nonvanishing locus

Let `X` be a scheme, `N` an invertible `𝒪_X`-module and `s` a section of `N` over an open `U`. The
nonvanishing locus of `s` is that of `s ^ m` for `m ≥ 1`. It is an open of `X`, and it is affine if
and only if the nonvanishing locus of the corresponding global section on the open subscheme `U` is.

## Main definitions

* `DCAG.SectionPowerOpen.nonvanishingOpenOn`: the nonvanishing locus of a section over an open, as
  an open of `X`

## Main results

* `DCAG.SectionPowerOpen.nonvanishingLocusOn_secPow`: `U_{s ^ (k+1)} = U_s`: the nonvanishing locus
  over an open `U` of the `(k+1)`-st power of a section of an invertible module is the nonvanishing
  locus of the section itself
* `DCAG.SectionPowerOpen.mem_nonvanishingLocusOn_secPow_iff`: over an open `U`, the `(k+1)`-st power
  of a section `u` of `M` is nonvanishing at a point exactly when `u` is
* `DCAG.SectionPowerOpen.isOpen_nonvanishingLocusOn`: the nonvanishing locus of a section over an
  open is an open subset of `X`
* `DCAG.SectionPowerOpen.nonvanishingOpenOn_eq_image`: `U_s` is the image along `U.ι` of the
  nonvanishing open upstairs
* `DCAG.SectionPowerOpen.isAffineOpen_nonvanishingOpenOn_iff`

## References

* [Stacks Project, Tag 0AYM](https://stacks.math.columbia.edu/tag/0AYM)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open DCAG.Ample
open DCAG.NonvanishingLocusRestrict (nonvanishingLocusOn mem_nonvanishingLocusOn_iff
  nonvanishingLocusOn_subset restrictSection nonvanishingLocus_restrictSection)
open DCAG.TensorSectionPower (powObj secPow)

universe u

namespace DCAG.SectionPowerOpen

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.TensorSectionNonvanishing.isInvertibleModule_tensorObj

variable {X : Scheme.{u}}

/-! ### The nonvanishing locus of a power of a section over an open -/

section Power

variable (M : X.Modules) [IsInvertibleModule X M] {U : X.Opens}

/-- Over an open `U`, the `(k+1)`-st power of a section `u` of `M` is nonvanishing at a point
exactly when `u` is. -/
theorem mem_nonvanishingLocusOn_secPow_iff (u : Γ(M, U)) (k : ℕ) {y : X} (hy : y ∈ U) :
    y ∈ nonvanishingLocusOn (powObj M k) U (secPow M u k) ↔ y ∈ nonvanishingLocusOn M U u := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
      refine Iff.trans (mem_nonvanishingLocusOn_iff (powObj M (k + 1)) U hy) ?_
      refine Iff.trans
        (DCAG.TensorSectionProduct.germ_tensorSection_notMem_maximalSmul_iff
          (secPow M u k) u hy) ?_
      exact Iff.trans
        (and_congr (Iff.trans (mem_nonvanishingLocusOn_iff (powObj M k) U hy).symm ih)
          (mem_nonvanishingLocusOn_iff M U hy).symm)
        and_self_iff

/-- `U_{s ^ (k+1)} = U_s`: the nonvanishing locus over an open `U` of the `(k+1)`-st power of a
section of an invertible module is the nonvanishing locus of the section itself. -/
theorem nonvanishingLocusOn_secPow (u : Γ(M, U)) (k : ℕ) :
    nonvanishingLocusOn (powObj M k) U (secPow M u k) = nonvanishingLocusOn M U u :=
  Set.ext fun _ =>
    ⟨fun h => (mem_nonvanishingLocusOn_secPow_iff M u k h.1).mp h,
      fun h => (mem_nonvanishingLocusOn_secPow_iff M u k h.1).mpr h⟩

end Power

/-! ### The nonvanishing locus over an open is open -/

section Open

variable (N : X.Modules) [IsInvertibleModule X N] (U : X.Opens)

omit [IsInvertibleModule X N] in
/-- The nonvanishing locus over `U` of a section `s` of `N` is the image along `U.ι` of the
nonvanishing locus on `U.toScheme` of the global section of `U.ι^* N` corresponding to `s`. -/
theorem image_nonvanishingLocus_restrictSection (s : Γ(N, U)) :
    U.ι.base '' DCAG.Ample.nonvanishingLocus
        (DCAG.AmpleLocallyClosed.pullbackModule U.ι N) (restrictSection U N s) =
      nonvanishingLocusOn N U s := by
  rw [nonvanishingLocus_restrictSection, Set.image_preimage_eq_inter_range,
    Scheme.Opens.range_ι]
  exact Set.inter_eq_self_of_subset_left (nonvanishingLocusOn_subset N U s)

/-- The nonvanishing locus of a section over an open is an open subset of `X`. -/
theorem isOpen_nonvanishingLocusOn (s : Γ(N, U)) : IsOpen (nonvanishingLocusOn N U s) := by
  rw [← image_nonvanishingLocus_restrictSection N U s]
  exact U.ι.isOpenEmbedding.isOpenMap _
    (DCAG.NonvanishingOpen.isOpen_nonvanishingLocus U.toScheme
      (DCAG.AmpleLocallyClosed.pullbackModule U.ι N) (restrictSection U N s))

/-- The nonvanishing locus of a section over an open, as an open of `X`. -/
def nonvanishingOpenOn (s : Γ(N, U)) : X.Opens :=
  ⟨nonvanishingLocusOn N U s, isOpen_nonvanishingLocusOn N U s⟩

/-- The underlying set of `nonvanishingOpenOn N U s` is `nonvanishingLocusOn N U s`. -/
@[simp]
theorem coe_nonvanishingOpenOn (s : Γ(N, U)) :
    (nonvanishingOpenOn N U s : Set X) = nonvanishingLocusOn N U s := rfl

/-- `U_s` is the image along `U.ι` of the nonvanishing open upstairs. -/
theorem nonvanishingOpenOn_eq_image (s : Γ(N, U)) :
    nonvanishingOpenOn N U s =
      U.ι ''ᵁ DCAG.NonvanishingOpen.nonvanishingOpen U.toScheme
        (DCAG.AmpleLocallyClosed.pullbackModule U.ι N) (restrictSection U N s) :=
  Opens.ext (by
    rw [coe_nonvanishingOpenOn, Scheme.Hom.coe_image, ← image_nonvanishingLocus_restrictSection,
      DCAG.NonvanishingOpen.coe_nonvanishingOpen])

/-- The nonvanishing locus over `U` of a section `s` of `N` is an affine open of `X` exactly when
the nonvanishing open on `U.toScheme` of the corresponding global section of `U.ι^* N` is an affine
open of `U.toScheme`. -/
theorem isAffineOpen_nonvanishingOpenOn_iff (s : Γ(N, U)) :
    IsAffineOpen (nonvanishingOpenOn N U s) ↔
      IsAffineOpen (DCAG.NonvanishingOpen.nonvanishingOpen U.toScheme
        (DCAG.AmpleLocallyClosed.pullbackModule U.ι N) (restrictSection U N s)) := by
  rw [nonvanishingOpenOn_eq_image]
  exact U.ι.isAffineOpen_iff_of_isOpenImmersion

end Open

end DCAG.SectionPowerOpen

end
