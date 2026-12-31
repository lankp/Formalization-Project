/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/IdealPowerShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientMap
public import SchemeTheory.PropertiesOfSchemes.SubobjectSubmodule

/-!
# The short exact sequence of a power of an ideal

Let `I` be a quasi-coherent ideal of a scheme `X` and `M` an `𝒪_X`-module.

## Main definitions

* `DCAG.Algebraization.idealPowerQuotientShortComplex`: the sequence `0 ⟶ I ^ n M ⟶ M ⟶ M / I ^ n M
  ⟶ 0`.
* `DCAG.Algebraization.idealPowerQuotientShortComplexMap`: the homomorphism from the sequence of `m`
  to that of `n ≤ m`.

## Main results

* `DCAG.Algebraization.idealPowerQuotientShortComplex_shortExact`: the sequence is exact.

## References

* [Stacks Project, Tag 02OB](https://stacks.math.columbia.edu/tag/02OB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

variable {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℕ) (M : X.Modules)

/-- The sequence `I ^ n M ⟶ M ⟶ M / I ^ n M`. -/
public def idealPowerQuotientShortComplex : ShortComplex X.Modules :=
  ShortComplex.mk (C := X.Modules) (idealPowerMultiple I n M).ι
    (cokernel.π (C := X.Modules) (idealPowerMultiple I n M).ι) (cokernel.condition _)

/-- The middle term of `idealPowerQuotientShortComplex I n M` is `M`. -/
@[simp]
public lemma idealPowerQuotientShortComplex_X₂ :
    (idealPowerQuotientShortComplex I n M).X₂ = M := rfl

/-- The third term of `idealPowerQuotientShortComplex I n M` is `idealPowerQuotient I n M`. -/
@[simp]
public lemma idealPowerQuotientShortComplex_X₃ :
    (idealPowerQuotientShortComplex I n M).X₃ = idealPowerQuotient I n M := rfl

/-- The first homomorphism of `idealPowerQuotientShortComplex I n M` is the inclusion. -/
@[simp]
public lemma idealPowerQuotientShortComplex_f :
    (idealPowerQuotientShortComplex I n M).f = (idealPowerMultiple I n M).ι := rfl

/-- The second homomorphism of `idealPowerQuotientShortComplex I n M` is the projection. -/
@[simp]
public lemma idealPowerQuotientShortComplex_g :
    (idealPowerQuotientShortComplex I n M).g =
      cokernel.π (C := X.Modules) (idealPowerMultiple I n M).ι :=
  rfl

/-- The sequence `0 ⟶ I ^ n M ⟶ M ⟶ M / I ^ n M ⟶ 0` is exact. -/
public lemma idealPowerQuotientShortComplex_shortExact :
    (idealPowerQuotientShortComplex I n M).ShortExact :=
  ShortComplex.shortExact_mk_cokernel_π (C := X.Modules) (idealPowerMultiple I n M).ι

variable {n}

/-- For `n ≤ m`, the homomorphism from the sequence of `m` to that of `n` which is the identity on
`M`. -/
public def idealPowerQuotientShortComplexMap {m : ℕ} (h : n ≤ m) :
    idealPowerQuotientShortComplex I m M ⟶ idealPowerQuotientShortComplex I n M where
  τ₁ := submoduleInclusion (idealPowerMultiple_antitone I M h)
  τ₂ := 𝟙 M
  τ₃ := idealPowerQuotientDrop I h M
  comm₁₂ :=
    (submoduleInclusion_comp_ι (idealPowerMultiple_antitone I M h)).trans
      (Category.comp_id _).symm
  comm₂₃ := (Category.id_comp _).trans (idealPowerQuotientDrop_π I h M).symm

/-- The first component of `idealPowerQuotientShortComplexMap I M h` is the inclusion `I ^ m M ⟶ I ^
n M`. -/
@[simp]
public lemma idealPowerQuotientShortComplexMap_τ₁ {m : ℕ} (h : n ≤ m) :
    (idealPowerQuotientShortComplexMap I M h).τ₁ =
      submoduleInclusion (idealPowerMultiple_antitone I M h) := rfl

/-- The second component of `idealPowerQuotientShortComplexMap I M h` is the identity. -/
@[simp]
public lemma idealPowerQuotientShortComplexMap_τ₂ {m : ℕ} (h : n ≤ m) :
    (idealPowerQuotientShortComplexMap I M h).τ₂ = 𝟙 M := rfl

/-- The third component of `idealPowerQuotientShortComplexMap I M h` is `idealPowerQuotientDrop I h
M`. -/
@[simp]
public lemma idealPowerQuotientShortComplexMap_τ₃ {m : ℕ} (h : n ≤ m) :
    (idealPowerQuotientShortComplexMap I M h).τ₃ = idealPowerQuotientDrop I h M := rfl

end DCAG.Algebraization

end
