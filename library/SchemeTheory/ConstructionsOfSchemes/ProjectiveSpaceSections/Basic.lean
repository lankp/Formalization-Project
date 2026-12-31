/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceSections/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import SchemeTheory.ConstructionsOfSchemes.SectionDivision.Basic

/-!
# The morphisms to projective space on the nonvanishing loci of sections

Let `X` be a scheme, `L` an invertible `𝒪_X`-module and `s₀, …, sₙ` global sections of `L`. On the
locus `X_{sᵢ}` where `sᵢ` does not vanish, the ratios `sₖ / sᵢ` define a morphism `X_{sᵢ} ⟶ ℙⁿ`. If
the `X_{sᵢ}` cover `X`, these glue to the morphism `X ⟶ ℙⁿ` given by `L` and the `sᵢ`
([Stacks, Tag 01NE]).

## Main definitions

* `chartRatio`: the ratio `sₖ / sᵢ`, a global function on `X_{sᵢ}`.
* `chartHom`: the ring homomorphism `ℤ[T₀, …, Tₙ] → Γ(X_{sᵢ}, 𝒪)`, `Tₖ ↦ sₖ / sᵢ`.
* `chartMorphism`: the morphism `X_{sᵢ} ⟶ ℙⁿ` defined by the functions `s₀/sᵢ, …, sₙ/sᵢ`.

## Main results

* `map_irrelevant_chartHom_eq_top`: the image of the irrelevant ideal under `chartHom` generates the
  unit ideal.

## References

* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Limits
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace DCAG.ProjectiveSpaceSections

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The ring homomorphism from `ULift ℤ` to a commutative ring. -/
noncomputable def baseHom (R : Type u) [CommRing R] : ULift.{u} ℤ →+* R :=
  (Int.castRingHom R).comp (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toRingHom

variable {X : Scheme.{u}} (L : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf (structureSheafRing X.toRingedSpace).property L]

/-- The locus where a global section of an invertible module does not vanish, as an open of the
scheme. -/
noncomputable def nonvanishingChart (s : L.sections) : X.Opens :=
  SheafOfModules.nonvanishingOpen (X := X.toRingedSpace) L s

/-- The ratio `sₖ / sᵢ`, a global function on `X_{sᵢ}`. -/
noncomputable def chartRatio {n : ℕ} (s : Fin (n + 1) → L.sections) (i k : Fin (n + 1)) :
    Γ((nonvanishingChart L (s i)).toScheme, ⊤) :=
  (nonvanishingChart L (s i)).topIso.inv.hom
    (SheafOfModules.divBySection (X := X.toRingedSpace) L (s i) le_rfl ((s k).eval (op _)))

/-- On `X_{sᵢ}` the ratio `sᵢ / sᵢ` is `1`. -/
@[simp] theorem chartRatio_self {n : ℕ} (s : Fin (n + 1) → L.sections) (i : Fin (n + 1)) :
    chartRatio L s i i = 1 :=
  (congrArg (nonvanishingChart L (s i)).topIso.inv.hom
      (SheafOfModules.divBySection_self (X := X.toRingedSpace) L (s i) le_rfl)).trans
    (map_one _)

/-- The ring homomorphism `ℤ[T₀, …, Tₙ] → Γ(X_{sᵢ}, 𝒪)`, `Tₖ ↦ sₖ / sᵢ`. -/
noncomputable def chartHom {n : ℕ} (s : Fin (n + 1) → L.sections) (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) (ULift.{u} ℤ) →+*
      Γ((nonvanishingChart L (s i)).toScheme, ⊤) :=
  MvPolynomial.eval₂Hom (baseHom _) (fun k ↦ chartRatio L s i k)

/-- The homomorphism `chartHom` sends `Tₖ` to `sₖ / sᵢ`. -/
@[simp] theorem chartHom_X {n : ℕ} (s : Fin (n + 1) → L.sections) (i k : Fin (n + 1)) :
    chartHom L s i (MvPolynomial.X k) = chartRatio L s i k :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- The homomorphism `chartHom` for `sᵢ` sends `Tᵢ` to `1`. -/
theorem chartHom_X_self {n : ℕ} (s : Fin (n + 1) → L.sections) (i : Fin (n + 1)) :
    chartHom L s i (MvPolynomial.X i) = 1 := by
  rw [chartHom_X, chartRatio_self]

/-- Each variable `Tₖ` is homogeneous of degree one. -/
private theorem X_mem_homogeneousSubmodule_one {n : ℕ} (k : Fin (n + 1)) :
    (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) (ULift.{u} ℤ)) ∈
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ) 1 :=
  (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X _ k)

/-- The image of the irrelevant ideal under `chartHom` generates the unit ideal. -/
theorem map_irrelevant_chartHom_eq_top {n : ℕ} (s : Fin (n + 1) → L.sections)
    (i : Fin (n + 1)) :
    (HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))).toIdeal.map
      (chartHom L s i) = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← chartHom_X_self L s i]
  exact Ideal.mem_map_of_mem _
    (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (X_mem_homogeneousSubmodule_one i))

/-- The morphism `X_{sᵢ} ⟶ ℙⁿ` defined by the functions `s₀/sᵢ, …, sₙ/sᵢ`. -/
noncomputable def chartMorphism {n : ℕ} (s : Fin (n + 1) → L.sections) (i : Fin (n + 1)) :
    (nonvanishingChart L (s i)).toScheme ⟶ projectiveSpaceAtUniverse.{u} n :=
  Proj.fromOfGlobalSections (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))
    (chartHom L s i) (map_irrelevant_chartHom_eq_top L s i)

/-- The preimage of `D₊(Tₖ)` under the morphism `X_{sᵢ} ⟶ ℙⁿ` is the locus where `sₖ / sᵢ` does not
vanish. -/
theorem chartMorphism_preimage_basicOpen {n : ℕ} (s : Fin (n + 1) → L.sections)
    (i k : Fin (n + 1)) :
    chartMorphism L s i ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))
          (MvPolynomial.X k)
      = (nonvanishingChart L (s i)).toScheme.basicOpen (chartRatio L s i k) := by
  rw [← chartHom_X L s i k]
  exact Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ Nat.one_pos
    (X_mem_homogeneousSubmodule_one k)

end DCAG.ProjectiveSpaceSections

end
