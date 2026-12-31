/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/Functorial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Bijective

/-!
# Functoriality of the map of twists

For graded ring maps `φ : 𝒜 → ℬ` and `ψ : ℬ → 𝒞`, the map of sections of `𝒪(n)` attached to
`ψ ∘ φ` is the composite of those attached to `φ` and `ψ`.

## Main results

* `DCAG.ProjTwistComparison.fibreMap_comp`: the statement at a point.
* `DCAG.ProjTwistComparison.sectionsMap_comp`: the statement on sections.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite HomogeneousIdeal
open AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u

attribute [local instance_reducible] ProjectiveSpectrum.top

namespace DCAG.ProjTwistComparison

variable {A B C : Type u} {σ τ ρ : Type u}
  [CommRing A] [CommRing B] [CommRing C]
  [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  [SetLike ρ C] [AddSubgroupClass ρ C]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} {𝒞 : ℕ → ρ} [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]
  (φ : 𝒜 →+*ᵍ ℬ) (hφ : ℬ₊ ≤ 𝒜₊.map φ) (ψ : ℬ →+*ᵍ 𝒞) (hψ : 𝒞₊ ≤ ℬ₊.map ψ)
  (hψφ : 𝒞₊ ≤ 𝒜₊.map (ψ.comp φ))

/-- The map of local rings of a composite is the composite of the maps of local rings. -/
theorem fibreMap_comp (y : ProjectiveSpectrum 𝒞)
    (z : ModuleFiber (M := A) 𝒜 (ProjectiveSpectrum.comapFun (ψ.comp φ) hψφ y)) :
    fibreMap (ψ.comp φ) hψφ y z
      = fibreMap ψ hψ y (fibreMap φ hφ (ProjectiveSpectrum.comapFun ψ hψ y) z) :=
  DFunLike.congr_fun (Localization.localRingHom_comp
    (ProjectiveSpectrum.comapFun (ψ.comp φ) hψφ y).asHomogeneousIdeal.toIdeal
    (ProjectiveSpectrum.comapFun ψ hψ y).asHomogeneousIdeal.toIdeal
    y.asHomogeneousIdeal.toIdeal φ.toRingHom rfl ψ.toRingHom rfl) z

variable (n : ℤ)

/-- The map of sections of `𝒪(n)` attached to `ψ ∘ φ` is the composite of those attached to `φ` and
`ψ`. -/
theorem sectionsMap_comp (U : Opens (ProjectiveSpectrum.top 𝒜))
    (a : moduleSections 𝒜 (twistGrading (S := A) 𝒜 n) U) :
    sectionsMap (ψ.comp φ) hψφ n U a
      = sectionsMap ψ hψ n (U.comap (ProjectiveSpectrum.comap φ hφ))
          (sectionsMap φ hφ n U a) :=
  Subtype.ext (funext fun y ↦ fibreMap_comp φ hφ ψ hψ hψφ y.1 _)

end DCAG.ProjTwistComparison
