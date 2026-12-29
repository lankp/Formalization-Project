/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/Functorial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Bijective

/-!
# Functoriality of the twist comparison

Let `φ : 𝒜 →+*ᵍ ℬ` and `ψ : ℬ →+*ᵍ 𝒞` be homomorphisms of nonnegatively graded rings with
`ℬ₊ ≤ 𝒜₊.map φ` and `𝒞₊ ≤ ℬ₊.map ψ`, so that
`AlgebraicGeometry.Proj.map (ψ.comp φ) = Proj.map ψ ≫ Proj.map φ` by
`AlgebraicGeometry.Proj.map_comp`. This file proves that the twist comparison of
`library/SchemeTheory/ConstructionsOfSchemes/RelativeProj/Twist/Comparison.lean` is functorial in
the
homomorphism: the comparison attached to `ψ.comp φ` is the comparison attached to `φ` followed by
the comparison attached to `ψ`.

The mathematical content is a single line. The comparison is defined pointwise, its fibre at a
homogeneous prime is `Localization.localRingHom`, and `Localization.localRingHom_comp` says that
the localization of a composite is the composite of the localizations. Everything else is
bookkeeping about which open one is working over, and here there is none to do: the preimage of an
open under `Proj.map` of a composite *is* its two-step preimage, definitionally
(`comp_preimage`), because `ProjectiveSpectrum.comapFun` of a composite is the composite of the
`comapFun`s, definitionally (`comapFun_comp`).

That is why the results below are stated at the level of
`DCAG.ProjTwistComparison.sectionsMap` rather than as an equation between morphisms of sheaves
of modules. `DCAG.ProjTwistComparison.twistMap` is an adjoint transpose, so an equation between
`twistMap (ψ.comp φ)` and the composite of the two `twistMap`s cannot even be *stated* without
transporting along `AlgebraicGeometry.Proj.map_comp` — the two sides live over
`Scheme.Modules.pullback (Proj.map (ψ.comp φ))` and
`Scheme.Modules.pullback (Proj.map ψ) ⋙ Scheme.Modules.pullback (Proj.map φ)`, which are not
definitionally equal functors — and then proving it means computing with that transport. The
sections form needs none of that, and it is what the consumers need: `IsIso (twistMap φ)` is
decided by bijectivity on sections
(`DCAG.ProjTwistComparison.isIso_twistMap_of_bijective`), and bijectivity composes.

## Main results

* `DCAG.ProjTwistComparison.fibreMap_comp`: **the fibre comparison is functorial.** This is
  `Localization.localRingHom_comp`.
* `DCAG.ProjTwistComparison.sectionsMap_comp` and
  `DCAG.ProjTwistComparison.sectionsMap_comp'`: **the comparison on sections is functorial**,
  as a pointwise identity and as an equality of functions.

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

/-- **The fibre comparison is functorial.** At a point of `Proj 𝒞` the localization of a composite
of homomorphisms of graded rings is the composite of the localizations; this is
`Localization.localRingHom_comp`, and it is the whole mathematical content of the functoriality of
the twist comparison. -/
theorem fibreMap_comp (y : ProjectiveSpectrum 𝒞)
    (z : ModuleFiber (M := A) 𝒜 (ProjectiveSpectrum.comapFun (ψ.comp φ) hψφ y)) :
    fibreMap (ψ.comp φ) hψφ y z
      = fibreMap ψ hψ y (fibreMap φ hφ (ProjectiveSpectrum.comapFun ψ hψ y) z) :=
  DFunLike.congr_fun (Localization.localRingHom_comp
    (ProjectiveSpectrum.comapFun (ψ.comp φ) hψφ y).asHomogeneousIdeal.toIdeal
    (ProjectiveSpectrum.comapFun ψ hψ y).asHomogeneousIdeal.toIdeal
    y.asHomogeneousIdeal.toIdeal φ.toRingHom rfl ψ.toRingHom rfl) z

variable (n : ℤ)

/-- **The comparison on sections is functorial.** The comparison attached to a composite of
homomorphisms of graded rings is, on sections over an open `U` of `Proj 𝒜`, the composite of the
two comparisons; no identification of opens is needed, because the preimage of `U` under
`Proj.map` of the composite *is* its two-step preimage (`comp_preimage`). -/
theorem sectionsMap_comp (U : Opens (ProjectiveSpectrum.top 𝒜))
    (a : moduleSections 𝒜 (twistGrading (S := A) 𝒜 n) U) :
    sectionsMap (ψ.comp φ) hψφ n U a
      = sectionsMap ψ hψ n (U.comap (ProjectiveSpectrum.comap φ hφ))
          (sectionsMap φ hφ n U a) :=
  Subtype.ext (funext fun y => fibreMap_comp φ hφ ψ hψ hψφ y.1 _)

/-- `sectionsMap` of a composite, as an equality of functions. -/
theorem sectionsMap_comp' (U : Opens (ProjectiveSpectrum.top 𝒜)) :
    sectionsMap (ψ.comp φ) hψφ n U
      = sectionsMap ψ hψ n (U.comap (ProjectiveSpectrum.comap φ hφ)) ∘
          sectionsMap φ hφ n U :=
  funext (sectionsMap_comp φ hφ ψ hψ hψφ n U)

end DCAG.ProjTwistComparison

end
