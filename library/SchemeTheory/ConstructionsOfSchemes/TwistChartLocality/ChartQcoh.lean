/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistChartLocality/ChartQcoh.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.Quasicoherent

/-!
# The inverse image of a twisting sheaf along a chart spectrum is quasi-coherent

The twisting sheaves on `Proj 𝒜` are quasi-coherent, and so are their inverse images along the chart
morphisms `AlgebraicGeometry.Proj.awayι`.

## Main results

* `DCAG.AlgebraicGeometry.TwistChartLocality.isQuasicoherent_twistingSheaf`: The twisting sheaf
  `𝒪(n)` on `Proj 𝒜` is quasi-coherent as an object of `(AlgebraicGeometry.Proj 𝒜).Modules`.
* `DCAG.AlgebraicGeometry.TwistChartLocality.isQuasicoherent_pullback_awayι_twistingSheaf`: The
  inverse image of the twisting sheaf `𝒪(n)` along the chart morphism `AlgebraicGeometry.Proj.awayι
  𝒜 f hf hd` is quasi-coherent.

## References

* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
* [Stacks Project, Tag 01MB](https://stacks.math.columbia.edu/tag/01MB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace DCAG.AlgebraicGeometry.TwistChartLocality

universe u w

variable {A : Type u} {σ : Type w} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The twisting sheaf `𝒪(n)` on `Proj 𝒜` is quasi-coherent as an object of
`(AlgebraicGeometry.Proj 𝒜).Modules`. -/
theorem isQuasicoherent_twistingSheaf (n : ℤ) :
    (show (AlgebraicGeometry.Proj 𝒜).Modules from
      ProjectiveSpectrum.Proj.twistingSheaf 𝒜 n).IsQuasicoherent :=
  inferInstanceAs (SheafOfModules.IsQuasicoherent.{u, u, u}
    (ProjectiveSpectrum.Proj.twistingSheaf 𝒜 n))

/-- The inverse image of the twisting sheaf `𝒪(n)` along the chart morphism
`AlgebraicGeometry.Proj.awayι 𝒜 f hf hd` is quasi-coherent. -/
theorem isQuasicoherent_pullback_awayι_twistingSheaf {d : ℕ} (hd : 0 < d) {f : A}
    (hf : f ∈ 𝒜 d) (n : ℤ) :
    ((Scheme.Modules.pullback (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd)).obj
      (show (AlgebraicGeometry.Proj 𝒜).Modules from
        ProjectiveSpectrum.Proj.twistingSheaf 𝒜 n)).IsQuasicoherent := by
  have := isQuasicoherent_twistingSheaf 𝒜 n
  exact AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback _ _

end DCAG.AlgebraicGeometry.TwistChartLocality
