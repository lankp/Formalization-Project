/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/QuasiCoherent.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCohomologicalDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentDerivedPushforward
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Intersection.TorFormula.CoherentTorSheaves
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UnboundedDerivedDirectImage.QuasiCoherence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Basic

/-!
# Fourier-Mukai functors and quasi-coherent cohomology

Let `X` and `Y` be schemes over `S`, with `X ⟶ S` quasi-compact and quasi-separated, and let `K` be
a complex on `X ×_S Y` with quasi-coherent cohomology sheaves. Then the Fourier-Mukai functor `Φ_K`
maps `D_QCoh(𝒪_X)` into `D_QCoh(𝒪_Y)` [Stacks, Tag 0FYR].

## Main definitions

* `AlgebraicGeometry.quasiCoherentFourierMukai` — the restriction
  `Φ_K : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`, which is the "Fourier-Mukai functor on `D_QCoh`" of
  [Stacks, Tag 0FYQ].

## Main results

* `AlgebraicGeometry.isQuasicoherent_homology_fourierMukai`: the cohomology sheaves of `Φ_K(M)` are
  quasi-coherent if those of `M` are.

## References

* [Stacks Project, Tag 0FYR](https://stacks.math.columbia.edu/tag/0FYR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

-- The priority selects the standard derived categories over the locally small ones.
attribute [local instance 100000] HasDerivedCategory.standard

variable {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- Let `f : X ⟶ S` be quasi-compact and quasi-separated, and let `K` be a complex on `X ×_S Y` with
quasi-coherent cohomology sheaves. If the cohomology sheaves of `M` are quasi-coherent, so are those
of `Φ_K(M)` [Stacks, Tag 0FYR]. -/
@[stacks 0FYR]
theorem isQuasicoherent_homology_fourierMukai [QuasiCompact f] [QuasiSeparated f]
    (K : DerivedCategory (Limits.pullback f g).Modules)
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor (Limits.pullback f g).Modules j).obj
      K).IsQuasicoherent)
    (M : DerivedCategory X.Modules)
    (hM : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj M).IsQuasicoherent)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((fourierMukai f g K).obj M)).IsQuasicoherent := by
  have hpull : ∀ j : ℤ, ((DerivedCategory.homologyFunctor (Limits.pullback f g).Modules j).obj
      ((fourierMukaiPullback f g).obj M)).IsQuasicoherent := fun j ↦
    DCAG.Duality.isQuasicoherent_homology_derivedPullback_anyModel
      (Limits.pullback.fst f g) M hM j
  have htens : ∀ j : ℤ, ((DerivedCategory.homologyFunctor (Limits.pullback f g).Modules j).obj
      ((fourierMukaiTensor f g K).obj
        ((fourierMukaiPullback f g).obj M))).IsQuasicoherent := fun j ↦
    TorFormula.isQuasicoherent_homology_derivedTensor (Limits.pullback f g)
      ((fourierMukaiPullback f g).obj M) K hpull hK j
  exact isQuasicoherent_derivedPushforward (Limits.pullback.snd f g)
    ⟨(fourierMukaiTensor f g K).obj ((fourierMukaiPullback f g).obj M), htens⟩ i

/-- **The Fourier-Mukai functor on the quasi-coherent derived categories**, which is the
restriction `Φ_K : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` named in [Stacks, Tag 0FYQ]. It exists under the
hypotheses of [Stacks, Tag 0FYR]. -/
def quasiCoherentFourierMukai [QuasiCompact f] [QuasiSeparated f]
    (K : DerivedCategory (Limits.pullback f g).Modules)
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor (Limits.pullback f g).Modules j).obj
      K).IsQuasicoherent) :
    QuasicoherentDerivedCategory X ⥤ QuasicoherentDerivedCategory Y :=
  fourierMukaiOn f g K _ _ fun M =>
    isQuasicoherent_homology_fourierMukai f g K hK M.obj M.property

end AlgebraicGeometry
