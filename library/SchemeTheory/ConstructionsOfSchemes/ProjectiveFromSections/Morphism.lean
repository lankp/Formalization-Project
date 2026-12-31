/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveFromSections/Morphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Basic

/-!
# The morphism to projective space defined by generating global sections

Let `X` be a scheme over `S`, `L` an invertible `𝒪_X`-module and `s₀, …, sₙ` global sections which
generate it. This is the morphism `φ_{(L, (s₀, …, sₙ))} : X ⟶ ℙⁿ_S` over `S` of [Stacks, Tag 01NE];
on the locus where `sᵢ` does not vanish it is given by the ratios `sₖ / sᵢ`.

## Main definitions

* `toProjectiveSpaceAtUniverse`: the morphism `X ⟶ ℙⁿ_ℤ` defined by an invertible `𝒪_X`-module with
  `n + 1` generating global sections.
* `toProjectiveSpaceOver`: the morphism `φ_{(L, (s₀, …, sₙ))} : X ⟶ ℙⁿ_S` defined by a morphism `f :
  X ⟶ S`, an invertible `𝒪_X`-module `L` and `n + 1` generating global sections of `L`.

## Main results

* `chart_agree`: the morphisms given by the ratios `sₖ / sᵢ` and `sₖ / sⱼ` agree where neither `sᵢ`
  nor `sⱼ` vanishes.
* `ι_toProjectiveSpaceAtUniverse`: on the locus where `sᵢ` does not vanish, the morphism to `ℙⁿ_ℤ`
  is given by the ratios `sₖ / sᵢ`.
* `ι_toProjectiveSpaceOver`: on the locus where `sᵢ` does not vanish, `φ_{(L, (s₀, …, sₙ))}` is
  given by the ratios `sₖ / sᵢ`.
* `toProjectiveSpaceOver_fst`: the morphism `φ_{(L, (s₀, …, sₙ))}` lies over `S`.

## References

* [Stacks Project, Tag 01ND](https://stacks.math.columbia.edu/tag/01ND)
* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.ProjectiveFromSections

variable {X : Scheme.{u}} {L : X.Modules} [DCAG.Ample.IsInvertibleModule X L] {n : ℕ}
  (s : Fin (n + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s)

/-- The morphism on the locus where `sᵢ` does not vanish, given by the ratios `sₖ / sᵢ`. -/
abbrev chartHom (i : Fin (n + 1)) : (nvCover s i).toScheme ⟶ projectiveSpaceAtUniverse.{u} n :=
  DCAG.SectionsToProjectiveSpace.toProjectiveSpaceAtUniverse (chartRatio s i)
    (span_range_chartRatio s i)

include hs in
/-- The morphisms given by the ratios `sₖ / sᵢ` and `sₖ / sⱼ` agree where neither `sᵢ` nor `sⱼ`
vanishes. -/
theorem chart_agree (i j : Fin (n + 1)) :
    pullback.fst (nvCover s i).ι (nvCover s j).ι ≫ chartHom s i =
      pullback.snd (nvCover s i).ι (nvCover s j).ι ≫ chartHom s j := by
  obtain ⟨g, hg⟩ := exists_hom_projectiveSpaceAtUniverse_of_generatesStalks s hs
  have hi : chartHom s i = (nvCover s i).ι ≫ g := (hg i).symm
  have hj : chartHom s j = (nvCover s j).ι ≫ g := (hg j).symm
  rw [hi, hj, ← Category.assoc, ← Category.assoc, pullback.condition]

/-- The morphism `X ⟶ ℙⁿ_ℤ` defined by an invertible `𝒪_X`-module with `n + 1` generating global
sections. -/
def toProjectiveSpaceAtUniverse : X ⟶ projectiveSpaceAtUniverse.{u} n :=
  (X.openCoverOfIsOpenCover (nvCover s)
      (isOpenCover_nvCover_of_generatesStalks s hs)).glueMorphisms (chartHom s)
    fun i j ↦ chart_agree s hs i j

/-- On the locus where `sᵢ` does not vanish, the morphism to `ℙⁿ_ℤ` is given by the ratios `sₖ /
sᵢ`. -/
theorem ι_toProjectiveSpaceAtUniverse (i : Fin (n + 1)) :
    (nvCover s i).ι ≫ toProjectiveSpaceAtUniverse s hs = chartHom s i :=
  (X.openCoverOfIsOpenCover (nvCover s)
    (isOpenCover_nvCover_of_generatesStalks s hs)).ι_glueMorphisms _ _ i

/-- The morphism `φ_{(L, (s₀, …, sₙ))} : X ⟶ ℙⁿ_S` defined by a morphism `f : X ⟶ S`, an invertible
`𝒪_X`-module `L` and `n + 1` generating global sections of `L`. -/
def toProjectiveSpaceOver {S : Scheme.{u}} (f : X ⟶ S) : X ⟶ projectiveSpaceOver n S :=
  DCAG.AmpleProjectiveImmersion.liftOver f (toProjectiveSpaceAtUniverse s hs)

/-- The morphism `φ_{(L, (s₀, …, sₙ))}` lies over `S`. -/
@[simp] theorem toProjectiveSpaceOver_fst {S : Scheme.{u}} (f : X ⟶ S) :
    toProjectiveSpaceOver s hs f ≫ pullback.fst (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} n)) = f :=
  DCAG.AmpleProjectiveImmersion.liftOver_fst _ _

/-- The composite of `φ_{(L, (s₀, …, sₙ))}` with the projection to `ℙⁿ_ℤ` is the morphism over `ℤ`.
-/
@[simp] theorem toProjectiveSpaceOver_snd {S : Scheme.{u}} (f : X ⟶ S) :
    toProjectiveSpaceOver s hs f ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
      toProjectiveSpaceAtUniverse s hs :=
  DCAG.AmpleProjectiveImmersion.liftOver_snd _ _

/-- On the locus where `sᵢ` does not vanish, `φ_{(L, (s₀, …, sₙ))}` is given by the ratios `sₖ /
sᵢ`. -/
theorem ι_toProjectiveSpaceOver {S : Scheme.{u}} (f : X ⟶ S) (i : Fin (n + 1)) :
    (nvCover s i).ι ≫ toProjectiveSpaceOver s hs f ≫
        projectiveSpaceOver.toIntegralAtUniverse n S = chartHom s i := by
  rw [toProjectiveSpaceOver_snd, ι_toProjectiveSpaceAtUniverse]

end DCAG.ProjectiveFromSections

end
