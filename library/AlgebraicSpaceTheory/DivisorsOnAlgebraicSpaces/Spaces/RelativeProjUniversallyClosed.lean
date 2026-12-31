/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjUniversallyClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProj
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.Divisors.RelativeProj.UniversallyClosed
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence

/-!
# The relative Proj is universally closed

Let `π : P ⟶ X` be the relative Proj of a graded algebra `𝒜` on an algebraic space `X`.  If `𝒜₀` is
integral over the structure sheaf and `𝒜` is of finite type over `𝒜₀`, then `π` is universally
closed (Stacks 084H).

## Main results

* `AlgebraicGeometry.Space.universallyClosed_relativeProj`: `π` is universally closed.

## References

* [Stacks Project, Tag 084H](https://stacks.math.columbia.edu/tag/084H)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

namespace RelativeProjChart

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {π : P ⟶ X}
    {t : DCAG.RelativeProj.Situation.{u}} (d : RelativeProjChart B S hS π t)

/-- If the relative Proj on the chart is universally closed, then so is the base change of `π` to
the chart. -/
theorem universallyClosed_pullback_fst
    (hQ : _root_.AlgebraicGeometry.UniversallyClosed t.relativeProjToBase) :
    UniversallyClosed B S hS (pullback.fst d.chartHom π) := by
  have hmap : _root_.AlgebraicGeometry.UniversallyClosed
      ((BigFppfOver.toScheme B S hS).map d.projHom) :=
    d.map_projHom_property (@_root_.AlgebraicGeometry.UniversallyClosed.{u})
      MorphismProperty.IsStableUnderBaseChange.respectsIso hQ
  have hpre := presheaf_yoneda_map_of_inverseImage B S hS
    _root_.AlgebraicGeometry.universallyClosed_isStableUnderBaseChange d.projHom hmap
  have hyon : UniversallyClosed B S hS (yoneda.map d.projHom) :=
    universallyClosed_of_presheaf_universallyClosed B S hS hpre
  have hc := universallyClosed_comp B S hS
    (isAlgebraicSpace_yoneda B S hS d.proj) (isAlgebraicSpace_yoneda B S hS d.chart)
    d.isPullback.flip.isoPullback.inv (yoneda.map d.projHom)
    (universallyClosed_of_isIso B S hS d.isPullback.flip.isoPullback.inv) hyon
  rwa [d.isPullback.flip.isoPullback_inv_fst] at hc

end RelativeProjChart

section Main

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 084H.**  If `𝒜₀` is integral over the structure sheaf and `𝒜` is of finite type over
`𝒜₀`, then `π : P ⟶ X` is universally closed. -/
@[stacks 084H]
theorem universallyClosed_relativeProj {X P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (π : P ⟶ X)
    {t : DCAG.RelativeProj.Situation.{u}} (d : RelativeProjChart B S hS π t)
    (hint : t.IsIntegralInDegreeZero) (hft : t.IsFiniteTypeOverDegreeZero) :
    UniversallyClosed B S hS π :=
  universallyClosed_of_etale_atlas B S hS hX π d.chart d.chartHom
    (isSurjective_of_presheafSurjective B S hS d.chartHom d.chartHom_surjective)
    ((isEtale_iff_presheaf_of_yoneda B S hS d.chartHom).2 d.chartHom_etale)
    (d.universallyClosed_pullback_fst
      (DCAG.RelativeProj.Situation.universallyClosed_relativeProjToBase_of_isIntegralInDegreeZero
        t hint hft))

end Main

end AlgebraicGeometry.Space

end
