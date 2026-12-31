/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceHigherDirectImage/Vanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.CechCohomologyInTheDerivedCategory
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistTensorPow
public import SchemeTheory.LimitsOfSchemes.SituationProjective
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Higher direct images of the twists outside the relative dimension

Let `f : ℙⁿ_S ⟶ S` be the structure morphism.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.twistOverPullbackIso`: the twists `𝒪(d)`
  are stable under base change.

## Main results

* `ProjectiveSpaceHigherDirectImage.isZero_rightDerivedPlus_pushforward_twistOver`: `R^q f_* 𝒪(d) =
  0` for `q < 0` and for `q > n`.

## References

* [Stacks Project, Tag 01XW](https://stacks.math.columbia.edu/tag/01XW)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage

open DCAG.AlgebraicGeometry.ProjTwistTensorPow

attribute [local instance] HasDerivedCategory.standard

/-- The pullback of `𝒪(d)` along `ℙⁿ_{S'} ⟶ ℙⁿ_S` is `𝒪(d)`. -/
def twistOverPullbackIso (n : ℕ) {S' S : Scheme.{u}} (g : S' ⟶ S) (d : ℤ) :
    (Scheme.Modules.pullback (projectiveSpaceOverMap n g)).obj (twistOver n S d) ≅
      twistOver n S' d :=
  (Scheme.Modules.pullbackComp (projectiveSpaceOverMap n g)
      (projectiveSpaceOver.toIntegralAtUniverse n S)).app _ ≪≫
    (Scheme.Modules.pullbackCongr (projectiveSpaceOverMap_snd n g)).app _

/-- The module `𝒪(d)` on `ℙⁿ_S` is quasi-coherent. -/
instance isQuasicoherent_twistOver (n : ℕ) (S : Scheme.{u}) (d : ℤ) :
    (twistOver n S d).IsQuasicoherent :=
  DCAG.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule _

/-- For `f : ℙⁿ_S ⟶ S` and every `d`, `R^q f_* 𝒪(d) = 0` for `q < 0` and for `q > n`. -/
@[sga "6 III 2.2.2" "special case", sga "7 XI 1.1" "partial"]
theorem isZero_rightDerivedPlus_pushforward_twistOver
    (n : ℕ) (S : Scheme.{u}) (d : ℤ) (q : ℤ) (hq : q < 0 ∨ (n : ℤ) < q) :
    IsZero (((Scheme.Modules.pushforward (projectiveSpaceOver n S ↘ S)).rightDerivedPlus q).obj
      (twistOver n S d)) := by
  rcases hq with hq | hq
  · exact DCAG.RightDerivedPlus.isZero_rightDerivedPlus_obj _ q hq _
  · exact
      TopDegreeBaseChangeSituation.isZero_rightDerivedPlus_pushforward_baseChange_projectiveSpace
        n (.of (ULift.{u} ℤ)) (projectiveSpaceOverMap n (specULiftZIsTerminal.from S))
        (projectiveSpaceOver n S ↘ S) (specULiftZIsTerminal.from S)
        (isPullback_projectiveSpaceOverMap n (specULiftZIsTerminal.from S)) q hq _

end DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage

end
