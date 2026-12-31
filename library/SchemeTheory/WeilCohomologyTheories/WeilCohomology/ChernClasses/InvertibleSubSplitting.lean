/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/WeilCohomology/ChernClasses/InvertibleSubSplitting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.FundamentalGroup.DualSectionsInfinitesimal
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.DualShortExact
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleSplitting.KernelConstantRank
public import SchemeTheory.WeilCohomologyTheories.WeilCohomology.ChernClasses.SplittingPrinciple
public import SchemeTheory.WeilCohomologyTheories.WeilCohomology.ChernClasses.SourceChernSetup
public import Preliminaries.ModulesOnSites.Sheaf.ConstantSheafHom
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.SubbundleZeroScheme
public import Preliminaries.SheavesOfModules.PicardGroup.Pullback

/-!
# The rank of the middle term of a short exact sequence

Let `0 ⟶ ℰ ⟶ ℱ ⟶ 𝒢 ⟶ 0` be a short exact sequence of modules on a scheme with `ℰ` and `𝒢` finite
locally free of constant ranks and `ℱ` finite locally free. Then `ℱ` has constant rank, the sum of
the two. The Whitney formula for Chern classes uses such sequences ([Stacks, Tag 0FI5]).

## Main results

* `DCAG.WeilCohomology.isFiniteLocallyFreeOfRank_X₂_of_shortExact`: the statement above.

## References

* [Stacks Project, Tag 0FI5](https://stacks.math.columbia.edu/tag/0FI5)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.ReflexiveModules

universe u v v₁ w

namespace DCAG.WeilCohomology

/-! ### The constant rank of the middle term of a short exact sequence -/

/-- **The middle term of a short exact sequence whose outer terms have constant ranks has
constant rank**, as soon as it is finite locally free.

A finite locally free module has some constant rank near every point; restricting the sequence to
such an open is a flat pullback and so keeps it short exact, and rank additivity at the point the
open was chosen around pins that rank to `r₁ + r₃`. The conclusion then glues over the cover, so
no point of the scheme is assumed. -/
@[sga "6 I 6.0" "(ii), special case"]
theorem isFiniteLocallyFreeOfRank_X₂_of_shortExact {P : Scheme.{u}} (Z : ShortComplex P.Modules)
    (hZ : Z.ShortExact) (r₁ r₃ : ℕ)
    (h1 : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} Z.X₁ r₁)
    (h3 : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} Z.X₃ r₃)
    (h2 : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} Z.X₂) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} Z.X₂ (r₁ + r₃) := by
  have := h1
  have := h3
  choose U hxU m hm using fun x : P =>
    DCAG.ProjectiveBundleSplitting.exists_isFiniteLocallyFreeOfRank_restrict Z.X₂ h2 x
  refine (Scheme.Modules.isFiniteLocallyFreeOfRank_iff Z.X₂ (r₁ + r₃)).mp ?_
  refine Scheme.Modules.isFiniteLocallyFreeOfRank_of_iSup_eq_top U ?_ fun x => ?_
  · exact eq_top_iff.mpr fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hxU y⟩
  · have hmx : m x = r₁ + r₃ := by
      have hZU : (Z.map (Scheme.Modules.pullback (U x).ι)).ShortExact :=
        shortExact_map_pullback (U x).ι Z hZ
      have i1 : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
          (Z.map (Scheme.Modules.pullback (U x).ι)).X₁ r₁ :=
        AlgebraicGeometry.isFiniteLocallyFreeOfRank_pullback (U x).ι Z.X₁ r₁
      have i3 : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
          (Z.map (Scheme.Modules.pullback (U x).ι)).X₃ r₃ :=
        AlgebraicGeometry.isFiniteLocallyFreeOfRank_pullback (U x).ι Z.X₃ r₃
      have i2 : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
          (Z.map (Scheme.Modules.pullback (U x).ι)).X₂ (m x) :=
        AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u, u, u}
          ((Scheme.Modules.restrictFunctorIsoPullback (U x).ι).app Z.X₂) (hm x)
      exact AlgebraicGeometry.SheafOfModules.rank_add_of_shortExact
        (Z.map (Scheme.Modules.pullback (U x).ι)) hZU r₁ (m x) r₃ ⟨x, hxU x⟩
    exact (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).mpr (hmx ▸ hm x)

end DCAG.WeilCohomology

end
