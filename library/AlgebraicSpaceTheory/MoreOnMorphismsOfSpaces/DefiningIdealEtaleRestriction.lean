/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleIdealSheafRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.LocallyPrincipalPullback
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcomp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import SchemeTheory.GroupoidSchemes.IdealSheafComap

/-!
# The ideal of an inverse image under an étale morphism

## Main results

* `definingIdealAt_preimage_eq_definingIdealAt_postcomp`: for an étale morphism `φ : U ⟶ X` and a
  closed subspace `Z` of `X`, the ideal sheaf of `φ⁻¹(Z)` is the restriction of that of `Z` to `U`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 04CO
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {U X : AlgebraicSpaces B S hS}

/-- The ideal of `φ⁻¹(Z)` on an étale chart `V` of `U` is that of `Z` on `V`, as a chart of `X`. -/
theorem definingIdealAt_preimage_eq_definingIdealAt_postcomp (φ : U ⟶ X)
    (hφ : IsEtale B S hS φ.hom) (Z : ClosedSubspaces B S hS X.1) (V : SmallEtale B S hS U.1) :
    definingIdealAt B S hS U (⟨Z.1.preimage φ.hom,
        isClosedSubspace_preimage B S hS φ.hom Z.1 X.2 U.2 Z.2⟩ :
        ClosedSubspaces B S hS U.1) (op V) =
      definingIdealAt B S hS X Z (op ((smallEtalePostcomp B S hS φ hφ).obj V)) := by
  rw [definingIdealAt_preimage, definingIdealAt_eq_ker]
  exact congrArg (fun a ↦ RingHom.ker (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
    (Z.2.2.rep.snd a)).op).hom) (smallEtalePostcomp_obj_hom B S hS φ hφ V).symm

end AlgebraicGeometry.Space
