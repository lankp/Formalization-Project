/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CurveDegreeZeroScheme/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.Varieties.EulerChar.AdditivityUnconditional
public import SchemeTheory.Varieties.EulerCharTruncation.Basic

/-!
# The degree of an invertible module through the zero scheme of a section

Let `X` be a scheme proper of dimension at most one over a field `k`, let `ℒ` be an invertible
`𝒪_X`-module and let `s` be a regular global section of `ℒ`. Then

`deg(ℒ) = χ(X, i_* i^* ℒ)`,

where `i : Z(s) ⟶ X` is the inclusion of the zero scheme of `s`.

## Main results

* `AlgebraicGeometry.invertibleCurveDegree_eq_eulerCharacteristic_zeroScheme_of_isRegularSection`:
  the degree through the zero scheme of a regular section.

## References

* [Stacks Project, Tag 0C6K](https://stacks.math.columbia.edu/tag/0C6K)
* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
* [Stacks Project, Tag 08AA](https://stacks.math.columbia.edu/tag/08AA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- Let `s` be a regular global section of an invertible module `ℒ` on a scheme `X` proper of
dimension at most one over a field. Then `deg(ℒ) = χ(X, i_* i^* ℒ)`, where `i : Z(s) ⟶ X` is the
inclusion of the zero scheme of `s`. -/
theorem invertibleCurveDegree_eq_eulerCharacteristic_zeroScheme_of_isRegularSection [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (hs : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s)
    [L.IsCoherent] [(SheafOfModules.unit X.ringCatSheaf).IsCoherent]
    [((Scheme.Modules.pushforward (zeroScheme X L (s.eval (op ⊤))).subschemeι).obj
      ((Scheme.Modules.pullback (zeroScheme X L (s.eval (op ⊤))).subschemeι).obj L)).IsCoherent] :
    @invertibleCurveDegree k _ X f _ hdim L hL =
      eulerCharacteristic k f
        ((Scheme.Modules.pushforward (zeroScheme X L (s.eval (op ⊤))).subschemeι).obj
          ((Scheme.Modules.pullback (zeroScheme X L (s.eval (op ⊤))).subschemeι).obj L)) := by
  have hL' : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L := hL
  obtain ⟨hz, hex⟩ := shortExact_zeroScheme_of_isRegularSection X L s hs
  exact (invertibleCurveDegree_eq_eulerCharacteristic_sub k f hdim L).trans
    (sub_eq_iff_eq_add'.mpr (eulerCharacteristic_add_of_shortExact k f hex))

end AlgebraicGeometry
