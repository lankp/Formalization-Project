/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/LocalCompleteIntersection/ImmersionIntoSmooth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.LinearAlgebra.TensorAlgebra.Grading
public import Preliminaries.CommutativeAlgebra.ExteriorPower.Koszul
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.SheavesOfModules.Differential
public import Preliminaries.SheavesOfModules.FreeBasis
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero
public import SchemeTheory.Divisors.ClosedComposition
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.RegularToQuasiRegular
public import SchemeTheory.Divisors.RegularOpenIndependence
public import SchemeTheory.Divisors.Implications
public import SchemeTheory.Divisors.SyntomicIntoSmooth

/-!
# Immersions of a local complete intersection morphism into a smooth scheme

Let `X` and `P` be schemes over `S` such that `X ⟶ S` is a local complete intersection morphism and
`P` is smooth over `S`. Every immersion over `S` of an open subscheme of `X` into `P` is
Koszul-regular (Tag 069G).

## Main results

* `DCAG.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularImmersion_of_isOpenImmersion`: an open
  immersion is a Koszul-regular immersion.

## References

* [Stacks Project, Lemma 37.62.3 (Tag 069G)](https://stacks.math.columbia.edu/tag/069G)
* [Stacks Project, Lemma 37.62.1 (Tag 069E)](https://stacks.math.columbia.edu/tag/069E)
* [Stacks Project, Definition 37.62.2 (Tag 069F)](https://stacks.math.columbia.edu/tag/069F)
* [Stacks Project, Lemma 31.23.12 (Tag 0693)](https://stacks.math.columbia.edu/tag/0693)
* [Stacks Project, Lemma 31.23.9 (Tag 067S)](https://stacks.math.columbia.edu/tag/067S)
* [Stacks Project, Lemma 31.23.11 (Tag 067U)](https://stacks.math.columbia.edu/tag/067U)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.RegularIdealSheaf

/-- Koszul-regularity transports along an equality of immersions. The instance argument of
`IsKoszulRegularImmersion` makes the corresponding rewrite fail on the motive. -/
theorem isKoszulRegularImmersion_of_eq {Z X : Scheme.{u}} {a b : Z ⟶ X} [IsImmersion a]
    [IsImmersion b] (h : a = b) (ha : IsKoszulRegularImmersion a) : IsKoszulRegularImmersion b := by
  subst h; exact ha

/-- An open immersion of schemes is a Koszul-regular immersion. -/
theorem isKoszulRegularImmersion_of_isOpenImmersion {A B : Scheme.{u}} (e : A ⟶ B)
    [IsOpenImmersion e] : IsKoszulRegularImmersion e :=
  isKoszulRegularImmersion_of_isRegularImmersion e
    (DCAG.AlgebraicGeometry.isRegularImmersion_of_smooth_of_smooth e (𝟙 B))

end DCAG.AlgebraicGeometry.RegularIdealSheaf
