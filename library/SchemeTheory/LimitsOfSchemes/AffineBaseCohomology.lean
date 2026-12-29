/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/AffineBaseCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.LimitsOfSchemes.SchemeRestriction
public import SchemeTheory.LimitsOfSchemes.VanishingLocal

/-!
# Over an affine base, vanishing of higher direct images is vanishing of cohomology

The proof of [Stacks, Tag 0E7D] reduces, after replacing the target by an affine open
neighbourhood of the given point, to the case of a proper morphism `g : X₀ ⟶ Y₀` with `Y₀`
affine all of whose fibres have dimension at most `d`, and then opens its second paragraph with

> It suffices to show that `Hᵖ(X₀, F) = 0` for `p > d`. Namely, by [Stacks, Tag 01XK] we have
> `Hᵖ(X₀, F) = H⁰(Y₀, Rᵖ g_* F)`. On the other hand, `Rᵖ g_* F` is quasi-coherent on `Y₀` by
> [Stacks, Tag 01XJ], hence vanishing of global sections implies vanishing.

This file proves that sentence. Both tags it invokes are already available —
`DCAG.Cohomology.AffineBase.cohomologyIsoGlobalSectionsRightDerivedPushforward` for
[Stacks, Tag 01XK] and
`DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_higherDirectImage` for
[Stacks, Tag 01XJ] — and so is the step from vanishing global sections to a vanishing
quasi-coherent module on an affine scheme,
`DCAG.AlgebraicGeometry.TopDegreeBaseChange.isZero_of_isZero_sections_of_isAffine`; what was
missing was their composition.

Its consequence is that the hypothesis `hvan` of
`DCAG.AlgebraicGeometry.TopDegreeBaseChange.exists_isAffineOpen_vanishing_of_affine_base` and
`DCAG.AlgebraicGeometry.TopDegreeBaseChange.isZero_stalk_rightDerivedPlus_of_affine_base` — the
remaining substance of [Stacks, Tag 0E7D] — may be replaced throughout by the vanishing of
absolute cohomology `Hⁱ(X₀, F)`, which is the form the rest of the source's argument works in and
the form in which the limit arguments ([Stacks, Tags 09ZR, 01ZM, 081F, 089W]) and Grothendieck
vanishing ([Stacks, Tag 02UZ], through [Stacks, Tag 02V7]) are stated.

## Main results

All four live in the namespace `DCAG.AlgebraicGeometry.TopDegreeBaseChange`.

* `isZero_rightDerivedPlus_pushforward_of_isZero_cohomology`: for a quasi-compact
  quasi-separated morphism onto an affine scheme, a quasi-coherent module with vanishing
  cohomology in a degree has vanishing higher direct image in that degree. This is
  unconditional.

## Implementation notes

`Hⁱ(X₀, F)` is spelled `((moduleGlobalSections X₀).rightDerivedPlus i).obj F`, with
`moduleGlobalSections` in the namespace `DCAG.Cohomology.AffineBase`, a module over
`Γ(X₀, ⊤)`. That is the spelling in which [Stacks, Tag 01XK] is stated, and it is the right
derived functor of global sections, so no comparison with another model of cohomology is
involved.

[Stacks, Tag 01XK] is a natural isomorphism of functors on the full subcategory of quasi-coherent
modules, so it is read at the object `⟨F, _⟩` of that subcategory; the restriction of scalars
along `g^♯` on its left-hand side is additive, hence kills a zero object, which is why no
hypothesis on `g^♯` appears.

The vanishing over an affine base is a hypothesis of the statements here, exactly as in
`FibreDimension.lean`; it is proved in `AffineBaseVanishing.lean`. [Stacks, Tag 0E7D] carries its
attribute on the two statements of `FibreDimensionStalkVanishing.lean`, which supply that
hypothesis in the shape of the conclusion of [Stacks, Tag 02V7], and on the two statements of
`ZeroDimensionalFibres.lean`, which take the separate route available for fibre dimension `0`.

## References

* [Stacks Project, Tag 0E7D](https://stacks.math.columbia.edu/tag/0E7D)
* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
* [Stacks Project, Tag 01XK](https://stacks.math.columbia.edu/tag/01XK)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Cohomology.AffineBase

universe u

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

attribute [local instance] HasDerivedCategory.standard

noncomputable section

/-- **Over an affine base, vanishing cohomology is vanishing higher direct image.** If
`g : X₀ ⟶ Y₀` is quasi-compact and quasi-separated with `Y₀` affine and `F` is a quasi-coherent
module on `X₀` whose `i`-th cohomology vanishes, then the `i`-th higher direct image of `F`
vanishes.

This is the sentence [Stacks, Tag 0E7D] opens its second paragraph with:
[Stacks, Tag 01XK] identifies `Hⁱ(X₀, F)` with the global sections of `Rⁱ g_* F` over the affine
base, [Stacks, Tag 01XJ] makes `Rⁱ g_* F` quasi-coherent, and a quasi-coherent module on an
affine scheme with vanishing global sections is a zero object. -/
theorem isZero_rightDerivedPlus_pushforward_of_isZero_cohomology
    {X₀ Y₀ : Scheme.{u}} (g : X₀ ⟶ Y₀) [QuasiCompact g] [QuasiSeparated g] [IsAffine Y₀]
    (i : ℤ) (F : X₀.Modules) [F.IsQuasicoherent]
    (hcoh : IsZero (((moduleGlobalSections X₀).rightDerivedPlus i).obj F)) :
    IsZero (((Scheme.Modules.pushforward g).rightDerivedPlus i).obj F) := by
  let R := ModuleCat.restrictScalars.{u} g.appTop.hom
  have _ : R.Additive := ⟨by intros; rfl⟩
  exact isZero_of_isZero_sections_of_isAffine _ ((R.map_isZero hcoh).of_iso
    ((cohomologyIsoGlobalSectionsRightDerivedPushforward g i).app ⟨F, inferInstance⟩).symm)

end

end DCAG.AlgebraicGeometry.TopDegreeBaseChange

end
