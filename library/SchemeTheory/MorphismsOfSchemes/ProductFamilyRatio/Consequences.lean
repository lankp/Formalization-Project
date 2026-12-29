/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProductFamilyRatio/Consequences.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AmpleImmersionReduction.EventualGeneration
public import SchemeTheory.MorphismsOfSchemes.ProductFamilyRatio.Basic

/-!
# What the Segre factorization of Stacks Tag 01VS discharges

[Stacks, Tag 01VS] is reduced in
`library/SchemeTheory/MorphismsOfSchemes/AmpleImmersionReduction/Basic.lean` to four named
conditions, and
`library/SchemeTheory/MorphismsOfSchemes/ProductFamilyTwist/Basic.lean` restates the reduction on
the
source's own route, with `DCAG.AmpleImmersionReduction.TwistPassage` replaced by
`DCAG.ProductFamilyTwist.ProductFamilyImmersion` and
`DCAG.AmpleEventualGeneration.IsEventuallyFinGenPowers` by
`DCAG.ProductFamilyTwist.EventuallyGeneratesStalksPowers`. This file spends the three of those
four that are now theorems.

* `DCAG.AmpleImmersionReduction.TwistPullback f` is
  `DCAG.AmpleImmersionReduction.twistPullback f`, unconditionally.
* `DCAG.AmpleImmersionReduction.ChartImmersion f L` is
  `DCAG.ChartImmersionFinish.chartImmersion f L`, unconditionally.
* `DCAG.ProductFamilyTwist.ProductFamilyImmersion f L` is
  `DCAG.ProductFamilyRatio.productFamilyImmersion f L`, unconditionally — the chart computation
  of the sibling file, which replaces the source's Segre sentence.

What is left in this file is **one** condition,
`DCAG.ProductFamilyTwist.EventuallyGeneratesStalksPowers L`, and it is needed only to pass from
an arithmetic progression of degrees to all sufficiently high degrees: the induction of steps 6
and 7 multiplies two families, so by itself it reaches the degrees `N + d k` and no others. The
progression form, `DCAG.ProductFamilyRatio.hasImmersionTwistOver_multiples_of_isAmple`, is
therefore unconditional here.

That last condition is **also a theorem**, in
`library/SchemeTheory/MorphismsOfSchemes/StalkwiseGeneration/Ample.lean`: clause (7) of [Stacks, Tag
01Q3]
is available from ampleness in the epimorphism form
`DCAG.AmpleEventualGeneration.IsEventuallyFinGenPowers`, and
`DCAG.StalkwiseGeneration.exists_generatesStalks_of_isFinGen` converts that into the stalkwise
form this route consumes. Tag 01VS with no hypothesis beyond ampleness and finite type is
`DCAG.StalkwiseGeneration.exists_immersion_projectiveSpaceOver_of_isAmple`, which carries the
tag attribute; what this file states is the same conclusion with the condition still visible as a
hypothesis.

## Main results

* `DCAG.ProductFamilyRatio.immersionTwistGap_of_eventuallyGeneratesStalksPowers`:
  **`DCAG.AmpleProjectiveImmersion.ImmersionTwistGap` from the single remaining condition.**
* `DCAG.ProductFamilyRatio.exists_immersion_projectiveSpaceOver_of_isAmple`: **[Stacks, Tag
  01VS] written out, from that same single condition.** It is discharged in
  `library/SchemeTheory/MorphismsOfSchemes/StalkwiseGeneration/Ample.lean`.

## What is not done

**No Stacks attribute is attached here, and in particular not Tag 01VS.** The statement of
that tag is a single assertion, and
`exists_immersion_projectiveSpaceOver_of_isAmple` below carries one hypothesis the tag does not.
The attribute sits on the hypothesis-free form in
`library/SchemeTheory/MorphismsOfSchemes/StalkwiseGeneration/Ample.lean`.

`DCAG.AmpleImmersionReduction.TwistPassage` is **not** proved; it is the Segre-twist form of
steps 6 and 7, which this route does not take. See the sibling file's docstring.

## References

* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Ample DCAG.ProjectiveFromSections DCAG.AmpleProjectiveImmersion

universe u

namespace DCAG.ProductFamilyRatio

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {X : Scheme.{u}}

/-- **`DCAG.AmpleProjectiveImmersion.ImmersionTwistGap` — the whole of [Stacks, Tag 01VS] — from
the single named input `DCAG.ProductFamilyTwist.EventuallyGeneratesStalksPowers`.** -/
theorem immersionTwistGap_of_eventuallyGeneratesStalksPowers {S : Scheme.{u}} (f : X ⟶ S)
    (L : X.Modules) [IsInvertibleModule X L]
    (hgen : DCAG.ProductFamilyTwist.EventuallyGeneratesStalksPowers L) :
    ImmersionTwistGap f L (tensorPowModule X L) :=
  DCAG.ProductFamilyTwist.immersionTwistGap_of_productFamilyImmersion f L
    (DCAG.AmpleImmersionReduction.twistPullback f)
    (DCAG.ChartImmersionFinish.chartImmersion f L) hgen (productFamilyImmersion f L)

/-- **[Stacks, Tag 01VS] from one named input**,
`DCAG.ProductFamilyTwist.EventuallyGeneratesStalksPowers`.

**No Tag 01VS attribute is attached here**: this carries one hypothesis the statement of the tag
does
not. The input is discharged for an ample `L` by
`DCAG.StalkwiseGeneration.eventuallyGeneratesStalksPowers_of_isAmple`, and the hypothesis-free
form carrying the attribute is
`DCAG.StalkwiseGeneration.exists_immersion_projectiveSpaceOver_of_isAmple`. -/
theorem exists_immersion_projectiveSpaceOver_of_isAmple {S : Scheme.{u}} (f : X ⟶ S)
    (L : X.Modules) [IsInvertibleModule X L] (hL : IsAmple X L) [LocallyOfFiniteType f]
    (hgen : DCAG.ProductFamilyTwist.EventuallyGeneratesStalksPowers L) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ (n : ℕ) (i : X ⟶ projectiveSpaceOver n S),
        IsImmersion i ∧
        i ≫ pullback.fst (terminal.from S)
          (terminal.from (projectiveSpaceAtUniverse.{u} n)) = f ∧
        Nonempty (tensorPowModule X L (d : ℤ) ≅
          (Scheme.Modules.pullback i).obj (projectiveSpaceTwistingSheaf n S)) :=
  DCAG.ProductFamilyTwist.exists_immersion_projectiveSpaceOver_of_isAmple f L hL
    (DCAG.AmpleImmersionReduction.twistPullback f)
    (DCAG.ChartImmersionFinish.chartImmersion f L) hgen (productFamilyImmersion f L)

end DCAG.ProductFamilyRatio

end
