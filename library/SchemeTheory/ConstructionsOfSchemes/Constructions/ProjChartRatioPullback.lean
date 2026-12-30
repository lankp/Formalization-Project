/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartRatioPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartCocycle
public import SchemeTheory.Descent.SectionsPullbackComparison.PullbackSection
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import SchemeTheory.PropertiesOfSchemes.AmplePowers.Basic
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.TensorPowerTensor
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.Nonvanishing
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# The ratio of two sections of an invertible module commutes with pullback

Let `L` be an invertible module on a scheme `Y`, let `t` and `x` be global sections of the `n`-th
tensor power of `L`, and let `V ⊆ Y` be an open on which `t` does not vanish. The ratio

  `x / t ∈ Γ(Y, V)`

is `DCAG.AlgebraicGeometry.ProjChartCocycle.ratioOf`: the unique function on `V` with
`x|_V = (x/t) · t|_V`, which exists because `t` trivializes `L ^⊗ n` over `V`. This file proves
that forming it commutes with pulling back along an arbitrary morphism of schemes `j : Y' ⟶ Y`:
the ratio of the pullbacks is the pullback of the ratio.

The pullback of a global section of `L ^⊗ n` is a global section of `(j^*L) ^⊗ n` only after the
comparison `(j^*L) ^⊗ n ≅ j^*(L ^⊗ n)`, which is Stacks Tag 01CD iterated
(`DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso`) read at the left-iterated powers
`CategoryTheory.MonoidalCategory.tensorPow` that the ratio is stated over; the composite is
`pullbackNatTensorPowIso` and the transported section is `pullSection`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjChartRatioPullback.pullbackNatTensorPowIso`: the comparison
  `(j^*L) ^⊗ n ≅ j^*(L ^⊗ n)`.
* `DCAG.AlgebraicGeometry.ProjChartRatioPullback.pullSection`: the pullback of a global section
  of `L ^⊗ n`, read through that comparison as a global section of `(j^*L) ^⊗ n`.

## Main results

* `DCAG.AlgebraicGeometry.ProjChartRatioPullback.nonvanishingOpen_pullSection`: **the
  nonvanishing open of a pulled-back section is the preimage of the nonvanishing open**, so a
  denominator that trivializes over `V` trivializes over any open inside `j^{-1}(V)`. This is
  Stacks Tag 0H78 together with the invariance of a nonvanishing locus under an isomorphism of
  modules.

  `(x/t)|_{V'} = (j^*x) / (j^*t)`,

  the left side being the image of `x/t` under `AlgebraicGeometry.Scheme.Hom.appLE`.

## Implementation notes

The ratio is characterized by `x|_V = (x/t) · t|_V` and the uniqueness of that scalar
(`DCAG.AlgebraicGeometry.ProjChartCocycle.ratioOf_eq_of_resTop_eq`), so the proof is the
defining identity pushed along pullback of sections: `AlgebraicGeometry.pullbackSectionHom` is
semilinear over `AlgebraicGeometry.Scheme.Hom.appLE`, and the comparison isomorphism acts on
sections `𝒪_{Y'}`-linearly, which turns the identity over `V` into the identity over `V'`. No
property of the ratio beyond its characterization is used, and in particular the invertibility of
`L ^⊗ n` enters only through the trivialization that makes the ratio exist.

`j` is an **arbitrary** morphism of schemes rather than an open immersion: the pullback of an
invertible module is invertible with no hypothesis on the morphism (Stacks Tag 0B8L), and nothing
below needs the morphism to be injective or flat. The open-immersion case is the one a comparison
of charts over two nested opens of a base consumes, with `j` the morphism
`AlgebraicGeometry.Scheme.homOfLE` of an inclusion of opens; it is this statement at that `j`.

Two spellings of the module pullback are in play. `DCAG.Ample.IsInvertibleModule` of a pullback
is an instance only at `RingedSpaceModuleAdjunction.modulePullback`, while
`CategoryTheory.MonoidalCategory.tensorPow` elaborates only against
`AlgebraicGeometry.Scheme.Modules`; the two functors are equal by `rfl` but their
discrimination-tree keys differ, so `isInvertibleModule_schemeModulesPullback` restates the instance
at the second spelling. For the same reason the proofs below are `exact` chains rather than `rw`
sequences wherever a goal mentions both the pullback presheaf and the unit of the
pullback-pushforward adjunction: the two types involved are definitionally equal but not
type-correct at `implicit` transparency, which is the discipline the implementation notes of
`library/SchemeTheory/Descent/SectionsPullbackComparison/PullbackSection.lean` record.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open CategoryTheory.MonoidalCategory (tensorPow)
open AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Ample (IsInvertibleModule nonvanishingLocus)
open DCAG.TensorPowerTrivialize (resTop)
open DCAG.NonvanishingOpen (nonvanishingOpen)
open DCAG.AlgebraicGeometry.ProjChartCocycle (ratioOf ratioOf_eq_of_resTop_eq
  resTop_eq_ratioOf_smul)

universe u

namespace DCAG.AlgebraicGeometry.ProjChartRatioPullback

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

/-- **Stacks Tag 0B8L at the `AlgebraicGeometry.Scheme.Modules.pullback` spelling**: the pullback
of an invertible module along a morphism of schemes is invertible. The instance
`DCAG.InvertiblePullback.isInvertibleModule_pullback` is stated for
`RingedSpaceModuleAdjunction.modulePullback`, which is the same functor but is not found by
instance search from this spelling. -/
instance isInvertibleModule_schemeModulesPullback {X S : Scheme.{u}} (f : X ⟶ S) (M : S.Modules)
    [IsInvertibleModule S M] :
    IsInvertibleModule X ((Scheme.Modules.pullback f).obj M) :=
  DCAG.InvertiblePullback.isInvertibleModule_pullback f M

variable {Y Y' : Scheme.{u}} (j : Y' ⟶ Y)

/-! ### Pulling a global section back -/

/-- The preimage of the largest open is the largest open, as the hypothesis that
`AlgebraicGeometry.pullbackSectionHom` takes on global sections. Named so that the same proof
term appears in every statement below. -/
theorem top_le_preimage_top : (⊤ : Y'.Opens) ≤ j ⁻¹ᵁ (⊤ : Y.Opens) := by simp

/-- On global sections, pulling a section back is the unit of the pullback-pushforward
adjunction, which is the form the nonvanishing-locus comparison of Stacks Tag 0H78 is stated
in. -/
theorem pullbackSectionHom_top (M : Y.Modules) (t : Γ(M, ⊤)) :
    pullbackSectionHom j M ⊤ ⊤ (top_le_preimage_top j) t
      = DCAG.NonvanishingPullback.pullbackGlobalSection j M t := by
  change ((Scheme.Modules.pullback j).obj M).presheaf.map _ _ = _
  rw [show (homOfLE (top_le_preimage_top j)).op = 𝟙 _ from Subsingleton.elim _ _]
  simp
  rfl

variable (L : Y.Modules) [IsInvertibleModule Y L]

/-- **The comparison `(j^*L) ^⊗ n ≅ j^*(L ^⊗ n)`** at the left-iterated tensor powers
`CategoryTheory.MonoidalCategory.tensorPow`: the two readings of the integer tensor powers agree in
nonnegative degree, and between them the comparison is Stacks Tag 01CD iterated,
`DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso`. -/
def pullbackNatTensorPowIso (n : ℕ) :
    (tensorPow ((Scheme.Modules.pullback j).obj L) n : Y'.Modules) ≅
      (Scheme.Modules.pullback j).obj (tensorPow L n) :=
  DCAG.AmplePullbackPart1.natTensorPowIsoTensorPowModule Y'
      ((Scheme.Modules.pullback j).obj L) n ≪≫
    (DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso j L n).symm ≪≫
    (Scheme.Modules.pullback j).mapIso
      (DCAG.AmplePullbackPart1.natTensorPowIsoTensorPowModule Y L n).symm

/-- **The pullback of a global section of `L ^⊗ n`**, as a global section of `(j^*L) ^⊗ n`: the
pullback of the section, read through `pullbackNatTensorPowIso`. -/
def pullSection (n : ℕ) (x : Γ(tensorPow L n, ⊤)) :
    Γ(tensorPow ((Scheme.Modules.pullback j).obj L) n, ⊤) :=
  (pullbackNatTensorPowIso j L n).inv.app ⊤
    (pullbackSectionHom j (tensorPow L n) ⊤ ⊤ (top_le_preimage_top j) x)

/-- **The nonvanishing open of a pulled-back section is the preimage of the nonvanishing open.**
Stacks Tag 0H78 computes the nonvanishing locus of the pullback of the section, and the
nonvanishing locus is unchanged by transporting a section along an isomorphism of modules, which
disposes of the comparison `pullbackNatTensorPowIso`. -/
@[ega "II 4.6.13.1" "more general"]
theorem nonvanishingOpen_pullSection (n : ℕ) (t : Γ(tensorPow L n, ⊤)) :
    nonvanishingOpen Y' (tensorPow ((Scheme.Modules.pullback j).obj L) n)
        (pullSection j L n t)
      = j ⁻¹ᵁ nonvanishingOpen Y (tensorPow L n) t := by
  refine TopologicalSpace.Opens.ext ?_
  change nonvanishingLocus _ (pullSection j L n t) = _
  rw [pullSection,
    show (pullbackNatTensorPowIso j L n).inv
      = (pullbackNatTensorPowIso j L n).symm.hom from rfl,
    DCAG.Ample.nonvanishingLocus_congr, pullbackSectionHom_top]
  exact (DCAG.NonvanishingPullback.preimage_nonvanishingLocus j (tensorPow L n) t).symm

end DCAG.AlgebraicGeometry.ProjChartRatioPullback

end
