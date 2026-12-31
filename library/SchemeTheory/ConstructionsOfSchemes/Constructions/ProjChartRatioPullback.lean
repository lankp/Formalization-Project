/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartRatioPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.Categories.Monoidal.TensorPow
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartCocycle
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.TensorPowerTensor

/-!
# The ratio of two sections of an invertible module commutes with pullback

Let `L` be an invertible module on a scheme `Y`, let `t` and `x` be global sections of `L ^⊗ n`, and
let `V ⊆ Y` be an open on which `t` does not vanish. The ratio `x / t` is the function on `V` with
`x|_V = (x/t) · t|_V`. For a morphism of schemes `j : Y' ⟶ Y`, the ratio of the pullbacks is the
pullback of the ratio.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjChartRatioPullback.pullbackNatTensorPowIso`: The comparison
  `(j^*L) ^⊗ n ≅ j^*(L ^⊗ n)` for the iterated tensor powers
  `CategoryTheory.MonoidalCategory.tensorPow`.
* `DCAG.AlgebraicGeometry.ProjChartRatioPullback.pullSection`: The pullback of a global section of
  `L ^⊗ n`, as a global section of `(j^*L) ^⊗ n`.

## Main results

* `DCAG.AlgebraicGeometry.ProjChartRatioPullback.nonvanishingOpen_pullSection`: The nonvanishing
  open of the pullback of a section is the inverse image of its nonvanishing open.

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

/-- The pullback of an invertible module along a morphism of schemes is invertible ([Stacks, Tag
0B8L]). -/
instance isInvertibleModule_schemeModulesPullback {X S : Scheme.{u}} (f : X ⟶ S) (M : S.Modules)
    [IsInvertibleModule S M] :
    IsInvertibleModule X ((Scheme.Modules.pullback f).obj M) :=
  DCAG.InvertiblePullback.isInvertibleModule_pullback f M

variable {Y Y' : Scheme.{u}} (j : Y' ⟶ Y)

/-! ### Pulling a global section back -/

/-- The inverse image of the largest open is the largest open. -/
theorem top_le_preimage_top : (⊤ : Y'.Opens) ≤ j ⁻¹ᵁ (⊤ : Y.Opens) := by simp

/-- On global sections, the pullback of a section is the unit of the pullback-pushforward
adjunction. -/
theorem pullbackSectionHom_top (M : Y.Modules) (t : Γ(M, ⊤)) :
    pullbackSectionHom j M ⊤ ⊤ (top_le_preimage_top j) t
      = DCAG.NonvanishingPullback.pullbackGlobalSection j M t := by
  change ((Scheme.Modules.pullback j).obj M).presheaf.map _ _ = _
  exact (congrArg (fun i ↦ ((Scheme.Modules.pullback j).obj M).presheaf.map i _)
    (Subsingleton.elim (homOfLE (top_le_preimage_top j)).op (𝟙 _))).trans
      (ConcreteCategory.congr_hom (((Scheme.Modules.pullback j).obj M).presheaf.map_id _) _)

variable (L : Y.Modules) [IsInvertibleModule Y L]

/-- The comparison `(j^*L) ^⊗ n ≅ j^*(L ^⊗ n)` for the iterated tensor powers
`CategoryTheory.MonoidalCategory.tensorPow`. -/
def pullbackNatTensorPowIso (n : ℕ) :
    (tensorPow ((Scheme.Modules.pullback j).obj L) n : Y'.Modules) ≅
      (Scheme.Modules.pullback j).obj (tensorPow L n) :=
  DCAG.AmplePullbackPart1.natTensorPowIsoTensorPowModule Y'
      ((Scheme.Modules.pullback j).obj L) n ≪≫
    (DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso j L n).symm ≪≫
    (Scheme.Modules.pullback j).mapIso
      (DCAG.AmplePullbackPart1.natTensorPowIsoTensorPowModule Y L n).symm

/-- The pullback of a global section of `L ^⊗ n`, as a global section of `(j^*L) ^⊗ n`. -/
def pullSection (n : ℕ) (x : Γ(tensorPow L n, ⊤)) :
    Γ(tensorPow ((Scheme.Modules.pullback j).obj L) n, ⊤) :=
  (pullbackNatTensorPowIso j L n).inv.app ⊤
    (pullbackSectionHom j (tensorPow L n) ⊤ ⊤ (top_le_preimage_top j) x)

/-- The nonvanishing open of the pullback of a section is the inverse image of its nonvanishing
open. See also [EGA, II 4.6.13.1]. -/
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
