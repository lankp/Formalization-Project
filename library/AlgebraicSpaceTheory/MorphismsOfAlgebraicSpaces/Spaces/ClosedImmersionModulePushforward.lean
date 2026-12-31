/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionModulePushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartBaseChangeDense
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsKernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionStructureMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Preliminaries.ModulesOnSites.Sheaf.KernelIdealSheaf
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEssentialImage
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.TopoiBridge.ClosedImmersion

/-!
# Direct image of modules along a closed immersion

Let `f : X ⟶ Y` be a closed immersion of algebraic spaces and let `𝓘` be the kernel of `𝒪_Y ⟶
f_*𝒪_X`. The direct image of `𝒪_X`-modules is fully faithful, the counit `f^*f_*G ⟶ G` is an
isomorphism, and `𝓘` annihilates every direct image.

## References

* [Stacks Project, Tag 04CJ](https://stacks.math.columbia.edu/tag/04CJ)
* [Stacks Project, Tag 08AM](https://stacks.math.columbia.edu/tag/08AM)
* [Stacks Project, Tag 04E5](https://stacks.math.columbia.edu/tag/04E5)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 07UA](https://stacks.math.columbia.edu/tag/07UA)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
* [Stacks Project, Tag 08M3](https://stacks.math.columbia.edu/tag/08M3)
* [Stacks Project, Tag 0930](https://stacks.math.columbia.edu/tag/0930)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The direct image of modules along a closed immersion of algebraic spaces is fully faithful. -/
@[stacks 08KS "full faithfulness of the direct image, for algebraic spaces"]
def fullyFaithfulModulePushforward (f : X ⟶ Y) (hf : IsClosedImmersion B S hS f.hom) :
    (modulePushforward B S hS f).FullyFaithful :=
  DCAG.ToposBridge.fullyFaithfulPushforwardModules (smallToposMorphismTypeU B S hS f)
    (structureRingSheaf B S hS X) (structureSharp B S hS f)
    (fullyFaithfulSmallEtalePushforwardOfIsClosedImmersion B S hS f hf)
    (isLocallySurjective_structureSharp B S hS f hf)

/-- Let `f : X ⟶ Y` be a closed immersion of algebraic spaces and `G` an `𝒪_X`-module. The map
`f^*f_*G ⟶ G` is an isomorphism. -/
@[stacks 04CJ "part (2): inverse image is a left inverse of direct image"]
theorem isIso_modulePullbackAdjunction_counit (f : X ⟶ Y) (hf : IsClosedImmersion B S hS f.hom)
    (G : Modules.{u, u} B S hS X.1 X.2) :
    IsIso ((modulePullbackAdjunction B S hS f).counit.app G) :=
  have := (fullyFaithfulModulePushforward B S hS f hf).full
  have := (fullyFaithfulModulePushforward B S hS f hf).faithful
  inferInstance

/-- The natural isomorphism `f^*f_*G ≅ G` for a closed immersion `f`. -/
@[stacks 04CJ "part (2): inverse image is a left inverse of direct image"]
def modulePullbackCounitIso (f : X ⟶ Y) (hf : IsClosedImmersion B S hS f.hom) :
    modulePushforward B S hS f ⋙ modulePullback B S hS f ≅
      𝟭 (Modules.{u, u} B S hS X.1 X.2) :=
  have := (fullyFaithfulModulePushforward B S hS f hf).full
  have := (fullyFaithfulModulePushforward B S hS f hf).faithful
  asIso (modulePullbackAdjunction B S hS f).counit

/-! ### Annihilation by the defining ideal -/

/-- The kernel `𝓘` of `𝒪_Y ⟶ f_*𝒪_X` annihilates the `𝒪_Y`-module `M`, that is, `𝓘M = 0`. -/
def AnnihilatedByKerIdeal (f : X ⟶ Y) (M : Modules.{u, u} B S hS Y.1 Y.2) : Prop :=
  ∀ (U : (SmallEtale B S hS Y.1)ᵒᵖ) (a : (structureRingSheaf B S hS Y).obj.obj U),
    a ∈ (SheafOfModules.kerIdeal (structureSharp B S hS f)).obj U →
      letI : Module ((structureRingSheaf B S hS Y).obj.obj U) (M.val.obj U) :=
        (M.val.obj U).isModule
      ∀ m : M.val.obj U, a • m = 0

/-- The kernel of `𝒪_Y ⟶ f_*𝒪_X` annihilates every direct image `f_*G`. -/
@[stacks 04CJ "part (3): the essential image is annihilated by the defining ideal"]
theorem annihilatedByKerIdeal_modulePushforward (f : X ⟶ Y)
    (G : Modules.{u, u} B S hS X.1 X.2) :
    AnnihilatedByKerIdeal B S hS f ((modulePushforward B S hS f).obj G) :=
  fun U a ha m ↦ DCAG.Sheaves.PushforwardEssentialImage.smul_restrictScalars_eq_zero
    (structureSharp B S hS f) ((moduleDirectImage B S hS f).obj G) U a
    ((SheafOfModules.mem_kerIdeal _ U a).1 ha) m

/-- The kernel of `𝒪_Y ⟶ f_*𝒪_X` annihilates every module isomorphic to a direct image `f_*G`. -/
@[stacks 04CJ "part (3): the essential image is annihilated by the defining ideal"]
theorem annihilatedByKerIdeal_of_essImage_modulePushforward (f : X ⟶ Y)
    {G : Modules.{u, u} B S hS Y.1 Y.2} (hG : (modulePushforward B S hS f).essImage G) :
    AnnihilatedByKerIdeal B S hS f G :=
  fun U a ha m ↦
    DCAG.Sheaves.PushforwardEssentialImage.smul_eq_zero_of_essImage_restrictScalars
      (moduleDirectImage B S hS f) hG U a ((SheafOfModules.mem_kerIdeal _ U a).1 ha) m

end AlgebraicGeometry.Space

end
