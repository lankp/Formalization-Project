/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AdicFiniteAlgebraization/ClosedImmersionBaseChangeIdentification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionIdealCorrespondence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafPushforwardDictionary
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.KernelIdealSheafCartesianSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartBaseChangeEtaleSquareComparison
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSectionGenerators
public import Preliminaries.ModulesOnSites.Sheaf.PullbackModuleNatIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompIsoAssoc
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSpellingBridge
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedImmersion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian

/-!
# A closed subspace is identified with a base change by its direct image

Let `j : Z ⟶ X` be a closed immersion of algebraic spaces, `ι : Y ⟶ X` a morphism and
`z : Z' ⟶ Y` a closed immersion. Suppose that the pullback `ι^*(j_*𝒪_Z)` is isomorphic to
`z_*𝒪_{Z'}` compatibly with the two maps out of `𝒪_Y = ι^*𝒪_X`. Then `Z'` is the base change
`Z ×_X Y`, as a space over `Y`.

## Main results

* `AlgebraicGeometry.Space.exists_comp_eq_of_kernelIdealSheaf_le`: a morphism factors through a
  closed immersion `i` when it kills the kernel ideal sheaf of `i`.

## References

* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 0A01](https://stacks.math.columbia.edu/tag/0A01)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/- The global instance `Abelian (SheafOfModules.{max u v r w} O)` leaves a stuck universe
constraint against the modules of the universe used here; `AlgebraicGeometry.Space.Modules`
carries its own abelian structure. -/
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Pullbacks of presheaves on the big fppf site (instance search times out without this
shortcut). -/
local instance (priority := high) hasPullback_presheaf_closedImmersionBaseChangeIdentification
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-- **A morphism factors through a closed immersion as soon as it kills the kernel ideal sheaf of
the immersion.** -/
theorem exists_comp_eq_of_kernelIdealSheaf_le {T Z X : AlgebraicSpaces B S hS} (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (h : T ⟶ X)
    (hle : kernelIdealSheaf B S hS i ≤ kernelIdealSheaf B S hS h) :
    ∃ g : T ⟶ Z, g ≫ i = h := by
  have : Mono i.hom := mono_of_isClosedImmersion B S hS i.hom hi
  let W : ClosedSubspaces B S hS X.1 :=
    ⟨Subfunctor.range i.hom, isClosedSubspace_range_of_isClosedImmersion B S hS i.hom Z.2 hi⟩
  let e : Z ≅ (⟨W.1.toFunctor, W.2.1⟩ : AlgebraicSpaces B S hS) :=
    (ObjectProperty.fullyFaithfulι _).preimageIso (asIso (Subfunctor.toRange i.hom))
  have he : e.hom ≫ (ObjectProperty.homMk W.1.ι :
      (⟨W.1.toFunctor, W.2.1⟩ : AlgebraicSpaces B S hS) ⟶ X) = i :=
    ObjectProperty.hom_ext _ (Subfunctor.toRange_ι i.hom)
  have hk : kernelIdealSheaf B S hS i = definingIdealSheaf B S hS X W := by
    rw [← he, kernelIdealSheaf_comp_of_isIso]
    rfl
  obtain ⟨g, hg⟩ :=
    (exists_comp_eq_iff_definingIdealSheaf_le_kernelIdealSheaf B S hS X W h).2 (hk ▸ hle)
  exact ⟨g ≫ e.inv, by rw [Category.assoc, ← he, e.inv_hom_id_assoc]; exact hg⟩

end AlgebraicGeometry.Space

end
