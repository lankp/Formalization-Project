/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/BigSiteSheafCohomology.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/PushforwardCohomologyCollapse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; two files joined; docstrings.
-/
module

public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.DerivedCategories.DerivedCategory.SheafSectionsRightDerived
public import Preliminaries.DerivedCategories.RightDerivedEdgeIso
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.ModulesOnSites.Sites.Cocontinuous.LowerShriekExactness
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses

/-!
# The cohomology of a sheaf restricted along a functor of sites

Let `u : C ⥤ D` be a continuous functor of sites and `u^s` the restriction of abelian sheaves along
it, so that `(u^s F)(T) = F(u T)`.

## Main definitions

* `DCAG.Cohomology.BiggerSite.rightDerivedSectionsCollapseIso`: `H^i(T, u^s F) = H^i(u T, F)` if the
  right derived functors of `u^s` in the degrees from `1` to `i` are zero at `F`.

## Main results

* `DCAG.Cohomology.BiggerSite.preservesInjectiveObjects_sheafPushforwardContinuous`: `u^s` preserves
  injective sheaves if `C` has finite connected limits and `u` preserves them.

## References

* [Stacks Project, Tag 04BH](https://stacks.math.columbia.edu/tag/04BH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe a v v' u u'

namespace DCAG.Cohomology.BiggerSite

/-- If `C` has fibre products and equalizers and `G : C ⥤ D` preserves them, then the restriction of
abelian sheaves along `G` preserves injective sheaves, for its left adjoint is exact
(Tag 04BH). -/
theorem preservesInjectiveObjects_sheafPushforwardContinuous {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (G : C ⥤ D) [G.IsContinuous J K] [HasSheafify J Ab.{a}] [HasSheafify K Ab.{a}] [HasPullbacks C]
    [HasEqualizers C] [PreservesLimitsOfShape WalkingCospan G]
    [PreservesLimitsOfShape WalkingParallelPair G]
    [∀ P : Cᵒᵖ ⥤ Ab.{a}, G.op.HasPointwiseLeftKanExtension P] :
    (G.sheafPushforwardContinuous Ab.{a} J K).PreservesInjectiveObjects := by
  let R := G.sheafPushforwardContinuous Ab.{a} J K
  let L := Functor.sheafPullbackConstruction.sheafPullback G Ab.{a} J K
  let adj : L ⊣ R := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G Ab.{a} J K
  have : R.Additive := Functor.additive_of_preserves_binary_products _
  have : L.Additive := adj.left_adjoint_additive
  exact preservesInjectiveObjects_of_isExact R L adj
    ⟨DCAG.Sites.LowerShriek.gShriek_preservesFiniteLimits G J K,
      DCAG.Sites.LowerShriek.gShriek_preservesFiniteColimits Ab.{a} G J K⟩

/-- For an abelian sheaf `F` on `D` with `(R^q u^s) F = 0` for `1 ≤ q ≤ i` the cohomology
`H^i(T, u^s F)` is `H^i(u T, F)`. -/
def rightDerivedSectionsCollapseIso {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (u : C ⥤ D) [u.IsContinuous J K]
    [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]
    [(u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).Additive]
    [PreservesFiniteLimits (u.sheafPushforwardContinuous AddCommGrpCat.{v} J K)]
    [(u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).PreservesInjectiveObjects]
    [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{v})]
    [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{v})] (F : Sheaf K AddCommGrpCat.{v}) (T : C)
    (i : ℕ) (hF : ∀ q, 1 ≤ q → q ≤ i →
      IsZero (((u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).rightDerived q).obj F)) :
    (((sheafSections J AddCommGrpCat.{v}).obj (op T)).rightDerived i).obj
        ((u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).obj F) ≅
      (((sheafSections K AddCommGrpCat.{v}).obj (op (u.obj T))).rightDerived i).obj F :=
  RightDerivedEdgeIso.edgeAppIso (u.sheafPushforwardContinuous AddCommGrpCat.{v} J K)
      ((sheafSections J AddCommGrpCat.{v}).obj (op T)) F i hF ≪≫
    (CategoryTheory.Functor.rightDerivedIsoOfNatIso (Iso.refl _) i).app F

end DCAG.Cohomology.BiggerSite

end
