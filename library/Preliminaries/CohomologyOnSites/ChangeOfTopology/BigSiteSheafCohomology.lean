/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/BigSiteSheafCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.ModulesOnSites.Sites.Cocontinuous.LowerShriekExactness
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Preliminaries.SitesAndSheaves.GlobalSections.ModuleCohomologyComparisonDef
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.Simplicial.ComponentSumNaturality.ComponentCohomology

/-!
# Global sheaf cohomology does not change on a bigger site

Let `G : C ⥤ D` be a continuous functor between sites carrying a terminal object of `C` to a
terminal object of `D`. Restriction of abelian sheaves along `G` does not change global
cohomology, where cohomology is Mathlib's `Ext`-based `CategoryTheory.Sheaf.H`.

The argument never passes through a global sections functor. Global cohomology *is* `Ext` out of
the constant sheaf `ℤ`, so the comparison is an instance of
`DCAG.Cohomology.ExtComparison.extFunctorObjIsoCompOfIso`: `Ext` out of the image of a left
adjoint is computed on the other side of the adjunction. The left adjoint here is lower shriek,
the right adjoint is restriction, and the identification of the two constant sheaves is
`constantSheafCompSheafPullbackIso`. Because `extFunctorObjIsoCompOfIso` is stated for abstract
abelian categories, no site is required to be small: the two sheaf categories need only share
their morphism universe, which they do as soon as the two sites have their objects in one
universe.

## Main results

* `DCAG.Cohomology.BiggerSite.preservesInjectiveObjects_sheafPushforwardContinuous`:
  restriction preserves injective abelian sheaves.

## Implementation notes

`DCAG.Cohomology.ExtComparison.extFunctorObjIsoCompOfIso` needs the `Ext`-groups to live in
the morphism universe of the two categories, so `sheafCohomologyIso` is stated there. The
objectwise form `sheafHAddEquiv` is stated for an arbitrary `Ext` universe, the two being
bridged by `DCAG.Cohomology.SimplicialComponent.extChgUnivAddEquiv`. The two cohomology
groups then lie in `AddCommGrpCat` at two different universes, so that bridge is an additive
equivalence and not an isomorphism of a category; this is why `sheafHAddEquiv` and its
naturality are phrased with `AddEquiv` and elements rather than as an isomorphism of functors.

`extChgUniv_comp` and `extChgUniv_mk₀` say that the change of `Ext` universe is compatible with
composition of `Ext`-classes and with the class of a morphism. Both hold because
`CategoryTheory.Abelian.Ext.homEquiv_chgUniv` says the change of universe commutes with the
identification of an `Ext`-group with a group of morphisms of the derived category, and that
identification is how composition on `Ext` is defined.

## References

* [Stacks Project, Tag 03YU](https://stacks.math.columbia.edu/tag/03YU)
* [Stacks Project, Tag 04BH](https://stacks.math.columbia.edu/tag/04BH)
* [Stacks Project, Tag 015Z](https://stacks.math.columbia.edu/tag/015Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

universe w w' a vA uA v v' u u'

namespace DCAG.Cohomology.BiggerSite

/-! ### The constant sheaf and lower shriek -/

section ConstantSheaf

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (G : C ⥤ D)
  (A : Type uA) [Category.{vA} A] [G.IsContinuous J K]

/-- **Sections of a restricted sheaf over an object are sections over its image.**
Restriction along `G` followed by sections over `e : C` is sections over `G e`. -/
def sheafPushforwardContinuousCompSheafSectionsIso (e : C) :
    G.sheafPushforwardContinuous A J K ⋙ (sheafSections J A).obj (op e) ≅
      (sheafSections K A).obj (op (G.obj e)) :=
  Iso.refl _

end ConstantSheaf

/-! ### Exactness of restriction, and preservation of injectives -/

section Exactness

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (G : C ⥤ D)

variable [G.IsContinuous J K] [HasSheafify J Ab.{a}] [HasSheafify K Ab.{a}]
  [HasPullbacks C] [HasEqualizers C] [PreservesLimitsOfShape WalkingCospan G]
  [PreservesLimitsOfShape WalkingParallelPair G]
  [∀ P : Cᵒᵖ ⥤ Ab.{a}, G.op.HasPointwiseLeftKanExtension P]

/-- **Restriction preserves injective abelian sheaves.** Restriction along `G` has lower shriek
as a left adjoint, and lower shriek is exact when `C` has fibre products and equalizers which
`G` preserves (Stacks 04BH); a functor with an exact left adjoint preserves injective objects
(Stacks 015Z). -/
theorem preservesInjectiveObjects_sheafPushforwardContinuous :
    (G.sheafPushforwardContinuous Ab.{a} J K).PreservesInjectiveObjects := by
  let R := G.sheafPushforwardContinuous Ab.{a} J K
  let L := Functor.sheafPullbackConstruction.sheafPullback G Ab.{a} J K
  let adj : L ⊣ R := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G Ab.{a} J K
  let hlim : PreservesFiniteLimits L :=
    DCAG.Sites.LowerShriek.gShriek_preservesFiniteLimits G J K
  let hcolim : PreservesFiniteColimits L :=
    DCAG.Sites.LowerShriek.gShriek_preservesFiniteColimits Ab.{a} G J K
  let : R.Additive := Functor.additive_of_preserves_binary_products _
  let : L.Additive := adj.left_adjoint_additive
  exact preservesInjectiveObjects_of_isExact R L adj ⟨hlim, hcolim⟩

end Exactness

end DCAG.Cohomology.BiggerSite

end
