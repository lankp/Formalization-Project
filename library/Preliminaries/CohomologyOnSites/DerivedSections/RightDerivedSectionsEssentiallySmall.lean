/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedSections/
RightDerivedSectionsEssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.MonCat.Shrink
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Preserves.Yoneda
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.CohomologyOnSites.ChangeOfTopology.RestrictionAlongAFunctorOfSites
public import Preliminaries.CohomologyOnSites.DerivedSections.FreeYonedaSections
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CohomologyOnSites.Sites.GlobalSections.ModuleCohomologyComparison
public import Preliminaries.CommutativeAlgebra.CohomologyPresheaf.SiteSectionsComparison
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.DerivedCategories.DerivedCategory.SheafSectionsRightDerived
public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison
public import Preliminaries.SitesAndSheaves.Pretopology.SmallSubsite
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sheaf cohomology over an object is the right derived functor of the sections

Let `(C, J)` be a site whose objects may lie in a larger universe than its morphisms, `U` an object
of `C` and `F` a sheaf of abelian groups. If the category of sheaves of abelian groups has enough
injectives, then `H^p(U, F)` is the value at `F` of the `p`-th right derived functor of the sections
over `U`. This holds on every essentially small site.

## Main definitions

* `DCAG.Cohomology.FreeYonedaUnivLE.extZeroIsoSections`: the isomorphism `Ext^0(ℤ[U], -) ≅ Γ(U, -)`.
* `DCAG.Cohomology.FreeYonedaUnivLE.sheafCohomologyIsoRightDerivedSections`: an isomorphism
  `H^p(U, F) ≅ R^pΓ(U, F)`.

## Main results

* `ModuleSheafCohomology.nonempty_extFunctorObj_iso_rightDerived_of_extZeroIso`: a left exact
  functor isomorphic to `Ext^0(X, -)` has the right derived functors `Ext^p(X, -)`.
* `DCAG.Cohomology.FreeYonedaUnivLE.enoughInjectives_essentiallySmallSite`,
  `DCAG.Cohomology.FreeYonedaUnivLE.hasExt_essentiallySmallSite`: on an essentially small site there
  are enough injective sheaves of abelian groups, and the groups `Ext` lie in the universe of the
  morphisms of the site.

## Implementation notes

The isomorphism between `H^p(U, F)` and the right derived functor is chosen: its existence follows
from the universal property of `δ`-functors.

## References

* [Stacks Project, Tag 010U](https://stacks.math.columbia.edu/tag/010U)
* [Stacks Project, Tag 03AY](https://stacks.math.columbia.edu/tag/03AY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Abelian

namespace ModuleSheafCohomology

universe w v u

noncomputable section

/-- Let `G` be an additive left exact functor to abelian groups with `Ext^0(X, -) ≅ G`. Then
`Ext^n(X, -)` is the `n`-th right derived functor of `G`. -/
@[sga "3 XXIV 1.13" "more general"]
theorem nonempty_extFunctorObj_iso_rightDerived_of_extZeroIso
    {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] [EnoughInjectives A]
    (G : A ⥤ AddCommGrpCat.{w}) [G.Additive] [PreservesFiniteLimits G] (X : A)
    (α : extFunctorObj X 0 ≅ G) (n : ℕ) :
    Nonempty (extFunctorObj X n ≅ G.rightDerived n) := by
  let := HasDerivedCategory.standard A
  let := HasDerivedCategory.standard AddCommGrpCat.{w}
  let : (extDeltaFunctor (𝟭 A) X).IsUniversal :=
    extDeltaFunctor_isUniversal (𝟭 A) X (by
      intro I hI m a
      change Ext X I (m + 1) at a
      exact Ext.eq_zero_of_injective a)
  let : (DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives G).IsUniversal :=
    DeltaFunctor.isUniversal_of_isZero_injective _ (by
      intro m I _
      exact Functor.isZero_rightDerived_obj_injective_succ G m I)
  let e₀ : (extDeltaFunctor (𝟭 A) X).functor 0 ≅
      (DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives G).functor 0 :=
    Functor.leftUnitor _ ≪≫ α ≪≫ G.rightDerivedZeroIsoSelf.symm
  let β := DeltaFunctor.IsUniversal.isoOfIso e₀
  exact ⟨(Functor.leftUnitor _).symm ≪≫
    { hom := β.hom.app n
      inv := β.inv.app n
      hom_inv_id := congrArg (fun η ↦ η.app n) β.hom_inv_id
      inv_hom_id := congrArg (fun η ↦ η.app n) β.inv_hom_id }⟩

end

end ModuleSheafCohomology

namespace DCAG.Cohomology.FreeYonedaUnivLE

universe s v u

noncomputable section

/-- The functor of sections over an object, on sheaves of abelian groups, is left exact. -/
@[sga "4 V 2.3.1" "left exactness of Γ(X"]
instance preservesFiniteLimits_sheafSections_obj {D : Type u} [Category.{v} D]
    (K : GrothendieckTopology D) (U : D) :
    PreservesFiniteLimits ((sheafSections K AddCommGrpCat.{s}).obj (op U)) :=
  preservesFiniteLimits_of_natIso (sheafSectionsNatIsoEvaluation K AddCommGrpCat.{s}).symm

section EnoughInjectives

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]

/-- The isomorphism `Ext^0(ℤ[U], -) ≅ Γ(U, -)` of functors on sheaves of abelian groups. -/
def extZeroIsoSections (U : C) :
    extFunctorObj.{v} ((FreeYoneda.freeYoneda J).obj U) 0 ≅
      (sheafSections J AddCommGrpCat.{v}).obj (op U) :=
  NatIso.ofComponents (fun F ↦ (FreeYoneda.extSectionsAddEquiv U F).toAddCommGrpIso) (by
    intro F G f
    ext e
    exact (congrArg (FreeYoneda.sectionsEquiv U G)
      (ModuleSheafCohomology.addEquiv₀_comp_mk₀ e f)).trans
        (FreeYoneda.sectionsEquiv_naturality U _ f))

/-- An isomorphism between the cohomology `H^p(T, F)` of a sheaf of abelian groups over an object
`T` and the value at `F` of the `p`-th right derived functor of the sections over `T`. -/
@[sga "4 V 2.1.2" "H^q(X"]
def sheafCohomologyIsoRightDerivedSections [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]
    (F : Sheaf J AddCommGrpCat.{v}) (p : ℕ) (T : C) :
    Sheaf.H' F p T ≅
      (((sheafSections J AddCommGrpCat.{v}).obj (op T)).rightDerived p).obj F :=
  (ModuleSheafCohomology.nonempty_extFunctorObj_iso_rightDerived_of_extZeroIso _ _
    (extZeroIsoSections J T) p).some.app F

end EnoughInjectives

section EssentiallySmall

variable {C : Type u} [Category.{v} C] [EssentiallySmall.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{v}]

/-- The category of sheaves of abelian groups on an essentially small site has enough injectives. -/
theorem enoughInjectives_essentiallySmallSite :
    EnoughInjectives (Sheaf J AddCommGrpCat.{v}) :=
  have := Sheaf.isGrothendieckAbelian_of_essentiallySmall.{v} J AddCommGrpCat.{v}
  inferInstance

/-- The groups `Ext` of sheaves of abelian groups on an essentially small site lie in the universe
of the morphisms of the site. -/
theorem hasExt_essentiallySmallSite : HasExt.{v} (Sheaf J AddCommGrpCat.{v}) :=
  have := Sheaf.isGrothendieckAbelian_of_essentiallySmall.{v} J AddCommGrpCat.{v}
  inferInstance

end EssentiallySmall

end

end DCAG.Cohomology.FreeYonedaUnivLE

end
