/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/SmallEtaleRestrictionFinalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.GlobalSections
public import Preliminaries.SitesAndSheaves.Localization.Relocalize
public import SchemeTheory.Descent.BaseSites
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf

/-!
# Sections of a presheaf on a category with a terminal object

## Main definitions

* `CategoryTheory.Presheaf.sectionsEquivObjOfIsTerminal`: the compatible families of sections of a
  presheaf of sets on a category with a terminal object `T` are the sections over `T`.

## References

* [Stacks Project, Tag 076T](https://stacks.math.columbia.edu/tag/076T)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace CategoryTheory.Presheaf

variable {C : Type u} [Category.{v} C] {T : C}

/-- On a category with a terminal object `T`, the compatible families of sections of a presheaf
of sets are the sections over `T`. -/
def sectionsEquivObjOfIsTerminal (hT : IsTerminal T) (F : Cᵒᵖ ⥤ Type w) :
    F.sections ≃ F.obj (op T) where
  toFun s := s.val (op T)
  invFun a :=
    ⟨fun W ↦ F.map (hT.from W.unop).op a, fun {W W'} f ↦
      (Functor.map_comp_apply F _ _ a).symm.trans
        (congrArg (fun g : W'.unop ⟶ T ↦ F.map g.op a) (hT.hom_ext (f.unop ≫ hT.from W.unop) _))⟩
  left_inv s := by
    ext W
    exact s.property (hT.from W.unop).op
  right_inv a :=
    (congrArg (fun g : T ⟶ T ↦ F.map g.op a) (hT.hom_ext (hT.from T) (𝟙 T))).trans
      (Functor.map_id_apply F _ a)

end CategoryTheory.Presheaf

end
