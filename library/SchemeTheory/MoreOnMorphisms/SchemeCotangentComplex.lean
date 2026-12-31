/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Cotangent/SchemeCotangentComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicTopology.DoldKan.PInfty
public import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.EpiMono
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CommutativeAlgebra.SheavesOfRings.CotangentComplex
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Descent.AssociatedModule.BaseRingedSite
public import SchemeTheory.Descent.AssociatedModule.Functor
public import SchemeTheory.Descent.AssociatedModule.PresheafPullback
public import SchemeTheory.Descent.AssociatedModule.RingedSite
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings

/-!
# The Zariski ringed topoi of a morphism of schemes

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom`: a morphism of schemes as a morphism of the
  Zariski ringed topoi.

## Main results

* `TopologicalSpace.Opens.representablyFlat_map`, `TopologicalSpace.Opens.isMorphismOfSites_map`:
  inverse images of opens under a continuous map define a representably flat functor and a morphism
  of sites.

## References

* [Stacks Project, Tag 08T2](https://stacks.math.columbia.edu/tag/08T2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Sheaves.ToposPullback

universe u

namespace TopologicalSpace.Opens

/-- The functor of inverse images of opens under a continuous map is representably flat. -/
instance representablyFlat_map {S T : TopCat.{u}} (g : S ⟶ T) :
    RepresentablyFlat (Opens.map g) := by
  constructor
  intro V
  refine { cone_objs := ?_, cone_maps := ?_, nonempty := ?_ }
  · intro A B
    exact ⟨StructuredArrow.mk (Y := A.right ⊓ B.right)
        (homOfLE (le_inf (leOfHom A.hom) (leOfHom B.hom))),
      StructuredArrow.homMk (homOfLE inf_le_left) (Subsingleton.elim _ _),
      StructuredArrow.homMk (homOfLE inf_le_right) (Subsingleton.elim _ _), trivial⟩
  · intro A B a b
    refine ⟨A, 𝟙 A, ?_⟩
    rw [show a = b from StructuredArrow.hom_ext a b (Subsingleton.elim _ _)]
  · exact ⟨StructuredArrow.mk (Y := ⊤) (homOfLE le_top)⟩

/-- The functor of inverse images of opens under a continuous map is a morphism of sites. -/
theorem isMorphismOfSites_map {S T : TopCat.{u}} (g : S ⟶ T) :
    (Opens.map g).IsMorphismOfSites
      (Opens.grothendieckTopology T) (Opens.grothendieckTopology S) :=
  Functor.isMorphismOfSites_of_representablyFlat _ _ _

end TopologicalSpace.Opens

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The map `𝒪_Y ⟶ f_* 𝒪_X` of a morphism of schemes, as a morphism of sheaves of rings on the site
of opens of `Y`. -/
noncomputable def zariskiSharp :
    Y.zariskiRingedTopos.O ⟶
      ((Opens.map f.base).sheafPushforwardContinuous CommRingCat.{u}
        (Opens.grothendieckTopology ↥Y) (Opens.grothendieckTopology ↥X)).obj X.sheaf :=
  ObjectProperty.homMk f.c

/-- A morphism of schemes as a morphism of the Zariski ringed topoi. -/
noncomputable def zariskiRingedToposHom :
    RingedToposHom X.zariskiRingedTopos Y.zariskiRingedTopos where
  toToposHom := (Opens.isMorphismOfSites_map f.base).morphismOfTopoi
  fSharp := zariskiSharp f ≫ (restrictionCommRingIso
    (Opens.grothendieckTopology ↥Y) (Opens.grothendieckTopology ↥X)
    (Opens.map f.base) X.sheaf).inv

end AlgebraicGeometry.Scheme.Hom
