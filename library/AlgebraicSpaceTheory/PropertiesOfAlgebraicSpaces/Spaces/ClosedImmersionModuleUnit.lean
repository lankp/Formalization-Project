/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionModuleUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctions
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RegularSections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModuleEssentialImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialSurjectivity
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposLowerShriekUnit
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SitesAndSheaves.Sheaf.HasSheafComposeForgetRing
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# Vanishing of the stalk of a module from its underlying sheaf of sets

## Main results

* `AlgebraicGeometry.Space.subsingleton_moduleStalkLarge_of_subsingleton_stalkSet`: a sheaf of
  modules on the small étale site has zero stalk at a geometric point if the stalk of its underlying
  sheaf of sets has at most one element.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.SheafOfModules DCAG.Sheaves.RingedToposModules
open DCAG.Sheaves.ToposPushforward

attribute [local instance] FinallySmall.preservesColimitsOfShape_of_isFiltered

universe v' u' u m

/-- The colimit of a filtered diagram of abelian groups is zero if the colimit of the underlying
diagram of sets has at most one element. -/
theorem CategoryTheory.Limits.isZero_colimit_of_subsingleton_colimitType {J : Type*} [Category J]
    [IsFiltered J] (G : J ⥤ AddCommGrpCat.{m}) [HasColimit G]
    [Subsingleton (G ⋙ forget AddCommGrpCat).ColimitType] : IsZero (colimit G) := by
  refine (IsZero.iff_id_eq_zero _).2 (colimit.hom_ext fun j ↦ ?_)
  ext a
  obtain ⟨k, f, g, hfg⟩ := (Functor.ιColimitType_eq_iff_of_isFiltered
    (F := G ⋙ forget AddCommGrpCat) a (0 : G.obj j)).mp (Subsingleton.elim _ _)
  calc
    colimit.ι G j a = colimit.ι G k (G.map f a) := by simp
    _ = colimit.ι G k (G.map g (0 : G.obj j)) := congrArg _ hfg
    _ = 0 := by simp

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Z X : AlgebraicSpaces B S hS}

/-- The colimit of a presheaf of sets over the elements of the geometric fibre is the set-valued
stalk at the geometric point, for values in any universe. -/
private def fiberColimitEquivStalkSet.{w} (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (x : GeometricPoint B S hS F) (P : (SmallEtale B S hS F)ᵒᵖ ⥤ Type w) :
    ((Functor.Elements.π (geometricFiber B S hS F x)).op ⋙ P).ColimitType ≃ stalkSet x P where
  toFun := Quot.map
    (fun a ↦ ⟨op ((fiberElementsToNeighborhood B S hS F x).obj a.1.unop), a.2⟩)
    (by
      rintro ⟨j, a⟩ ⟨k, b⟩ ⟨f, h⟩
      exact ⟨((fiberElementsToNeighborhood B S hS F x).map f.unop).op, h⟩)
  invFun := Quot.map
    (fun a ↦ ⟨op ((neighborhoodToFiberElements B S hS F x).obj a.1.unop), a.2⟩)
    (by
      rintro ⟨j, a⟩ ⟨k, b⟩ ⟨f, h⟩
      exact ⟨((neighborhoodToFiberElements B S hS F x).map f.unop).op, h⟩)
  left_inv a := by
    induction a using Quot.inductionOn
    rfl
  right_inv a := by
    induction a using Quot.inductionOn
    rfl

/-- Let `F` be a sheaf of modules over a sheaf of commutative rings on the small étale site of `X`.
If the stalk at a geometric point of the sheaf of sets underlying `F` has at most one element, then
so has the module stalk at the corresponding point of the site. -/
theorem subsingleton_moduleStalkLarge_of_subsingleton_stalkSet
    (X : AlgebraicSpaces B S hS) (x : GeometricPoint B S hS X.1)
    (O : Sheaf (SmallEtale.topology B S hS X.1) CommRingCat.{u})
    (F : SheafOfModules.{m} (DCAG.commRingSheafToRingSheaf.{u, u + 1, u} O))
    (h : Subsingleton
      (stalkSet x (((SheafOfModules.toSheaf _).obj F).obj ⋙ forget AddCommGrpCat.{m}))) :
    Subsingleton (DCAG.moduleStalkLarge (etaleSitePoint B S hS X.1 x X.2) O F) := by
  classical
  let p := etaleSitePoint B S hS X.1 x X.2
  have hp : p.fiber = geometricFiber B S hS X.1 x := etaleSitePoint_fiber B S hS X.1 x X.2
  let D := FinallySmall.FilteredFinalModel.{u} (p.fiber.Elementsᵒᵖ)
  let J : D ⥤ p.fiber.Elementsᵒᵖ := FinallySmall.fromFilteredFinalModel _
  let P0 := F.val.presheaf
  let P := P0 ⋙ AddCommGrpCat.uliftFunctor.{u} ⋙ forget AddCommGrpCat
  let G := (Functor.Elements.π p.fiber).op ⋙ P0 ⋙ AddCommGrpCat.uliftFunctor.{u}
  let _ : HasColimit G := Functor.Final.hasColimit_of_comp J
  let up : stalkSet x (P0 ⋙ forget AddCommGrpCat.{m}) → stalkSet x P :=
    Quot.map (fun a ↦ by
        dsimp [SmallEtaleNeighborhood.sections, AddCommGrpCat.uliftFunctor] at a ⊢
        exact ⟨a.1, ULift.up.{u, m} a.2⟩)
      (by
        rintro ⟨j, a⟩ ⟨k, b⟩ ⟨f, h⟩
        exact ⟨f, congrArg ULift.up h⟩)
  have hup : Function.Surjective up := by
    intro a
    induction a using Quot.inductionOn with
    | h a => exact ⟨Quot.mk _ ⟨a.1, a.2.down⟩, rfl⟩
  have : Subsingleton (stalkSet x (P0 ⋙ forget AddCommGrpCat.{m})) := h
  have hStalk : Subsingleton (stalkSet x P) := hup.subsingleton
  have e : (G ⋙ forget AddCommGrpCat).ColimitType ≃ stalkSet x P := by
    change ((Functor.Elements.π p.fiber).op ⋙ P).ColimitType ≃ _
    rw [hp]
    exact fiberColimitEquivStalkSet B S hS X.1 x P
  have : Subsingleton (G ⋙ forget AddCommGrpCat).ColimitType := e.subsingleton
  exact ((forget AddCommGrpCat).mapIso
      (Functor.Final.colimitIso J G)).toEquiv.subsingleton_congr.mpr
    (AddCommGrpCat.subsingleton_of_isZero (isZero_colimit_of_subsingleton_colimitType G))

end AlgebraicGeometry.Space
