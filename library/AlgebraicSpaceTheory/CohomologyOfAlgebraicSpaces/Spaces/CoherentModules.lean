/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentGrothendieck
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceFiniteFamilies
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentFromCoherence
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# Coherent modules on an algebraic space

A module on an algebraic space is coherent if it is quasi-coherent and coherent as a sheaf of
modules on the small étale ringed site.  The second condition implies the first.

## Main definitions

* `IsCoherent`: coherence of a module on an algebraic space.
* `CoherentModules`: the category of coherent modules.

## Main results

* `IsCoherent.of_isZero`: the zero module is coherent.
* `isCoherent_of_isCoherentOnSite`: coherence on the small étale site suffices.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01BY, 03DL, 07UA, 07UC
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v m

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C]

/-- In a preadditive category with finite products, a property of objects that is closed under
finite coproducts is closed under finite products. -/
lemma IsClosedUnderFiniteProducts.of_isClosedUnderFiniteCoproducts [Preadditive C]
    [HasFiniteProducts C] (P : ObjectProperty C) [P.IsClosedUnderFiniteCoproducts] :
    P.IsClosedUnderFiniteProducts := by
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  have : P.IsClosedUnderIsomorphisms :=
    IsClosedUnderBinaryCoproducts.closedUnderIsomorphisms P
  refine ⟨fun J _ ↦ ⟨?_⟩⟩
  rintro X ⟨p⟩
  exact P.prop_of_iso (IsLimit.conePointUniqueUpToIso (biproduct.isLimit _)
      ((IsLimit.postcomposeHomEquiv Discrete.natIsoFunctor _).2 p.isLimit))
    (P.prop_of_isColimit_cofan (biproduct.isColimit _)
      (fun j ↦ p.prop_diag_obj (Discrete.mk j)))

end CategoryTheory.ObjectProperty

namespace DCAG.SheafOfModules

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- Coherent sheaves of modules on a ringed space are closed under finite products. -/
instance coherentModules_isClosedUnderFiniteProducts :
    (coherentModules R).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.of_isClosedUnderFiniteCoproducts _

end DCAG.SheafOfModules

namespace CategoryTheory.GrothendieckTopology

/-- The family of all objects of a site covers the final object. -/
lemma coversTop_self {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) :
    J.CoversTop (fun Y : C ↦ Y) := fun Y ↦
  Sieve.id_mem_iff_eq_top.1
    ((Sieve.mem_ofObjects_iff (fun Y : C ↦ Y) (𝟙 Y)).2 ⟨Y, ⟨𝟙 Y⟩⟩) ▸ J.top_mem Y

end CategoryTheory.GrothendieckTopology

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- A coherent module on an algebraic space is a quasi-coherent module which is coherent on its
small étale ringed site. -/
@[stacks 07UA]
class IsCoherent (M : Modules.{u, m} B S hS F hF) : Prop
    extends SheafOfModules.IsQuasicoherentOnSite M, SheafOfModules.IsCoherentOnSite M

/-- Coherence as a property of the objects of the category of modules on an algebraic space. -/
abbrev isCoherent : ObjectProperty (Modules.{u, m} B S hS F hF) :=
  fun M ↦ IsCoherent B S hS F hF M

/-- The category `Coh(𝒪_X)` of coherent modules on an algebraic space, a full subcategory of all
modules: the category of [Stacks, Tag 07UC]. -/
abbrev CoherentModules := (isCoherent.{u, m} B S hS F hF).FullSubcategory

/-- An object of the category of coherent modules on an algebraic space is coherent. -/
instance instIsCoherentCoherentModulesObj (M : CoherentModules.{u, m} B S hS F hF) :
    IsCoherent B S hS F hF M.obj := M.property

/-- A zero module on an algebraic space is coherent. -/
theorem IsCoherent.of_isZero {M : Modules.{u, m} B S hS F hF} (hM : IsZero M) :
    IsCoherent B S hS F hF M :=
  { __ := SheafOfModules.IsQuasicoherentOnSite.of_isZero hM
    __ := DCAG.SheafOfModules.isCoherentOnSite_zero hM }

/-- The coherent modules on an algebraic space contain a zero object. -/
instance isCoherent_containsZero : (isCoherent.{u, u} B S hS F hF).ContainsZero where
  exists_zero := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := Modules.{u, u} B S hS F hF)
    exact ⟨Z, hZ, IsCoherent.of_isZero B S hS F hF hZ⟩

/-- A module on an algebraic space that is coherent on the small étale site is coherent:
quasi-coherence follows. -/
theorem isCoherent_of_isCoherentOnSite (M : Modules.{u, u} B S hS F hF)
    [SheafOfModules.IsCoherentOnSite M] : IsCoherent B S hS F hF M where

end AlgebraicGeometry.Space

end
