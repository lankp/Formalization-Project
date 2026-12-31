/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedSheafExtOpenSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedRestrictionToOpens
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedSheafExt
public import Preliminaries.CohomologyOfSheaves.InternalHom.HomComplexAlgebraOpenSubspace
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedComposition
public import Preliminaries.CohomologyOnSites.InternalHom.PushforwardAlongEquivalence
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive

/-!
# Ext sheaves commute with restriction to an open subspace

Let `U` be an open of a ringed space `(Y, O_Y)`. For objects `K` and `L` of `D(O_Y)` there are
isomorphisms `RSheafHom(K, L)|_U ≅ RSheafHom(K|_U, L|_U)` and `Ext^n(K, L)|_U ≅ Ext^n(K|_U, L|_U)`,
natural in both variables.

## Main definitions

* `DCAG.SheafOfModules.openSubspaceRestrictFunctor`: the restriction of modules to the open
  subspace.
* `DCAG.SheafOfModules.derivedSheafHomOpenSubspaceIso`: the isomorphism for the derived internal
  Hom.
* `DCAG.SheafOfModules.derivedSheafExtOpenSubspaceIso`: the isomorphism for the Ext sheaves.

## References

* [Stacks Project, Tag 08DL](https://stacks.math.columbia.edu/tag/08DL)
* [Stacks Project, Tag 0BQP](https://stacks.math.columbia.edu/tag/0BQP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace DCAG.SheafOfModules

universe u

attribute [local instance] HasDerivedCategory.standard

variable {Y : RingedSpace.{u, u}} (U : Opens Y.carrier)

/-! ### Restriction to the open subspace -/

/-- The restriction of `O_Y`-modules to the open subspace `U`. -/
def openSubspaceRestrictFunctor :
    StructureSheafModules Y.sheaf ⥤ StructureSheafModules (openSubspace U).sheaf :=
  _root_.SheafOfModules.overFunctor.{u} (structureSheaf Y.sheaf) U ⋙
    sliceToSubspaceFunctor Y.sheaf U

/-- Restriction to the open subspace is the restriction functor `j^*` of extension by zero. -/
theorem openSubspaceRestrictFunctor_eq_jStar :
    openSubspaceRestrictFunctor U = ExtensionByZeroModules.jStar U (structureSheaf Y.sheaf) :=
  rfl

/-- Restriction to the open subspace is additive. -/
instance openSubspaceRestrictFunctor_additive : (openSubspaceRestrictFunctor U).Additive :=
  inferInstanceAs (_root_.SheafOfModules.overFunctor.{u} (structureSheaf Y.sheaf) U ⋙
    sliceToSubspaceFunctor Y.sheaf U).Additive

/-- Restriction to the open subspace is left exact. -/
instance openSubspaceRestrictFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (openSubspaceRestrictFunctor U) :=
  inferInstanceAs (PreservesFiniteLimits
    (_root_.SheafOfModules.overFunctor.{u} (structureSheaf Y.sheaf) U ⋙
      sliceToSubspaceFunctor Y.sheaf U))

/-- Restriction to the open subspace is right exact. -/
instance openSubspaceRestrictFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (openSubspaceRestrictFunctor U) :=
  inferInstanceAs (PreservesFiniteColimits
    (_root_.SheafOfModules.overFunctor.{u} (structureSheaf Y.sheaf) U ⋙
      sliceToSubspaceFunctor Y.sheaf U))

/-- The derived restriction to the open subspace is the composite of the derived restriction to the
slice site and the equivalence with the open subspace. It is reducible since it only abbreviates an
isomorphism of composites. -/
abbrev openSubspaceRestrictCompIso :
    (openSubspaceRestrictFunctor U).mapDerivedCategory ≅
      (_root_.SheafOfModules.overFunctor.{u} (structureSheaf Y.sheaf) U).mapDerivedCategory ⋙
        (sliceToSubspaceFunctor Y.sheaf U).mapDerivedCategory :=
  DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso
    (_root_.SheafOfModules.overFunctor.{u} (structureSheaf Y.sheaf) U)
    (sliceToSubspaceFunctor Y.sheaf U)

/-! ### The derived internal Hom -/

/-- The equivalence between modules on the slice site over `U` and on the open subspace `U` is
compatible with the derived internal Hom. -/
def derivedSheafHomSliceToSubspaceIso
    (K L : DerivedCategory (_root_.SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf ((ringedSite Y.sheaf).over U).O))) :
    (sliceToSubspaceFunctor Y.sheaf U).mapDerivedCategory.obj
        (((RingedSite.derivedSheafHomBifunctor ((ringedSite Y.sheaf).over U)).obj (op K)).obj L) ≅
      ((RingedSite.derivedSheafHomBifunctor (ringedSite (openSubspace U).sheaf)).obj
        (op ((sliceToSubspaceFunctor Y.sheaf U).mapDerivedCategory.obj K))).obj
          ((sliceToSubspaceFunctor Y.sheaf U).mapDerivedCategory.obj L) :=
  have := openSubspaceEquivalenceFunctorIsContinuous U
  have := openSubspaceEquivalenceInverseIsContinuous U
  RingedSite.equivalenceDerivedSheafHomIso
    (X := (ringedSite Y.sheaf).over U) (Y := ringedSite (openSubspace U).sheaf)
    U.overEquivalence.symm (openSubspacePhi U) (hφ := isIso_openSubspacePhi U)
    (hlim := inferInstanceAs (PreservesFiniteLimits (sliceToSubspaceFunctor Y.sheaf U)))
    (hcolim := inferInstanceAs (PreservesFiniteColimits (sliceToSubspaceFunctor Y.sheaf U)))
    K L

/-- The transport of the derived internal Hom off the slice site is natural in the second,
covariant variable. -/
theorem derivedSheafHomSliceToSubspaceIso_natural_right
    (K : DerivedCategory (_root_.SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf ((ringedSite Y.sheaf).over U).O)))
    {L L' : DerivedCategory (_root_.SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf ((ringedSite Y.sheaf).over U).O))}
    (g : L ⟶ L') :
    (sliceToSubspaceFunctor Y.sheaf U).mapDerivedCategory.map
        (((RingedSite.derivedSheafHomBifunctor ((ringedSite Y.sheaf).over U)).obj (op K)).map g) ≫
        (derivedSheafHomSliceToSubspaceIso U K L').hom =
      (derivedSheafHomSliceToSubspaceIso U K L).hom ≫
        ((RingedSite.derivedSheafHomBifunctor (ringedSite (openSubspace U).sheaf)).obj
          (op ((sliceToSubspaceFunctor Y.sheaf U).mapDerivedCategory.obj K))).map
            ((sliceToSubspaceFunctor Y.sheaf U).mapDerivedCategory.map g) :=
  have := openSubspaceEquivalenceFunctorIsContinuous U
  have := openSubspaceEquivalenceInverseIsContinuous U
  RingedSite.equivalenceDerivedSheafHomIso_natural_right
    (X := (ringedSite Y.sheaf).over U) (Y := ringedSite (openSubspace U).sheaf)
    U.overEquivalence.symm (openSubspacePhi U) (hφ := isIso_openSubspacePhi U)
    (hlim := inferInstanceAs (PreservesFiniteLimits (sliceToSubspaceFunctor Y.sheaf U)))
    (hcolim := inferInstanceAs (PreservesFiniteColimits (sliceToSubspaceFunctor Y.sheaf U)))
    g

/-- For objects `K`, `L` of `D(O_Y)`, the isomorphism `RSheafHom(K, L)|_U ≅ RSheafHom(K|_U, L|_U)`
on the open subspace `U`. -/
def derivedSheafHomOpenSubspaceIso (K L : DerivedCategory (StructureSheafModules Y.sheaf)) :
    (openSubspaceRestrictFunctor U).mapDerivedCategory.obj
        (((derivedSheafHom Y.sheaf).obj (op K)).obj L) ≅
      ((derivedSheafHom (openSubspace U).sheaf).obj
        (op ((openSubspaceRestrictFunctor U).mapDerivedCategory.obj K))).obj
          ((openSubspaceRestrictFunctor U).mapDerivedCategory.obj L) :=
  (openSubspaceRestrictCompIso U).app _ ≪≫
    (sliceToSubspaceFunctor Y.sheaf U).mapDerivedCategory.mapIso
      (derivedSheafHomRestrictionIso Y.sheaf U K L) ≪≫
    derivedSheafHomSliceToSubspaceIso U _ _ ≪≫
    ((derivedSheafHom (openSubspace U).sheaf).mapIso
      ((openSubspaceRestrictCompIso U).app K).op).app _ ≪≫
    ((derivedSheafHom (openSubspace U).sheaf).obj _).mapIso
      ((openSubspaceRestrictCompIso U).app L).symm

/-- The comparison of derived internal Homs is natural in the second, covariant variable. -/
theorem derivedSheafHomOpenSubspaceIso_natural_right
    (K : DerivedCategory (StructureSheafModules Y.sheaf))
    {L L' : DerivedCategory (StructureSheafModules Y.sheaf)} (g : L ⟶ L') :
    (openSubspaceRestrictFunctor U).mapDerivedCategory.map
        (((derivedSheafHom Y.sheaf).obj (op K)).map g) ≫
        (derivedSheafHomOpenSubspaceIso U K L').hom =
      (derivedSheafHomOpenSubspaceIso U K L).hom ≫
        ((derivedSheafHom (openSubspace U).sheaf).obj
          (op ((openSubspaceRestrictFunctor U).mapDerivedCategory.obj K))).map
            ((openSubspaceRestrictFunctor U).mapDerivedCategory.map g) := by
  have h1 := (openSubspaceRestrictCompIso U).hom.naturality
    (((derivedSheafHom Y.sheaf).obj (op K)).map g)
  have h2 := (CommSq.mk (derivedSheafHomRestrictionIso_natural_right Y.sheaf U g (K := K))).map
    (sliceToSubspaceFunctor Y.sheaf U).mapDerivedCategory
  have h3 := derivedSheafHomSliceToSubspaceIso_natural_right U
    ((derivedRestrict Y.sheaf U).obj K) ((derivedRestrict Y.sheaf U).map g)
  have h4 := ((derivedSheafHom (openSubspace U).sheaf).map
    ((openSubspaceRestrictCompIso U).app K).op.hom).naturality
      ((sliceToSubspaceFunctor Y.sheaf U).mapDerivedCategory.map
        ((derivedRestrict Y.sheaf U).map g))
  have h5 := (openSubspaceRestrictCompIso U).inv.naturality g
  have h5' := (CommSq.mk h5).map ((derivedSheafHom (openSubspace U).sheaf).obj
    (op ((openSubspaceRestrictFunctor U).mapDerivedCategory.obj K)))
  exact ((CommSq.mk h1).vert_comp
    (h2.vert_comp ((CommSq.mk h3).vert_comp ((CommSq.mk h4).vert_comp h5')))).w

/-! ### The Ext sheaves -/

/-- For objects `K`, `L` of `D(O_Y)`, the isomorphism `Ext^n(K, L)|_U ≅ Ext^n(K|_U, L|_U)` on the
open subspace `U`. -/
def derivedSheafExtOpenSubspaceIso (K L : DerivedCategory (StructureSheafModules Y.sheaf))
    (n : ℤ) :
    (openSubspaceRestrictFunctor U).obj (derivedSheafExt Y.sheaf K L n) ≅
      derivedSheafExt (openSubspace U).sheaf
        ((openSubspaceRestrictFunctor U).mapDerivedCategory.obj K)
        ((openSubspaceRestrictFunctor U).mapDerivedCategory.obj L) n :=
  ((DCAG.Homology.derivedHomologyIso (openSubspaceRestrictFunctor U) n).app
      (((derivedSheafHom Y.sheaf).obj (op K)).obj L)).symm ≪≫
    (DerivedCategory.homologyFunctor (StructureSheafModules (openSubspace U).sheaf) n).mapIso
      (derivedSheafHomOpenSubspaceIso U K L)

/-- The isomorphism `Ext^n(K, L)|_U ≅ Ext^n(K|_U, L|_U)` is natural in `L`. -/
theorem derivedSheafExtOpenSubspaceIso_natural_right
    (K : DerivedCategory (StructureSheafModules Y.sheaf))
    {L L' : DerivedCategory (StructureSheafModules Y.sheaf)} (g : L ⟶ L') (n : ℤ) :
    (openSubspaceRestrictFunctor U).map (derivedSheafExtMap Y.sheaf n (𝟙 K) g) ≫
        (derivedSheafExtOpenSubspaceIso U K L' n).hom =
      (derivedSheafExtOpenSubspaceIso U K L n).hom ≫
        derivedSheafExtMap (openSubspace U).sheaf n (𝟙 _)
          ((openSubspaceRestrictFunctor U).mapDerivedCategory.map g) := by
  have hid : ∀ {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
      (A : DerivedCategory (StructureSheafModules Rc))
      {B B' : DerivedCategory (StructureSheafModules Rc)} (b : B ⟶ B'),
      derivedSheafExtMap Rc n (𝟙 A) b =
        (DerivedCategory.homologyFunctor (StructureSheafModules Rc) n).map
          (((derivedSheafHom Rc).obj (op A)).map b) := fun Rc A _ _ b ↦
    congrArg (DerivedCategory.homologyFunctor (StructureSheafModules Rc) n).map
      (RingedSite.derivedSheafHomMap_id_left (ringedSite Rc) (derivedInternalHom Rc) A b)
  have h1 := (DCAG.Homology.derivedHomologyIso (openSubspaceRestrictFunctor U) n).inv.naturality
    (((derivedSheafHom Y.sheaf).obj (op K)).map g)
  have h2 := (CommSq.mk (derivedSheafHomOpenSubspaceIso_natural_right U K g)).map
    (DerivedCategory.homologyFunctor (StructureSheafModules (openSubspace U).sheaf) n)
  rw [hid, hid]
  exact ((CommSq.mk h1).vert_comp h2).w

end DCAG.SheafOfModules

end
