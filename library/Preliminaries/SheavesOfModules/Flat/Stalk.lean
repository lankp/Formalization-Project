/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/Flat/Stalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.CommRingCat
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.SheavesOfModules.TensorExactness
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.ModulesOnSites.Sheaf.FlatSheafification
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.SheavesOnSpaces.RingedSpace.OfSheaf

/-!
# Flatness of a sheaf of modules on stalks

## Main results

* `AlgebraicGeometry.SheafOfModules.sheafTensorRight_exact_iff_preservesMonomorphisms`: a sheaf of
  modules `F` is flat if and only if `- ⊗ F` preserves monomorphisms.
* `AlgebraicGeometry.SheafOfModules.flat_iff_sheafTensorRight_preservesMonomorphisms`: a sheaf of
  modules `F` is flat in the sense of `OXModule.Flat` if and only if `- ⊗ F` preserves
  monomorphisms.
* `AlgebraicGeometry.SheafOfModules.isFlat_iff_stalk_flat`: a sheaf of modules is flat if and only
  if every stalk is flat over the stalk of the structure sheaf.

## References

* [Stacks Project, Tag 05ND](https://stacks.math.columbia.edu/tag/05ND)
* [Stacks Project, Tag 05NE](https://stacks.math.columbia.edu/tag/05NE)
-/

@[expose] public section
noncomputable section

open CategoryTheory TopCat TopologicalSpace
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.SheafOfModules

noncomputable local instance (X : TopCat.{u}) :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite _ _

noncomputable local instance (X : TopCat.{u}) :
    (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _

/-- A sheaf of modules `F` is flat if and only if `- ⊗ F` preserves monomorphisms. -/
theorem sheafTensorRight_exact_iff_preservesMonomorphisms
    {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (F : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} O)) :
    IsFlat F ↔
      ((DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj F).PreservesMonomorphisms := by
  change exactFunctor _ _ ((DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj F) ↔ _
  rw [exactFunctor_iff]
  constructor
  · rintro ⟨_, _⟩
    infer_instance
  · intro
    let T := (DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj F
    let : T.PreservesZeroMorphisms :=
      DCAG.SheafOfModules.FlatSheafification.sheafTensorRight_preservesZeroMorphisms _ O F
    let : PreservesFiniteColimits T :=
      DCAG.SheafOfModules.FlatSheafification.sheafTensorRight_preservesFiniteColimits _ O F
    let : PreservesBinaryBiproducts T := preservesBinaryBiproducts_of_preservesBinaryCoproducts T
    let : T.Additive := Functor.additive_of_preservesBinaryBiproducts T
    let : T.PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels T
    exact ⟨Functor.preservesFiniteLimits_of_preservesHomology T, inferInstance⟩

/-- A sheaf of modules is flat if and only if every stalk is flat over the stalk of the structure
sheaf. -/
@[stacks 05NE]
theorem isFlat_iff_stalk_flat {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (F : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} O)) :
    IsFlat F ↔
      ∀ x : X,
        letI : Module (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (X := X) O.obj x)
          (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X) F.val.presheaf x) :=
          inferInstanceAs (Module (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (X := X) O.obj x)
          (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X)
              ((id F.val : _root_.PresheafOfModules.{u}
                (O.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u})).presheaf) x))
        Module.Flat (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (X := X) O.obj x)
          (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X) F.val.presheaf x) := by
  exact (sheafTensorRight_exact_iff_preservesMonomorphisms O F).trans
    (preservesMonomorphisms_sheafTensor_flip_iff (X := ringedSpaceOfSheaf O) F)

end AlgebraicGeometry.SheafOfModules
