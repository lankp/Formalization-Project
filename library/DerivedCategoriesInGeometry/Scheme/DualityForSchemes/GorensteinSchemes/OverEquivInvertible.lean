/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinSchemes/OverEquivInvertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedSheafHomSliceModel
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalMonoidalStructure
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafOverSlice
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRlimTensorLimit
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorTransportEquivalence
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs

/-!
# Invertibility on the slice site over an open and on the open subscheme

Let `U` be an open of a scheme `X`.  The sheaves of modules over the structure sheaf of the slice
site `Opens(X)/U` are equivalent to those on the open subscheme `U`, by an equivalence `e` that is a
restriction along a functor of sites.  Hence `e` commutes with tensor products and carries the
structure sheaf to the structure sheaf, and an object `K` of `D(𝒪_X|_{X/U})` is invertible if `e K`
is.

## Main definitions

* `DCAG.SheafOfModules.OverEquivTensor.sliceRingSheaf`,
  `DCAG.SheafOfModules.OverEquivTensor.openRingSheaf`: the structure sheaves of `Opens(X)/U` and
  `U`.
* `DCAG.SheafOfModules.OverEquivTensor.overEquivMod`: the equivalence `e`.
* `DCAG.SheafOfModules.OverEquivTensor.overEquivTensorIso`: the isomorphism `e(A ⊗ B) ≅ e A ⊗ e B`.
* `DCAG.SheafOfModules.OverEquivTensor.overEquivUnitIso`: the isomorphism of structure sheaves, and
  `DCAG.SheafOfModules.OverEquivTensor.overEquivDerivedUnitIso` in the derived categories.

## Main results

* `DCAG.SheafOfModules.OverEquivTensor.overEquivTensorIso_naturality_left`,
  `DCAG.SheafOfModules.OverEquivTensor.overEquivTensorIso_naturality_right`: naturality in each
  variable.
* `DCAG.SheafOfModules.OverEquivTensor.isInvertible_of_isInvertible_overEquiv`: `K` is invertible if
  `e K` is.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TopologicalSpace
open CochainComplex.KFlatBifunctor
open DCAG.SheafOfModules.Tensor (sheafTensor ringSheaf)
open DCAG.SheafOfModules.TensorPower

universe d u

namespace DCAG.SheafOfModules.OverEquivTensor

variable (X : Scheme.{u}) (U : X.Opens)

/-! ### The two structure sheaves -/

/-- The structure sheaf of the slice site `Opens(X)/U`, as a sheaf of commutative rings. -/
abbrev sliceRingSheaf : Sheaf ((Opens.grothendieckTopology (X : TopCat)).over U) CommRingCat.{u} :=
  X.sheaf.over U

/-- The structure sheaf of the open subscheme `U`, as a sheaf of commutative rings. -/
abbrev openRingSheaf : Sheaf (Opens.grothendieckTopology ↥U) CommRingCat.{u} :=
  U.toScheme.sheaf

/-! ### The equivalence of the categories of modules -/

/-- The equivalence between the sheaves of modules on the slice site `Opens(X)/U` and those on the
open subscheme `U`. -/
abbrev overEquivMod : DCAG.SheafOfModules.DerivedMonoidal.Mod (sliceRingSheaf X U) ≌
    DCAG.SheafOfModules.DerivedMonoidal.Mod (openRingSheaf X U) :=
  Scheme.Modules.overEquiv U

/-- The equivalence `overEquivMod` is additive. -/
instance overEquivMod_functor_additive :
    @Functor.Additive _ _ _ _ Abelian.toPreadditive Abelian.toPreadditive
      (overEquivMod X U).functor :=
  DCAG.SheafOfModules.overEquivFunctorAdditive U

/-- The inverse of `overEquivMod` is additive. -/
instance overEquivMod_inverse_additive :
    @Functor.Additive _ _ _ _ Abelian.toPreadditive Abelian.toPreadditive
      (overEquivMod X U).inverse :=
  inferInstanceAs (Functor.Additive (Scheme.Modules.overEquiv U).inverse)

/-! ### Tensor products of sheaves of modules -/

/-- **The isomorphism `e(A ⊗ B) ≅ e A ⊗ e B`** for the equivalence `e` between the sheaves of
modules on the slice site `Opens(X)/U` and on the open subscheme `U`; see [Stacks, Tag 01CU]. -/
def overEquivTensorIso
    (A B : _root_.SheafOfModules.{u} (ringSheaf.{u, u, u} (sliceRingSheaf X U))) :
    (overEquivMod X U).functor.obj
        (((sheafTensor.{u, u, u, u, u} (sliceRingSheaf X U)).obj A).obj B) ≅
      ((sheafTensor.{u, u, u, u, u} (openRingSheaf X U)).obj
          ((overEquivMod X U).functor.obj A)).obj
        ((overEquivMod X U).functor.obj B) :=
  whiskerTensorSheafIso (J' := Opens.grothendieckTopology ↥U)
    (sliceRingSheaf X U).obj (ringSheaf.{u, u, u} (sliceRingSheaf X U)).property
    U.overEquivalence.inverse A B

/-- The isomorphism `e(A ⊗ B) ≅ e A ⊗ e B` is natural in both variables. -/
private theorem overEquivTensorIso_naturality
    {A A' B B' : _root_.SheafOfModules.{u} (ringSheaf.{u, u, u} (sliceRingSheaf X U))}
    (f : A ⟶ A') (g : B ⟶ B') :
    (overEquivMod X U).functor.map
          (((sheafTensor.{u, u, u, u, u} (sliceRingSheaf X U)).map f).app B ≫
            ((sheafTensor.{u, u, u, u, u} (sliceRingSheaf X U)).obj A').map g) ≫
        (overEquivTensorIso X U A' B').hom =
      (overEquivTensorIso X U A B).hom ≫
        ((sheafTensor.{u, u, u, u, u} (openRingSheaf X U)).map
          ((overEquivMod X U).functor.map f)).app ((overEquivMod X U).functor.obj B) ≫
        ((sheafTensor.{u, u, u, u, u} (openRingSheaf X U)).obj
          ((overEquivMod X U).functor.obj A')).map ((overEquivMod X U).functor.map g) :=
  whiskerTensorSheafIso_naturality (J' := Opens.grothendieckTopology ↥U)
    (sliceRingSheaf X U).obj (ringSheaf.{u, u, u} (sliceRingSheaf X U)).property
    U.overEquivalence.inverse f g

/-- The isomorphism `e(A ⊗ B) ≅ e A ⊗ e B` is natural in the first variable. -/
theorem overEquivTensorIso_naturality_left
    {A A' : _root_.SheafOfModules.{u} (ringSheaf.{u, u, u} (sliceRingSheaf X U))} (f : A ⟶ A')
    (B : _root_.SheafOfModules.{u} (ringSheaf.{u, u, u} (sliceRingSheaf X U))) :
    (overEquivMod X U).functor.map
          (((sheafTensor.{u, u, u, u, u} (sliceRingSheaf X U)).map f).app B) ≫
        (overEquivTensorIso X U A' B).hom =
      (overEquivTensorIso X U A B).hom ≫
        ((sheafTensor.{u, u, u, u, u} (openRingSheaf X U)).map
          ((overEquivMod X U).functor.map f)).app
            ((overEquivMod X U).functor.obj B) := by
  simpa only [CategoryTheory.Functor.map_id, Category.comp_id] using
    overEquivTensorIso_naturality X U f (𝟙 B)

/-- The isomorphism `e(A ⊗ B) ≅ e A ⊗ e B` is natural in the second variable. -/
theorem overEquivTensorIso_naturality_right
    (A : _root_.SheafOfModules.{u} (ringSheaf.{u, u, u} (sliceRingSheaf X U)))
    {B B' : _root_.SheafOfModules.{u} (ringSheaf.{u, u, u} (sliceRingSheaf X U))} (g : B ⟶ B') :
    (overEquivMod X U).functor.map
          (((sheafTensor.{u, u, u, u, u} (sliceRingSheaf X U)).obj A).map g) ≫
        (overEquivTensorIso X U A B').hom =
      (overEquivTensorIso X U A B).hom ≫
        ((sheafTensor.{u, u, u, u, u} (openRingSheaf X U)).obj
          ((overEquivMod X U).functor.obj A)).map
            ((overEquivMod X U).functor.map g) := by
  simpa only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] using
    overEquivTensorIso_naturality X U (𝟙 A) g

/-- The equivalence `overEquivMod` carries the structure sheaf of the slice site to the structure
sheaf of `U`. -/
def overEquivUnitIso :
    (overEquivMod X U).functor.obj
        (_root_.SheafOfModules.unit (ringSheaf.{u, u, u} (sliceRingSheaf X U))) ≅
      _root_.SheafOfModules.unit (ringSheaf.{u, u, u} (openRingSheaf X U)) :=
  whiskerUnitIso (J' := Opens.grothendieckTopology ↥U)
    (sliceRingSheaf X U).obj (ringSheaf.{u, u, u} (sliceRingSheaf X U)).property
    U.overEquivalence.inverse

/-! ### Derived categories and invertibility -/

section Derived

variable
  [HasDerivedCategory.{d} (DCAG.SheafOfModules.DerivedMonoidal.Mod (sliceRingSheaf X U))]
  [HasDerivedCategory.{d} (DCAG.SheafOfModules.DerivedMonoidal.Mod (openRingSheaf X U))]

/-- The equivalence `overEquivMod` on derived categories carries the structure sheaf of the slice
site in degree zero to the structure sheaf of `U` in degree zero. -/
def overEquivDerivedUnitIso :
    (overEquivMod X U).functor.mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor
            (DCAG.SheafOfModules.DerivedMonoidal.Mod (sliceRingSheaf X U)) 0).obj
          (_root_.SheafOfModules.unit (ringSheaf.{u, u, u} (sliceRingSheaf X U)))) ≅
      (DerivedCategory.singleFunctor
          (DCAG.SheafOfModules.DerivedMonoidal.Mod (openRingSheaf X U)) 0).obj
        (_root_.SheafOfModules.unit (ringSheaf.{u, u, u} (openRingSheaf X U))) :=
  (((overEquivMod X U).functor).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor
      (DCAG.SheafOfModules.DerivedMonoidal.Mod (openRingSheaf X U)) 0).mapIso
        (overEquivUnitIso X U)

/-- **An object `K` of `D(𝒪_X|_{X/U})` is invertible if its image in `D(𝒪_U)` is**, for monoidal
structures whose tensor products are isomorphic to the derived tensor bifunctors and whose units
correspond. -/
theorem isInvertible_of_isInvertible_overEquiv_obj
    (mS : MonoidalCategory (DerivedCategory
      (DCAG.SheafOfModules.DerivedMonoidal.Mod (sliceRingSheaf X U))))
    (mU : MonoidalCategory (DerivedCategory
      (DCAG.SheafOfModules.DerivedMonoidal.Mod (openRingSheaf X U))))
    (bS : letI := mS; BraidedCategory (DerivedCategory
      (DCAG.SheafOfModules.DerivedMonoidal.Mod (sliceRingSheaf X U))))
    (cmpS : letI := mS; ∀ A B : DerivedCategory
        (DCAG.SheafOfModules.DerivedMonoidal.Mod (sliceRingSheaf X U)),
      A ⊗ B ≅ ((derivedBifunctor (sheafTensor.{u, u, u, u, u} (sliceRingSheaf X U))).obj A).obj B)
    (cmpU : letI := mU; ∀ A B : DerivedCategory
        (DCAG.SheafOfModules.DerivedMonoidal.Mod (openRingSheaf X U)),
      A ⊗ B ≅ ((derivedBifunctor (sheafTensor.{u, u, u, u, u} (openRingSheaf X U))).obj A).obj B)
    (unitε : letI := mS; letI := mU;
      (overEquivMod X U).functor.mapDerivedCategory.obj
          (𝟙_ (DerivedCategory (DCAG.SheafOfModules.DerivedMonoidal.Mod
            (sliceRingSheaf X U)))) ≅
        𝟙_ (DerivedCategory (DCAG.SheafOfModules.DerivedMonoidal.Mod (openRingSheaf X U))))
    (K : DerivedCategory (DCAG.SheafOfModules.DerivedMonoidal.Mod (sliceRingSheaf X U)))
    (hK : letI := mU; MonoidalCategory.IsInvertible
      ((overEquivMod X U).functor.mapDerivedCategory.obj K)) :
    letI := mS; MonoidalCategory.IsInvertible K :=
  isInvertible_of_isInvertible_mapDerivedCategory
    (sheafTensor.{u, u, u, u, u} (sliceRingSheaf X U))
    (sheafTensor.{u, u, u, u, u} (openRingSheaf X U)) (overEquivMod X U)
    (overEquivTensorIso X U)
    (fun f B ↦ overEquivTensorIso_naturality_left X U f B)
    (fun A {_ _} g ↦ overEquivTensorIso_naturality_right X U A g)
    mS mU bS cmpS cmpU unitε K hK

/-- **An object `K` of `D(𝒪_X|_{X/U})` is invertible if its image in `D(𝒪_U)` is**, for the monoidal
structures `DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal` of the derived tensor products. -/
theorem isInvertible_of_isInvertible_overEquiv
    (K : DerivedCategory (DCAG.SheafOfModules.DerivedMonoidal.Mod (sliceRingSheaf X U)))
    (hK : letI := DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal (openRingSheaf X U)
      MonoidalCategory.IsInvertible
        ((overEquivMod X U).functor.mapDerivedCategory.obj K)) :
    letI := DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal (sliceRingSheaf X U)
    MonoidalCategory.IsInvertible K :=
  isInvertible_of_isInvertible_overEquiv_obj X U
    (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal (sliceRingSheaf X U))
    (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal (openRingSheaf X U))
    (DCAG.SheafOfModules.DerivedMonoidal.derivedSymmetric
      (sliceRingSheaf X U)).toBraidedCategory
    (fun A B ↦ ((DCAG.SheafOfModules.DerivedMonoidal.derivedTensorBifunctorIso
      (sliceRingSheaf X U)).app A).app B)
    (fun A B ↦ ((DCAG.SheafOfModules.DerivedMonoidal.derivedTensorBifunctorIso
      (openRingSheaf X U)).app A).app B)
    ((overEquivMod X U).functor.mapDerivedCategory.mapIso
        (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso (sliceRingSheaf X U)) ≪≫
      overEquivDerivedUnitIso X U ≪≫
        (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso (openRingSheaf X U)).symm)
    K hK

end Derived

end DCAG.SheafOfModules.OverEquivTensor

end
