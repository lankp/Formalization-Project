/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardGroup/Scheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.PicardGroup.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Picard group of a scheme

## Main definitions

* `AlgebraicGeometry.Scheme.ringCatIsSheaf`: the structure sheaf of a scheme, with values in
  `RingCat`, is a sheaf.
* `AlgebraicGeometry.Scheme.picardGroup`: the Picard group `Pic(X)` of a scheme: the abelian group
  of isomorphism classes of invertible `𝒪_X`-modules under tensor product.
* `AlgebraicGeometry.Scheme.picardClass`: the class in `Pic(X)` of an invertible `𝒪_X`-module.

## Main results

* `AlgebraicGeometry.Scheme.picardClass_eq_iff`: two invertible `𝒪_X`-modules have the same class in
  `Pic(X)` exactly when they are isomorphic.
* `AlgebraicGeometry.Scheme.picardClass_eq_zero_iff`: the class of an invertible `𝒪_X`-module in
  `Pic(X)` vanishes exactly when the module is trivial.
* `AlgebraicGeometry.Scheme.picardClass_tensorSheaf`: Addition in `Pic(X)` is the tensor product of
  invertible `𝒪_X`-modules.
* `AlgebraicGeometry.Scheme.subsingleton_picardGroup`: `Pic(X)` is trivial as soon as every
  invertible `𝒪_X`-module is trivial.

## References

* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

/-- The structure sheaf of a scheme, with values in `RingCat`, is a sheaf. -/
noncomputable abbrev ringCatIsSheaf (X : Scheme.{u}) :
    Presheaf.IsSheaf (Opens.grothendieckTopology ↥X)
      (DCAG.ringPresheaf X.presheaf) :=
  Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat) X.IsSheaf

/-- The Picard group `Pic(X)` of a scheme: the abelian group of isomorphism classes of invertible
`𝒪_X`-modules under tensor product. -/
@[sga "4 IX 3.3", sga "4½ Arcata 2.2.3"]
noncomputable abbrev picardGroup (X : Scheme.{u}) :=
  DCAG.SheafOfModules.PicardGroup X.presheaf X.ringCatIsSheaf

/-- The class in `Pic(X)` of an invertible `𝒪_X`-module. -/
noncomputable def picardClass (X : Scheme.{u}) (L : X.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L) : X.picardGroup :=
  DCAG.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf L hL

/-- Two invertible `𝒪_X`-modules have the same class in `Pic(X)` exactly when they are isomorphic.
-/
theorem picardClass_eq_iff (X : Scheme.{u}) (L N : X.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L)
    (hN : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf N) :
    X.picardClass L hL = X.picardClass N hN ↔ Nonempty (L ≅ N) :=
  DCAG.SheafOfModules.picardClass_eq_iff X.presheaf X.ringCatIsSheaf L N hL hN

/-- The class of an invertible `𝒪_X`-module in `Pic(X)` vanishes exactly when the module is trivial.
-/
theorem picardClass_eq_zero_iff (X : Scheme.{u}) (L : X.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L) :
    X.picardClass L hL = 0 ↔ DCAG.SheafOfModules.IsTrivial X.presheaf X.ringCatIsSheaf L :=
  DCAG.SheafOfModules.picardClass_eq_zero_iff X.presheaf X.ringCatIsSheaf L hL

/-- Addition in `Pic(X)` is the tensor product of invertible `𝒪_X`-modules. -/
theorem picardClass_tensorSheaf (X : Scheme.{u}) (L N : X.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L)
    (hN : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf N)
    (hLN : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf
      ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
          (X.ringCatIsSheaf)⟩).obj (L)).obj (N)))) :
    X.picardClass L hL + X.picardClass N hN =
      X.picardClass ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
          (X.ringCatIsSheaf)⟩).obj (L)).obj (N))) hLN :=
  DCAG.SheafOfModules.picardClass_tensorSheaf X.presheaf X.ringCatIsSheaf L N hL hN hLN

/-- `Pic(X)` is trivial as soon as every invertible `𝒪_X`-module is trivial. -/
theorem subsingleton_picardGroup (X : Scheme.{u})
    (h : ∀ L : X.Modules, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L →
      DCAG.SheafOfModules.IsTrivial X.presheaf X.ringCatIsSheaf L) :
    Subsingleton X.picardGroup :=
  DCAG.SheafOfModules.subsingleton_picardGroup X.presheaf X.ringCatIsSheaf h

end AlgebraicGeometry.Scheme

end
