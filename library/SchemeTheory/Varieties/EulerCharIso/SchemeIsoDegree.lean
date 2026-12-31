/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EulerCharIso/SchemeIsoDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.StructureSheaf
public import SchemeTheory.Varieties.EulerCharIso.Basic
public import SchemeTheory.Varieties.EulerCharIso.SchemeIso
public import Preliminaries.Tags.StacksAttribute

/-!
# The direct image of the structure sheaf under an isomorphism of schemes

For an isomorphism `f : X ⟶ Y` of schemes, `f_* 𝒪_X` is `𝒪_Y`.

## Main definitions

* `AlgebraicGeometry.pushforwardUnitIso`: the direct image of the structure sheaf along an
  isomorphism of schemes is the structure sheaf of the target.

## Implementation notes

The canonical map is Mathlib's `SheafOfModules.unitToPushforwardObjUnit`. By
`AlgebraicGeometry.Scheme.Hom.isIso_c_iff_isIso_unitToPushforwardObjUnit` it is invertible exactly
when the comparison `f.c` of sheaves of rings is.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **The direct image of the structure sheaf along an isomorphism of schemes is the structure
sheaf.** -/
def pushforwardUnitIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf) ≅
      SheafOfModules.unit Y.ringCatSheaf :=
  have : IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) :=
    (AlgebraicGeometry.Scheme.Hom.isIso_c_iff_isIso_unitToPushforwardObjUnit f).1
      ((AlgebraicGeometry.Scheme.Hom.isIso_c_iff_isIso_app f).2 fun _ =>
        inferInstance)
  (asIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)).symm

end AlgebraicGeometry

end
