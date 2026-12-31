/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniGenericMember.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# The subscheme of the inverse image of an ideal sheaf

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.isPullback_subschemeι_comap`: the closed subscheme of `I
  · 𝒪_X` is the fibre product of `X` and the closed subscheme of `I`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- The closed subscheme of the inverse image of an ideal sheaf `I` along `f : X ⟶ Y` is the fibre
product of `X` and the closed subscheme of `I` over `Y`. -/
theorem isPullback_subschemeι_comap {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y) :
    IsPullback (I.comap f).subschemeι
      (subschemeMap _ _ f (I.le_map_comap f)) f I.subschemeι :=
  IsPullback.of_iso_pullback ⟨(subschemeMap_subschemeι _ _ f (I.le_map_comap f)).symm⟩
    (I.comapIso f) (comapIso_hom_fst I f) (comapIso_hom_snd I f)

end AlgebraicGeometry.Scheme.IdealSheafData
