/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleRingedToposHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.BaseRingedSite
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedSite
public import SchemeTheory.Descent.SmallAffineRingedTopos
public import SchemeTheory.EtaleCohomology.SmallEtaleRingedSite

/-!
# The structure map of the morphism of ringed sites `S_étale ⟶ S_Zar`

For a scheme `S`, the inclusion of the small Zariski site into the small étale site gives a morphism
of sites `ε : S_étale ⟶ S_Zar`. This file gives its comparison of the structure sheaves of
commutative rings, which over an open `U` identifies `Γ(S, U)` with the global functions on `U`.

## Main definitions

* `AlgebraicGeometry.SmallEtale.commRingStructureMap`: the comparison `𝒪_S ⟶ ε_* 𝒪`.

## Main results

* `AlgebraicGeometry.SmallEtale.ringedTopos_O` and
  `AlgebraicGeometry.SmallEtale.ringedTopos_ringSheaf`: the structure sheaf of the ringed topos of
  the small étale site, as a sheaf of commutative rings and as a sheaf of rings.

## References

* [Stacks Project, Tag 070R](https://stacks.math.columbia.edu/tag/070R)
* [Stacks Project, Tag 070S](https://stacks.math.columbia.edu/tag/070S)
* [Stacks Project, Tag 03FH](https://stacks.math.columbia.edu/tag/03FH)
* [Stacks Project, Tag 08H7](https://stacks.math.columbia.edu/tag/08H7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The structure sheaf of the ringed topos of the small étale site of `S` is the sheaf of
commutative rings `commRingStructureSheaf`. -/
@[simp]
theorem ringedTopos_O :
    (ringedTopos B S hS).O = commRingStructureSheaf B S hS := rfl

/-- The underlying sheaf of rings of the structure sheaf of the ringed topos of the small étale
site is `structureSheaf`. -/
theorem ringedTopos_ringSheaf :
    (DCAG.SheafOfModules.Tensor.ringSheaf (ringedTopos B S hS).O) = structureSheaf B S hS := rfl

/-- The comparison `𝒪_S ⟶ ε_* 𝒪` of sheaves of commutative rings, for the inclusion of the small
Zariski site of `S` into the small étale site: over an open `U` it is the identification of
`Γ(S, U)` with the global functions on the open subscheme `U`. -/
noncomputable def commRingStructureMap :
    S.zariskiRingedTopos.O ⟶
      ((opensToSmallEtale B S hS).sheafPushforwardContinuous CommRingCat.{u}
        (Opens.grothendieckTopology ↥S) (topology B S hS)).obj (ringedTopos B S hS).O where
  hom :=
    { app := fun U ↦ (Scheme.Opens.topIso U.unop).inv
      naturality := fun _ _ h ↦
        (Scheme.Opens.topIso_inv_appTop (X := S) (leOfHom h.unop)).symm }

/-- Over an open `U`, `commRingStructureMap` is the inverse of `Scheme.Opens.topIso U`. -/
@[simp]
theorem commRingStructureMap_hom_app (U : (S.Opens)ᵒᵖ) :
    (commRingStructureMap B S hS).hom.app U = (Scheme.Opens.topIso U.unop).inv := rfl

end AlgebraicGeometry.SmallEtale

end
