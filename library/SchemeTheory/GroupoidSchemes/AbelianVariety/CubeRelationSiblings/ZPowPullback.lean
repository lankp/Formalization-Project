/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/AbelianVariety/CubeRelationSiblings/ZPowPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.AbelianVariety.CubeRelation
public import Preliminaries.SheavesOfModules.PicardGroup.Pullback
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.FibreSubgroup

/-!
# The class of `[n]^*L` from the cube relation alone

The closed form of the class of `[n]^*L` in `Pic(A)`
(`DCAG.Groupoids.zpowIdPicardClass_eq`, the Picard-group form of
[Stacks, Tag 0BFF](https://stacks.math.columbia.edu/tag/0BFF)) is proved in
`StacksFrontier/AlgebraicGeometry/GroupScheme/AbelianVariety/ZPowPullback.lean` from
`HasTheoremOfTheCube A`, which it uses only through the cube relation of
[Stacks, Tag 0BFE](https://stacks.math.columbia.edu/tag/0BFE)
(`DCAG.Groupoids.pullbackPicardClass_cubeRelation`). This file states that relation as the
property `DCAG.Groupoids.HasCubeRelation A` — the cube class `D_L(f, g, t)` of
`library/SchemeTheory/GroupoidSchemes/AbelianTorsion/Cube/FibreSubgroup.lean` vanishes for
every invertible `L` and every triple `f, g, t` — and derives the closed form from it.
`HasCubeRelation A` follows from `HasTheoremOfTheCube A`
(`DCAG.Groupoids.hasCubeRelation_of_hasTheoremOfTheCube`) and is proved for every abelian variety
over an algebraically closed field in `Cube/`.

## Main definitions

* `DCAG.Groupoids.HasCubeRelation`: the cube relation, for every invertible module on `A`.

## Implementation notes

The recursion is derived once from the cube relation (`zpowIdPicardClass_rec_of_hasCubeRelation`);
the rest of the argument — the case `n = 2`, the three-term step and the two-sided induction — is
`DCAG.Groupoids.zpowIdPicardClass_eq_of_rec`, which takes the recursion as its input and so
contains no reference to the cube at all.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open DCAG.SheafOfModules (picardClass pullbackPicardClass)
open scoped CategoryTheory.MonObj

universe u

namespace DCAG.Groupoids

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-- **The cube relation of [Stacks, Tag 0BFE] for every invertible module on `A`**: the cube class
`D_L(f, g, t)` vanishes in `Pic(B)` for every invertible `L`, every `B` over `k` and every
`f, g, t : B ⟶ A`. -/
def HasCubeRelation : Prop :=
  ∀ (L : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (hL : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf L)
    (B : Over (Spec (.of k))) (f g t : B ⟶ A), cubeClass L hL f g t = 0

variable {A}

/-- The cube relation as an equation between the classes of the two sides. -/
theorem pullbackPicardClass_cubeRelation_of_hasCubeRelation (hcr : HasCubeRelation A)
    (L : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (hL : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf L)
    {B : Over (Spec (.of k))} (a b c : B ⟶ A) :
    pullbackPicardClass (a * b * c).left L hL + pullbackPicardClass a.left L hL +
          pullbackPicardClass b.left L hL + pullbackPicardClass c.left L hL =
      pullbackPicardClass (a * b).left L hL + pullbackPicardClass (a * c).left L hL +
        pullbackPicardClass (b * c).left L hL := by
  have h := hcr L hL B a b c
  rw [cubeClass_def] at h
  rw [← sub_eq_zero, ← h]
  abel

end DCAG.Groupoids

end
