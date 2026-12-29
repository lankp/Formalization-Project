/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MonoidalStrictColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Monoidal
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor

/-!
# The strict tensor product of sheaves of modules is bilinear and commutes with colimits

`Preliminaries.ModulesOnSites.Sheaf.MonoidalStrict` puts on `Mod(𝒪)` the monoidal
structure whose tensor product *is* the tensor product sheaf of [Stacks, Tag 01CA], the one the
duality statements of [Stacks, Tag 0FNY] and [Stacks, Tag 0FNZ] are stated for. That structure
is built by conjugating the localized one, so nothing is known about its interaction with sums
of morphisms or with colimits, and consequently Mathlib's monoidal structure on complexes
cannot be formed over it.

This file supplies exactly what is missing, by comparing it with
`SheafOfModules.monoidalCategorySheafTensor`, the *other* monoidal structure on `Mod(𝒪)` with
the same tensor product, for which bilinearity and the preservation of colimits are known. The
comparison is made at the level of the whiskerings: both are the sheafification of the
presheaf-level whiskering, so the two structures have the same curried tensor product, and
every property not involving the associator or the unitors transfers.

## Main results

* `DCAG.SheafOfModules.Strict.whiskerLeft_eq_sheafTensor` and
  `DCAG.SheafOfModules.Strict.whiskerRight_eq_sheafTensor`: the whiskerings of the strict
  structure are the maps of the sheaf tensor bifunctor.

## Implementation notes

**The canonical strict structure.** The strict structure is stated for
`DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪` and the sheaf tensor product
for `DCAG.SheafOfModules.Tensor.ringSheaf R`. The two are the same sheaf of rings by `rfl`,
so the statements below use `monoidalCategory R.obj (isSheaf_ringSheaf R)` directly.

**Why the whiskerings suffice.** `CategoryTheory.GradedObject.HasGoodTensor₁₂Tensor`,
`HasGoodTensorTensor₂₃` and `HasTensor₄ObjExt` are, unfolded, assertions that a single functor
`- ⊗ Z` or `Z ⊗ -` preserves certain coproducts, and the diagrams of those coproducts involve
the tensor product only on objects, where the two structures agree definitionally. So each of
them follows from the corresponding natural isomorphism of functors, which is the identity on
objects and is natural exactly because the whiskerings agree.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 0FNZ](https://stacks.math.columbia.edu/tag/0FNZ)
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory GradedObject

noncomputable section

universe v u

namespace DCAG.SheafOfModules.Strict

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  (R : Sheaf J CommRingCat.{max u v})

/-- Sheaves of `𝒪`-modules, for the `DCAG.SheafOfModules.Tensor.ringSheaf` spelling of the
structure sheaf. -/
abbrev Mod := SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R)

omit [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}] in
/-- The structure presheaf of rings of a sheaf of commutative rings is a sheaf, in the spelling
the strict monoidal structure takes its sheaf condition in. -/
theorem isSheaf_ringSheaf : Presheaf.IsSheaf J
    (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf R.obj) :=
  (DCAG.SheafOfModules.Tensor.ringSheaf R).property

/-- Left whiskering in the strict structure is the map of the sheaf tensor bifunctor: both are
the sheafification of the presheaf-level whiskering. -/
theorem whiskerLeft_eq_sheafTensor (D : Mod R) {A B : Mod R} (g : A ⟶ B) :
    MonoidalCategoryStruct.whiskerLeft
        (self := (monoidalCategory R.obj (isSheaf_ringSheaf R)).toMonoidalCategoryStruct) D g =
      ((DCAG.SheafOfModules.Tensor.sheafTensor R).obj D).map g :=
  (congrArg
      (fun φ => (tensorObjIso R.obj (isSheaf_ringSheaf R) D A).inv ≫ φ ≫
        (tensorObjIso R.obj (isSheaf_ringSheaf R) D B).hom)
      (@MonoidalCategory.id_tensorHom _ _
        (DCAG.SheafOfModules.monoidalCategory R.obj (isSheaf_ringSheaf R)) D _ _ g).symm).trans
    ((tensorHom_eq_sheafifyMap R.obj (isSheaf_ringSheaf R) (𝟙 D) g).trans
      (DCAG.SheafOfModules.Tensor.sheafTensor_obj_map R D g).symm)

/-- Right whiskering in the strict structure is the map of the sheaf tensor bifunctor. -/
theorem whiskerRight_eq_sheafTensor {A B : Mod R} (g : A ⟶ B) (D : Mod R) :
    MonoidalCategoryStruct.whiskerRight
        (self := (monoidalCategory R.obj (isSheaf_ringSheaf R)).toMonoidalCategoryStruct) g D =
      ((DCAG.SheafOfModules.Tensor.sheafTensor R).map g).app D :=
  (congrArg
      (fun φ => (tensorObjIso R.obj (isSheaf_ringSheaf R) A D).inv ≫ φ ≫
        (tensorObjIso R.obj (isSheaf_ringSheaf R) B D).hom)
      (@MonoidalCategory.tensorHom_id _ _
        (DCAG.SheafOfModules.monoidalCategory R.obj (isSheaf_ringSheaf R)) _ _ g D).symm).trans
    ((tensorHom_eq_sheafifyMap R.obj (isSheaf_ringSheaf R) g (𝟙 D)).trans
      (DCAG.SheafOfModules.Tensor.sheafTensor_map_app R g D).symm)

end DCAG.SheafOfModules.Strict

end

end
