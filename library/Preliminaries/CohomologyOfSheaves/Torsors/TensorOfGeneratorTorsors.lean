/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Torsors/TensorOfGeneratorTorsors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import Preliminaries.CohomologyOfSheaves.Torsors.GeneratorsOfARankOneModule

/-!
# The tensor product of two generator torsors

If `s` trivializes `L` over an open `U` and `t` trivializes `N` over `U`, then the section
`s ⊗ t` of `L ⊗ N` over `U` trivializes `L ⊗ N`.  This pairing of trivializing sections is
natural in `U` and equivariant for the action of units in each variable, so it is a pairing of
the generator torsors of `L` and `N` into the generator torsor of `L ⊗ N`.  Since the class of
a torsor carrying such a pairing is the sum of the classes of the two factors, this is what
makes the classification of invertible modules by first cohomology additive.

## Main results

* `DCAG.Cohomology.Generators.toTensorSheafSection_restrict`,
  `DCAG.Cohomology.Generators.toTensorSheafSection_smul_left` and
  `DCAG.Cohomology.Generators.toTensorSheafSection_smul_right`: the comparison map from the
  presheaf tensor product commutes with restriction and is bilinear on pure tensors.

## Implementation notes

The trivializing section is *defined* to be the image of the pure tensor `s ⊗ₜ t` under the
comparison map `toTensorSheafSection` into the tensor product sheaf, so the three laws of the
pairing are the three lemmas above.  What has to be proved is that it trivializes, and this is
done by identifying it with the image of `1` under an isomorphism `𝒪_U ≅ (L ⊗ N)|_U`.  That
isomorphism is assembled from the two trivializations of `L` and `N` over `U`, the left unit
constraint of the tensor product, and `AlgebraicGeometry.tensorRestrictionIso`, which says that
the tensor product commutes with restriction to an open.  Reading the composite on `1` uses
`AlgebraicGeometry.tensorRestrictionIso_inv_val_app_toSheafify` and
`DCAG.Cohomology.Generators.tensorRestrictionPresheafHom_app_self` for the last factor and
`DCAG.Cohomology.Generators.tensorPresheafLeftUnitor_toSheafify_tmul` for the first.  The
sheafification units involved are those of the sealed sheafification
`DCAG.SheafOfModules.Tensor.sheafification` that the tensor product sheaf is built from.

## References

* [Stacks Project, Tag 09NU](https://stacks.math.columbia.edu/tag/09NU)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
* [Stacks Project, Tag 01CE](https://stacks.math.columbia.edu/tag/01CE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TensorProduct TopologicalSpace

universe u

namespace DCAG.Cohomology.Generators

section Tensor

variable (X : RingedSpace.{u, u})
  (L N : SheafOfModules.{u} (structureSheafRing X))

/-- The comparison map into the tensor product sheaf is linear in the first factor of a pure
tensor. -/
theorem toTensorSheafSection_smul_left (U : Opens X.carrier) (r : X.presheaf.obj (op U))
    (s : L.val.obj (op U)) (t : N.val.obj (op U)) :
    DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X L N (op U)
        ((r • s) ⊗ₜ[X.presheaf.obj (op U)] t) =
      @SMul.smul ((DCAG.SheafOfModules.Tensor.ringSheaf ⟨X.presheaf, X.IsSheaf⟩).obj.obj (op U))
          _ _ r
        (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X L N (op U)
          (s ⊗ₜ t)) := by
  rw [← TensorProduct.smul_tmul']
  exact (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
    ⟨X.presheaf, X.IsSheaf⟩).unit.app
      (PresheafOfModules.tensorObj (O := X.presheaf) L.val N.val)).app (op U)).hom.map_smul r
      (s ⊗ₜ[X.presheaf.obj (op U)] t)

/-- The comparison map into the tensor product sheaf is linear in the second factor of a pure
tensor. -/
theorem toTensorSheafSection_smul_right (U : Opens X.carrier) (r : X.presheaf.obj (op U))
    (s : L.val.obj (op U)) (t : N.val.obj (op U)) :
    DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X L N (op U)
        (s ⊗ₜ[X.presheaf.obj (op U)] (r • t)) =
      @SMul.smul ((DCAG.SheafOfModules.Tensor.ringSheaf ⟨X.presheaf, X.IsSheaf⟩).obj.obj (op U))
          _ _ r
        (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X L N (op U)
          (s ⊗ₜ t)) := by
  rw [TensorProduct.tmul_smul]
  exact (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
    ⟨X.presheaf, X.IsSheaf⟩).unit.app
      (PresheafOfModules.tensorObj (O := X.presheaf) L.val N.val)).app (op U)).hom.map_smul r
      (s ⊗ₜ[X.presheaf.obj (op U)] t)

end Tensor

end DCAG.Cohomology.Generators

end
