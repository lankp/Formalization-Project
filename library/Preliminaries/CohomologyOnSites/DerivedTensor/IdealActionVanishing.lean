/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/IdealActionVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.Interface
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Preliminaries.CohomologyOnSites.DerivedTensor.TensorSymmetry
import Preliminaries.Tags.StacksAttribute

/-!
# Tensoring a module killed by a sheaf of ideals with the inclusion of that ideal

Let `(C, O)` be a ringed site, `I ⊆ O` a sheaf of ideals and `G` a sheaf of `O`-modules killed
by `I`. Then the map

`I[0] ⊗^L_O G[0] ⟶ O[0] ⊗^L_O G[0]`

induced in the first variable by the inclusion `I ⟶ O` is zero. Consequently `G[0]` is a retract
of `(O/I)[0] ⊗^L_O G[0]`.

## Main definitions

* `DCAG.SheafOfModules.unitSheafTensorNatIso`: `O ⊗_O - ≅ id`, the left unit law for the tensor
  product of sheaves of modules.

## Implementation notes

No K-flatness of `I[0]` is needed, and neither is any computation of `H⁰`. The canonical map
`toTensor` from the derived to the ordinary total tensor product is natural in both variables
with no flatness hypothesis, so the square comparing `I[0] ⊗^L_O G[0] ⟶ O[0] ⊗^L_O G[0]` with
`Tot(I[0] ⊗_O G[0]) ⟶ Tot(O[0] ⊗_O G[0])` commutes. Its right-hand vertical map is an
isomorphism because `O[0]` is K-flat (`DCAG.SheafOfModules.isKFlat_single_unit`), which is what
`toTensor_eq_comparisonLeft` asks for, so the derived map vanishes as soon as the ordinary one
does. The ordinary one is a map of total complexes whose only possibly nonzero component is the
`(0, 0)` summand in degree zero, where it is the ordinary tensor product of the given map with
`G`.

The hypothesis "`G` is killed by `I`" is therefore used only through the vanishing of the
ordinary map `I ⊗_O G ⟶ O ⊗_O G`, which is the multiplication `a ⊗ g ↦ a · g` read through the
unit isomorphism `O ⊗_O G ≅ G`; that is the form in which the hypothesis is stated.

The retract comes from the distinguished triangle of the short exact sequence
`0 → I → O → O/I → 0` tensored with `G[0]`: a distinguished triangle whose first map is zero
has a split monomorphism as its second map, by the exactness of the contravariant Hom functor
on a distinguished triangle applied to the identity of the middle vertex. The quotient `O/I` is
taken as the cokernel of the inclusion, so the sequence is `ShortComplex.cokernelSequence`. The
left unit law `O ⊗_O - ≅ id`, which identifies the source of that split monomorphism with
`G[0]`, is the right unit law `DCAG.SheafOfModules.sheafTensorUnitNatIso` composed with the
symmetry `DCAG.SheafOfModules.Tensor.sheafTensorBraiding`; it is stated with the sections
universe `max u v`, where the monoidal structure the right unit law reads off is available.

## References

* [Stacks Project, Tag 0942](https://stacks.math.columbia.edu/tag/0942)
* [Stacks Project, Tag 0FPH](https://stacks.math.columbia.edu/tag/0FPH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w d

namespace DCAG.SheafOfModules

open AlgebraicGeometry.RingedSite

variable {X : RingedSite.{u, v, w}}
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (Modules.{u, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O)
      (ComplexShape.up ℤ)]

section LeftUnit

variable {Y : RingedSite.{u, v, max u v}}
  [HasSheafify Y.J AddCommGrpCat.{max u v}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, max u v, max u v, max u v} Y.O).Additive]
  [∀ M,
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, max u v, max u v, max u v} Y.O).obj
      M).Additive]
  [∀ (K L : CochainComplex (Modules.{u, v, max u v} Y) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, max u v, max u v, max u v} Y.O)
      (ComplexShape.up ℤ)]

/-- **The structure sheaf is a left unit for `⊗_O`:** `O ⊗_O F ≅ F`, naturally in the sheaf of
modules `F`. It is the right unit law read through the symmetry of the tensor product. -/
def unitSheafTensorNatIso :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, max u v, max u v, max u v} Y.O).obj
        (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ≅
      𝟭 (Modules.{u, v, max u v} Y) :=
  (DCAG.SheafOfModules.Tensor.sheafTensorBraiding Y.O).app
      (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ≪≫
    sheafTensorUnitNatIso Y.O

end LeftUnit

end DCAG.SheafOfModules

namespace DCAG.Sites

open AlgebraicGeometry.RingedSite

variable {X : RingedSite.{u, v, max u v}}

/-- Sheaves of commutative rings on `X` remain sheaves after forgetting to sheaves of rings. -/
local instance hasSheafComposeForget₂RingCatIdealAction :
    X.J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v}) :=
  X.hasSheafCompose_forget₂_ringCat

end DCAG.Sites

end
