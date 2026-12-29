/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackTensorComparisonBraided.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafBraidingSections
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The comparison of Stacks 01CD is braided

Let `f : X ⟶ Y` be a morphism of ringed spaces. `DCAG.PullbackTensorCoherence` makes `f^*` a
monoidal functor whose tensorator is the comparison `f^*(A ⊗ B) ≅ f^*A ⊗ f^*B` of
[Stacks, Tag 01CD]. This file adds the remaining compatibility: the comparison also commutes
with the symmetry constraint of [Stacks, Tag 01CA], so `f^*` is a *braided* monoidal functor.

That is what makes `f^*` act on sheaves of algebras as a monoidal functor rather than merely as
a functor. `CategoryTheory.Functor.mapMon` turns a lax monoidal functor into a functor on monoid
objects, but the monoidal structure of `CategoryTheory.Mon` needs the braiding, and
`CategoryTheory.Functor.mapMon` is monoidal exactly for a lax *braided* functor. So without the
statement below the comparison of Tag 01CD is an isomorphism of sheaves of modules
`f^*(A ⊗ B) ≅ f^*A ⊗ f^*B` but not one of sheaves of algebras.

The proof is the one the rest of `DCAG.PullbackTensorCoherence` uses: both sides are morphisms
out of a pullback of a tensor product, so `DCAG.PullbackTensorCoherence.pullback_tensor_hom_ext`
reduces the identity to the pullback-unit images of the local pure tensors, where the comparison
is computed by `DCAG.PullbackTensorCoherence.pullbackTensorComparison_pullbackUnit` and the
braiding by `DCAG.SheafOfModules.braiding_tensorSectionsAt` — it exchanges the two factors of
a local pure tensor. No tensorator of a monoidal functor is unfolded anywhere.

## Main definitions

* `DCAG.PullbackTensorCoherence.braidedCategory`: the symmetry constraint of Tag 01CA on
  sheaves of modules on a ringed space, named at the `DCAG.RingedSpace.structureRingSheaf`
  spelling of the ring sheaf so that instance search can find it, as
  `DCAG.PullbackGradedAlgebra.monoidalCategory` does for the monoidal structure.

## Main results

* `DCAG.PullbackTensorCoherence.braiding_tmul`: the symmetry constraint exchanges the two
  factors of a local pure tensor, at the `tmul` spelling of this namespace.
* `DCAG.PullbackTensorCoherence.pullbackTensorComparison_braiding`: **the comparison of
  Stacks 01CD commutes with the symmetry constraint of Tag 01CA.**

## Implementation notes

`braidedCategory` and `symmetricCategory` here are `DCAG.SheafOfModules.Strict.braidedCategory`
and `symmetricCategory` with their two arguments supplied from the ringed space, exactly as
`DCAG.PullbackGradedAlgebra.monoidalCategory` does for the monoidal structure; they are not
new structures, and like that one they are declared local instances rather than global ones,
since a global monoidal instance on sheaves of modules would be found in every statement about
sheaves of modules, including those meaning a different tensor product.

The braided structure is stated for
`DCAG.PullbackTensorCoherence.pullbackComparisonMonoidal` and not for
`DCAG.PullbackGradedAlgebra.pullbackStrictMonoidal`: those are two monoidal structures on the
same functor which are not known to be equal, and the proof here is available only for the
first, because it is the one whose tensorator has a section formula.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD) — pullback commutes with
  the tensor product of sheaves of modules.
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA) — the tensor product of
  sheaves of modules.
-/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace AlgebraicGeometry
open RingedSpaceModuleAdjunction DCAG.RingedSpace PresheafOfModules

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.PullbackTensorCoherence

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

/-- The symmetry constraint of Tag 01CA on sheaves of modules on a ringed space, named at the
`DCAG.RingedSpace.structureRingSheaf` spelling of the ring sheaf, which is the spelling the
ringed-space pullback uses. Every argument is determined by the type, so unlike
`DCAG.SheafOfModules.Strict.braidedCategory` applied by hand this is found by instance
search. -/
@[instance_reducible]
noncomputable def braidedCategory (Z : RingedSpace.{u, u}) :
    BraidedCategory (SheafOfModules.{u} (structureRingSheaf Z)) :=
  DCAG.SheafOfModules.Strict.braidedCategory Z.presheaf
    (structureSheafRing Z).property

attribute [local instance] braidedCategory

/-! ### The symmetry constraint on local pure tensors -/

section Sections

variable (Z : RingedSpace.{u, u}) (A B : SheafOfModules.{u} (structureRingSheaf Z))

/-- **The symmetry constraint of Tag 01CA exchanges the two factors of a local pure tensor**, at
the `DCAG.PullbackTensorCoherence.tmul` spelling of the pure tensor. -/
theorem braiding_tmul (U : (Opens Z.carrier)ᵒᵖ) (a : A.val.obj U) (b : B.val.obj U) :
    (β_ A B).hom.val.app U (tmul Z A B U a b) = tmul Z B A U b a :=
  DCAG.SheafOfModules.braiding_tensorSectionsAt Z.presheaf
    (structureSheafRing Z).property U A B a b

end Sections

/-! ### The comparison of Stacks 01CD commutes with the symmetry constraint -/

section Pullback

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  (A B : SheafOfModules.{u} (structureRingSheaf Y))

/-- **The comparison of Stacks 01CD commutes with the symmetry constraint of Tag 01CA.** Both
sides are morphisms out of the pullback `f^*(A ⊗ B)`, hence determined by their values on the
pullback-unit images of the local pure tensors, where both carry the pullback-unit image of
`a ⊗ b` to the pure tensor of the pullback-unit image of `b` with that of `a`. -/
theorem pullbackTensorComparison_braiding :
    (pullbackFunctor f).map (β_ A B).hom ≫ pullbackTensorComparison f B A =
      pullbackTensorComparison f A B ≫
        (β_ ((pullbackFunctor f).obj A) ((pullbackFunctor f).obj B)).hom :=
  pullback_tensor_hom_ext f fun U a b ↦ by
    rw [SheafOfModules.comp_val_app_apply, SheafOfModules.comp_val_app_apply,
      pullbackUnit_naturality, braiding_tmul, pullbackTensorComparison_pullbackUnit,
      pullbackTensorComparison_pullbackUnit, braiding_tmul]

end Pullback

end DCAG.PullbackTensorCoherence

end
