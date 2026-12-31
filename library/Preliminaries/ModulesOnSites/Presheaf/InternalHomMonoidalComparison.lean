/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/InternalHomMonoidalComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.TensorHomAdjunction

/-!
# The internal Hom is right adjoint to the tensor product on the left

## Main definitions

* `DCAG.PresheafOfModules.InternalHom.tensorLeftInternalHomAdjunction`: the functor `M ⊗ -` is left
  adjoint to the internal Hom out of `M`. The internal Hom of the monoidal closed structure is a
  right adjoint of the same functor, so that the two are isomorphic.

## References

* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 03EO](https://stacks.math.columbia.edu/tag/03EO)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite CategoryTheory.MonoidalClosed

noncomputable section

universe v u w

namespace DCAG.PresheafOfModules.InternalHom

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{max u v w})
variable (M : _root_.PresheafOfModules.{max u v w} (ringPresheaf O))

/-- The braiding, as an isomorphism between the functors `- ⊗ M` and `M ⊗ -`. -/
def tensoringRightIsoTensorLeft :
    (tensoringRight (_root_.PresheafOfModules.{max u v w} (ringPresheaf O))).obj M ≅ tensorLeft M :=
  NatIso.ofComponents (fun N => β_ N M) (by intros; simp)

/-- The functor `M ⊗ -` is left adjoint to the internal Hom out of `M`. -/
def tensorLeftInternalHomAdjunction :
    tensorLeft M ⊣ internalHomSecondFunctor.{v, u, max u v w, u} O M :=
  Adjunction.ofNatIsoLeft (presheafTensorHomAdjunction O M) (tensoringRightIsoTensorLeft O M)

end DCAG.PresheafOfModules.InternalHom

end

end
