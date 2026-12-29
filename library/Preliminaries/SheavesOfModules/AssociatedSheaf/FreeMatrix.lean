/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/AssociatedSheaf/FreeMatrix.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.AssociatedSheaf.Free

/-!
# Matrices over the structure sheaf and associated sheaves

Let `(X, 𝒪_X)` be a ringed space and `α : R → Γ(X, 𝒪_X)` a ring homomorphism. A morphism of free
sheaves of `𝒪_X`-modules is construction (3) of Stacks 01BH applied to a morphism of free
`R`-modules as soon as the two agree, column by column, on the basis sections over the whole
space. When the columns of the morphism are finite combinations of the basis sections with
coefficients in `Γ(X, 𝒪_X)`, its cokernel is therefore the sheaf associated to a
`Γ(X, 𝒪_X)`-module.

## Main definitions

* `DCAG.AssociatedSheaf.unitTop`, `DCAG.AssociatedSheaf.freeUnitTop`: the unit section of the
  structure sheaf over the whole space, in the unit sheaf of modules and in the `i`-th summand of
  a free sheaf of modules.
* `DCAG.AssociatedSheaf.smulTop`: scalar multiplication on the sections over the whole space.

## Implementation notes

`smulTop` and `unitEntry` exist to carry the identification of the sections of the structure sheaf
with the scalars in their own result types. Writing the scalar action inline instead asks the
elaborator to unify the ring of `Y.val.obj (op ⊤)` with `X.presheaf.obj (op ⊤)` across
`structureSheafRing`, which is semireducible, so the instance search fails on a
goal that displays correctly.

Construction (2) of Stacks 01BH is not used, and neither is its comparison with construction (3).
The identification of a free sheaf of modules with the associated sheaf of a free module
(`freeIsoAssociatedSheaf`) together with the fact that construction (3) is a left adjoint
(`associatedSheafAdjunction`, Stacks 01BH(4)) is all that is needed.

## References

* [Stacks Project, Tag 01BH](https://stacks.math.columbia.edu/tag/01BH)
* [Stacks Project, Tag 01BK](https://stacks.math.columbia.edu/tag/01BK)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace DCAG.AssociatedSheaf

universe w v₁ u₁ u

attribute [local instance] hasModuleSheafify moduleSheafifyWEqualsLocallyBijective
  isLeftAdjoint_associatedSheafFunctor

variable (X : RingedSpace.{u, u})

/-- The unit section of the structure sheaf over the whole space, read in the unit sheaf of
modules. -/
abbrev unitTop : (SheafOfModules.unit (structureSheafRing X)).val.obj (op ⊤) :=
  (1 : (structureSheafRing X).obj.obj (op ⊤))

/-- The unit section of the structure sheaf in the `i`-th summand of the free sheaf of modules on
`I`, over the whole space. -/
abbrev freeUnitTop {I : Type u} (i : I) :
    (SheafOfModules.free (R := structureSheafRing X) I).val.obj (op ⊤) :=
  (SheafOfModules.ιFree (R := structureSheafRing X) i).val.app (op ⊤)
    (unitTop X)

/-- Scalar multiplication on the sections of `Y` over the whole space, at its module structure
over the sections of the structure sheaf. -/
abbrev smulTop (Y : SheafOfModules.{u} (structureSheafRing X))
    (ρ : (structureSheafRing X).obj.obj (op ⊤)) (y : Y.val.obj (op ⊤)) :
    Y.val.obj (op ⊤) := ρ • y

variable {R : Type u} [CommRing R] (α : R →+* X.presheaf.obj (op ⊤))

/-- Scalar multiplication on global sections with scalars restricted along `α` is multiplication
by the image of the scalar. -/
lemma smul_globalSections (Y : SheafOfModules.{u} (structureSheafRing X))
    (r : R) (y : (globalSectionsFunctor.{u, u} X α).obj Y) :
    (r • y : (globalSectionsFunctor.{u, u} X α).obj Y) = smulTop X Y (α r) y :=
  congrArg (fun s : (structureSheafRing X).obj.obj (op ⊤) ↦ smulTop X Y s y)
    (globalSectionsMap_app_top_apply X α r)

end DCAG.AssociatedSheaf
