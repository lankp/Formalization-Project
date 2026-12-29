/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/TensorAndDuals/InternalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHom
public import Preliminaries.SheavesOfModules.Defs
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Retract
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.ModulesOnSites.Presheaf.TensorHomAdjunction
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomTensorCurrying

/-!
# Internal Hom out of a tensor product of sheaves of modules on a ringed space

Let `(X, 𝒪_X)` be a ringed space and let `F`, `G`, `H` be sheaves of `𝒪_X`-modules. The
sheaf-hom out of the tensor product `F ⊗ G` is canonically isomorphic to the iterated
sheaf-hom `ℋom(F, ℋom(G, H))`, naturally and contravariantly in the two tensor factors and
covariantly in the target. On global morphisms the isomorphism is the usual currying
bijection.

The tensor product of sheaves of modules is the sheafification of the objectwise tensor
product, and the sheaf-hom is already a sheaf, so the comparison is the composite of two
steps: precomposition with the sheafification unit, which is bijective on sections because
that unit is locally bijective and the target of the internal Hom is a sheaf, and the
currying isomorphism for *presheaves* of modules.

## Main definitions

* `DCAG.SheafOfModules.sheafHomSpace`: the sheaf-hom of two sheaves of modules on a ringed
  space.
* `DCAG.SheafOfModules.IsTensorCurry`: the relation "`c` is the curry of `t`", read on
  local pure tensors.
* `DCAG.SheafOfModules.tensorHomEquiv`: the induced bijection on morphisms.

## Main results

* `DCAG.SheafOfModules.tensorHomEquiv_isTensorCurry`: the bijection on morphisms is the
  canonical currying map.

## Implementation notes

The evaluation formulae are stated rather than merely asserting that source and target are
abstractly isomorphic: they are what identifies this isomorphism with the currying map of the
source.

## References

* [Stacks Project, Tag 01CN](https://stacks.math.columbia.edu/tag/01CN)
-/

@[expose] public section

open CategoryTheory TensorProduct Opposite TopologicalSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace DCAG.PresheafOfModules.InternalHom

universe u

namespace DCAG.SheafOfModules

variable (X : AlgebraicGeometry.RingedSpace.{u, u})
variable {F G H : _root_.SheafOfModules.{u} (structureSheafRing X)}

/-- The sheaf-hom `ℋom_{𝒪_X}(F, G)` of two sheaves of modules on a ringed space: the
sheaf-hom over the structure sheaf of the space. -/
noncomputable abbrev sheafHomSpace (X : AlgebraicGeometry.RingedSpace.{u, u})
    (F G : _root_.SheafOfModules.{u} (structureSheafRing X)) :
    _root_.SheafOfModules.{u} (structureSheafRing X) :=
  _root_.DCAG.SheafOfModules.sheafHom X.presheaf (structureSheafRing X).property F G

/-- A morphism `F ⟶ ℋom(G, H)` is the curry of a morphism `F ⊗ G ⟶ H` when their
evaluations agree on every local pure tensor. -/
def IsTensorCurry (t : ((Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj F).obj G ⟶ H)
    (c : F ⟶ sheafHomSpace X G H) : Prop :=
  ∀ (U : Opens X.carrier) (f : F.val.obj (op U)) (g : G.val.obj (op U)),
    (((c.val.app (op U) f).app (op (Over.mk (𝟙 U)))).hom g) =
      t.val.app (op U)
        (toTensorSheafSection X F G (op U) (f ⊗ₜ[X.presheaf.obj (op U)] g))

/-- The sheafification unit of the objectwise tensor product `F ⊗ G`, landing in the underlying
presheaf of the tensor product sheaf: the unit of
`DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction`, the adjunction of the sealed
sheafification that `sheafTensor` is built from. -/
noncomputable def tensorSheafificationUnit
    (F G : _root_.SheafOfModules.{u} (structureSheafRing X)) :
    PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val ⟶
      (((Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj F).obj G).val :=
  (Tensor.sheafificationForgetAdjunction ⟨X.presheaf, X.IsSheaf⟩).unit.app
    (PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val)

/-- On sections, `tensorSheafificationUnit` is the canonical map `toTensorSheafSection`. -/
lemma tensorSheafificationUnit_app_apply
    (F G : _root_.SheafOfModules.{u} (structureSheafRing X)) (U : (Opens X.carrier)ᵒᵖ)
    (t : TensorProduct (X.presheaf.obj U) (F.val.obj U) (G.val.obj U)) :
    (tensorSheafificationUnit X F G).app U t = toTensorSheafSection X F G U t :=
  Tensor.sheafificationForgetAdjunction_unit_app_app_apply ⟨X.presheaf, X.IsSheaf⟩
    (PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val) U t

/-- Giving a morphism `F ⊗ G ⟶ H` is canonically equivalent to giving a morphism
`F ⟶ ℋom(G, H)`. -/
@[stacks 01CN "morphism equivalence"]
noncomputable def tensorHomEquiv
    (F G H : _root_.SheafOfModules.{u} (structureSheafRing X)) :
    (((Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj F).obj G ⟶ H) ≃ (F ⟶ sheafHomSpace X G H) :=
  ((Tensor.sheafificationForgetAdjunction ⟨X.presheaf, X.IsSheaf⟩).homEquiv _ H).trans
    ((presheafTensorHomEquiv X.presheaf F.val G.val H.val).trans
      { toFun := fun f ↦ ⟨f⟩
        invFun := fun f ↦ f.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })

/-- The forward direction of `tensorHomEquiv` is the canonical currying map. -/
@[stacks 01CN "morphism equivalence characterization"]
theorem tensorHomEquiv_isTensorCurry
    (t : ((Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj F).obj G ⟶ H) :
    IsTensorCurry X t (tensorHomEquiv X F G H t) := by
  intro U f g
  have h := presheafTensorHomEquiv_apply X.presheaf F.val G.val H.val
    ((Tensor.sheafificationForgetAdjunction ⟨X.presheaf, X.IsSheaf⟩).homEquiv _ H t)
    U f (𝟙 U) g
  change (((tensorHomEquiv X F G H t).val.app (op U) f).app
      (op (Over.mk (𝟙 U)))).hom g =
    (tensorSheafificationUnit X F G ≫ t.val).app (op U)
      ((F.val.map (𝟙 (op U))) f ⊗ₜ[X.presheaf.obj (op U)] g) at h
  rw [PresheafOfModules.map_id] at h
  rw [← tensorSheafificationUnit_app_apply]
  exact h

end DCAG.SheafOfModules
