/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/TensorAndDuals/InternalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Retract
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomTensorCurrying
public import Preliminaries.ModulesOnSites.Presheaf.TensorHomAdjunction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHom
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.Defs
public import Preliminaries.Tags.StacksAttribute

/-!
# Internal Hom out of a tensor product of sheaves of modules on a ringed space

## Main definitions

* `DCAG.SheafOfModules.sheafHomSpace`: the sheaf-hom `ℋom_{𝒪_X}(F, G)` of two sheaves of modules on
  a ringed space: the sheaf-hom over the structure sheaf of the space.
* `DCAG.SheafOfModules.IsTensorCurry`: a morphism `F ⟶ ℋom(G, H)` is the curry of a morphism `F ⊗ G
  ⟶ H` when their evaluations agree on every local pure tensor.
* `DCAG.SheafOfModules.tensorSheafificationUnit`: the sheafification unit of the objectwise tensor
  product `F ⊗ G`, into the presheaf underlying the tensor product sheaf.
* `DCAG.SheafOfModules.tensorHomEquiv`: Giving a morphism `F ⊗ G ⟶ H` is canonically equivalent to
  giving a morphism `F ⟶ ℋom(G, H)`.

## Main results

* `DCAG.SheafOfModules.tensorHomEquiv_isTensorCurry`: the forward direction of `tensorHomEquiv` is
  the canonical currying map.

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

/-- The sheaf-hom `ℋom_{𝒪_X}(F, G)` of two sheaves of modules on a ringed space: the sheaf-hom over
the structure sheaf of the space. -/
noncomputable abbrev sheafHomSpace (X : AlgebraicGeometry.RingedSpace.{u, u})
    (F G : _root_.SheafOfModules.{u} (structureSheafRing X)) :
    _root_.SheafOfModules.{u} (structureSheafRing X) :=
  _root_.DCAG.SheafOfModules.sheafHom X.presheaf (structureSheafRing X).property F G

/-- A morphism `F ⟶ ℋom(G, H)` is the curry of a morphism `F ⊗ G ⟶ H` when their evaluations agree
on every local pure tensor. -/
def IsTensorCurry (t : ((Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj F).obj G ⟶ H)
    (c : F ⟶ sheafHomSpace X G H) : Prop :=
  ∀ (U : Opens X.carrier) (f : F.val.obj (op U)) (g : G.val.obj (op U)),
    (((c.val.app (op U) f).app (op (Over.mk (𝟙 U)))).hom g) =
      t.val.app (op U)
        (toTensorSheafSection X F G (op U) (f ⊗ₜ[X.presheaf.obj (op U)] g))

/-- The sheafification unit of the objectwise tensor product `F ⊗ G`, into the presheaf underlying
the tensor product sheaf. -/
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

/-- Giving a morphism `F ⊗ G ⟶ H` is canonically equivalent to giving a morphism `F ⟶ ℋom(G, H)`. -/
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
