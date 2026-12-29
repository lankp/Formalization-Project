/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorAssociatorSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Retract
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.Tags.StacksAttribute

/-!
# The structural morphisms of the tensor product sheaf on local pure tensors

Let `O` be a sheaf of commutative rings on a site `(C, J)`, and consider the monoidal structure
on sheaves of `O`-modules whose tensor product is the tensor product sheaf
`DCAG.SheafOfModules.TensorSheafification.tensorSheaf O hO`, the sheafification of the
objectwise tensor product of the underlying presheaves of modules (Stacks 01CA, 05NA). A local
section of `F ⊗ G` of the shape
`((DCAG.SheafOfModules.Tensor.sheafificationAdjunction R).unit.app (F.val ⊗ G.val)).app V
(x ⊗ₜ y)` (where `R` is `O` viewed as a sheaf of commutative rings), the image under the unit of
the sealed sheafification `DCAG.SheafOfModules.Tensor.sheafification` of a pure tensor of
local sections, is called a *local pure tensor*. The associator takes the local pure tensor of a
local pure tensor with a section to the local pure tensor of a section with a local pure tensor,
re-bracketing the underlying tensors; each unitor takes a local pure tensor with a section of
the structure sheaf to the corresponding scalar multiple. As a consequence, a sheaf of
`O`-modules with a left dual is locally a direct summand of a finite free module (Stacks 0FNZ).

## Main results

* `DCAG.SheafOfModules.tensorSheafAssociator_hom_val_app_tmul`: the associativity constraint
  of the tensor product sheaf on local pure tensors.
* `DCAG.SheafOfModules.associator_hom_val_app_tmul`,
  `DCAG.SheafOfModules.associator_inv_val_app_tmul`,
  `DCAG.SheafOfModules.leftUnitor_hom_val_app_tmul` and
  `DCAG.SheafOfModules.rightUnitor_hom_val_app_tmul`: the same for the associator and the two
  unitors of the monoidal structure itself, i.e. for `α_`, `λ_` and `ρ_`.
* `DCAG.SheafOfModules.tensorSheafAssocLeft_hom_val_app_tmul`,
  `DCAG.SheafOfModules.tensorSheafAssocRight_hom_val_app_tmul`,
  `DCAG.SheafOfModules.sheafify_map_associator_val_app_tmul` and
  `DCAG.SheafOfModules.tensorSheafLeftUnitor_hom_val_app_tmul`: the comparison isomorphisms,
  the sheafified presheaf associator and the left unitor of the tensor product sheaf on local
  pure tensors.
* `DCAG.SheafOfModules.comp_val_app_apply`,
  `DCAG.SheafOfModules.inv_val_app_hom_val_app` and
  `DCAG.SheafOfModules.hom_val_app_inv_val_app` evaluate a composite and cancel an isomorphism
  on a local section.

## References

* [The Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA) — the tensor product
  of sheaves of modules.
* [The Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA) — sheafification and
  tensor products.
* [The Stacks Project, Tag 0FNZ](https://stacks.math.columbia.edu/tag/0FNZ)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Localization Opposite

open scoped TensorProduct

universe v u w

namespace DCAG.SheafOfModules

attribute [local implicit_reducible] TensorSheafification.structureSheaf

attribute [local instance] monoidalCategoryPresheafOfModules symmetricCategoryPresheafOfModules

section Sections

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {Rg : Sheaf J RingCat.{w}}

/-- A composite of morphisms of sheaves of modules, evaluated on a local section. -/
theorem comp_val_app_apply {A B D : SheafOfModules.{w} Rg} (f : A ⟶ B) (g : B ⟶ D) (V : Cᵒᵖ)
    (x : A.val.obj V) :
    (f ≫ g).val.app V x = g.val.app V (f.val.app V x) :=
  rfl

/-- The inverse of an isomorphism of sheaves of modules undoes it on local sections. -/
theorem inv_val_app_hom_val_app {A B : SheafOfModules.{w} Rg} (e : A ≅ B) (V : Cᵒᵖ)
    (x : A.val.obj V) :
    e.inv.val.app V (e.hom.val.app V x) = x :=
  (comp_val_app_apply e.hom e.inv V x).symm.trans
    (congrArg (fun f : A ⟶ A ↦ f.val.app V x) e.hom_inv_id)

/-- An isomorphism of sheaves of modules undoes its inverse on local sections. -/
theorem hom_val_app_inv_val_app {A B : SheafOfModules.{w} Rg} (e : A ≅ B) (V : Cᵒᵖ)
    (y : B.val.obj V) :
    e.hom.val.app V (e.inv.val.app V y) = y :=
  inv_val_app_hom_val_app e.symm V y

/-- Equal isomorphisms of sheaves of modules have equal forward maps on local sections. -/
private theorem hom_val_app_congr {A B : SheafOfModules.{w} Rg} {e e' : A ≅ B} (h : e = e')
    (V : Cᵒᵖ) (x : A.val.obj V) : e.hom.val.app V x = e'.hom.val.app V x := by
  rw [h]

/-- If an isomorphism of sheaves of modules sends `x` to `y` on local sections, its inverse
sends `y` back to `x`. -/
private theorem inv_val_app_eq_of_hom_val_app_eq {A B : SheafOfModules.{w} Rg} (e : A ≅ B)
    {V : Cᵒᵖ} {x : A.val.obj V} {y : B.val.obj V} (h : e.hom.val.app V x = y) :
    e.inv.val.app V y = x := by
  rw [← h, inv_val_app_hom_val_app]

end Sections

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

section Steps

variable (M N P : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
  hO)) (V : Cᵒᵖ)

/-- The comparison `DCAG.SheafOfModules.sheafifyIsoSheafTensor` carries Mathlib's
sheafification unit of a local section of a presheaf tensor product to the unit of the sealed
sheafification `DCAG.SheafOfModules.Tensor.sheafification`. -/
private theorem sheafifyIsoSheafTensor_hom_val_app_toSheafify
    (F G : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    (x : (F.val ⊗ G.val).obj V) :
    (sheafifyIsoSheafTensor O hO F G).hom.val.app V
        ((DCAG.SheafOfModules.TensorSheafification.toSheafify O hO (F.val ⊗ G.val)).app V x) =
      ((Tensor.sheafificationAdjunction
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
          (F.val ⊗ G.val)).app V x :=
  PresheafOfModules.hom_congr_apply' (Tensor.unit_comp_sheafificationIso_hom_app
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩ (F.val ⊗ G.val)) V x

/-- The comparison isomorphism `tensorSheafAssocLeft` carries the sheafification unit of a
left-bracketed triple pure tensor to the local pure tensor of a local pure tensor with a
section. -/
theorem tensorSheafAssocLeft_hom_val_app_tmul
    (m : M.val.obj V) (n : N.val.obj V) (p : P.val.obj V) :
    (tensorSheafAssocLeft O hO M N P).hom.val.app V
        ((DCAG.SheafOfModules.TensorSheafification.toSheafify O hO ((M.val ⊗ N.val) ⊗ P.val)).app
          V ((m ⊗ₜ n) ⊗ₜ p)) =
      ((Tensor.sheafificationAdjunction
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
          ((((Tensor.sheafTensor
            ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
              M).obj N).val ⊗ P.val)).app V
        (((Tensor.sheafificationAdjunction
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
            (M.val ⊗ N.val)).app V (m ⊗ₜ n) ⊗ₜ p) := by
  refine (congrArg ((sheafifyIsoSheafTensor O hO _ P).hom.val.app V)
    (sheafify_map_toSheafify_app O hO (toSheafTensor O hO M N ▷ P.val) V
      ((m ⊗ₜ n) ⊗ₜ p))).trans ((sheafifyIsoSheafTensor_hom_val_app_toSheafify O hO V
        (((Tensor.sheafTensor
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj M).obj
            N) P _).trans ?_)
  exact congrArg (fun z ↦ PresheafOfModules.Hom.app ((Tensor.sheafificationAdjunction
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
        ((((Tensor.sheafTensor
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
            M).obj N).val ⊗ P.val)) V (z ⊗ₜ p))
    (Tensor.sheafificationForgetAdjunction_unit_app_app_apply
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩ (M.val ⊗ N.val) V
        (m ⊗ₜ n))

/-- The comparison isomorphism `tensorSheafAssocRight` carries the sheafification unit of a
right-bracketed triple pure tensor to the local pure tensor of a section with a local pure
tensor. -/
theorem tensorSheafAssocRight_hom_val_app_tmul
    (m : M.val.obj V) (n : N.val.obj V) (p : P.val.obj V) :
    (tensorSheafAssocRight O hO M N P).hom.val.app V
        ((DCAG.SheafOfModules.TensorSheafification.toSheafify O hO (M.val ⊗ N.val ⊗ P.val)).app V
          (m ⊗ₜ (n ⊗ₜ p))) =
      ((Tensor.sheafificationAdjunction
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
          (M.val ⊗ (((Tensor.sheafTensor
            ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
              N).obj P).val)).app V
        (m ⊗ₜ ((Tensor.sheafificationAdjunction
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
            (N.val ⊗ P.val)).app V (n ⊗ₜ p)) := by
  refine (congrArg ((sheafifyIsoSheafTensor O hO M _).hom.val.app V)
    (sheafify_map_toSheafify_app O hO (M.val ◁ toSheafTensor O hO N P) V
      (m ⊗ₜ (n ⊗ₜ p)))).trans ((sheafifyIsoSheafTensor_hom_val_app_toSheafify O hO V M
        (((Tensor.sheafTensor
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj N).obj
            P) _).trans ?_)
  exact congrArg (fun z ↦ PresheafOfModules.Hom.app ((Tensor.sheafificationAdjunction
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
        (M.val ⊗ (((Tensor.sheafTensor
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
            N).obj P).val)) V (m ⊗ₜ z))
    (Tensor.sheafificationForgetAdjunction_unit_app_app_apply
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩ (N.val ⊗ P.val) V
        (n ⊗ₜ p))

/-- The sheafified presheaf associator re-brackets the sheafification unit of a triple pure
tensor. -/
theorem sheafify_map_associator_val_app_tmul
    (m : M.val.obj V) (n : N.val.obj V) (p : P.val.obj V) :
    ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map (α_ M.val N.val
      P.val).hom).val.app V
        ((DCAG.SheafOfModules.TensorSheafification.toSheafify O hO ((M.val ⊗ N.val) ⊗ P.val)).app
          V ((m ⊗ₜ n) ⊗ₜ p)) =
      (DCAG.SheafOfModules.TensorSheafification.toSheafify O hO (M.val ⊗ N.val ⊗ P.val)).app V (m
        ⊗ₜ (n ⊗ₜ p)) :=
  sheafify_map_toSheafify_app O hO (α_ M.val N.val P.val).hom V ((m ⊗ₜ n) ⊗ₜ p)

/-- The associativity constraint of the tensor product sheaf takes the local pure tensor of a
local pure tensor `m ⊗ₜ n` with a section `p` to the local pure tensor of `m` with the local pure
tensor `n ⊗ₜ p`. -/
theorem tensorSheafAssociator_hom_val_app_tmul
    (m : M.val.obj V) (n : N.val.obj V) (p : P.val.obj V) :
    (tensorSheafAssociator O hO M N P).hom.val.app V
        (((Tensor.sheafificationAdjunction
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
            ((((Tensor.sheafTensor
              ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
                M).obj N).val ⊗ P.val)).app V
          (((Tensor.sheafificationAdjunction
            ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
              (M.val ⊗ N.val)).app V (m ⊗ₜ n) ⊗ₜ p)) =
      ((Tensor.sheafificationAdjunction
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
          (M.val ⊗ (((Tensor.sheafTensor
            ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
              N).obj P).val)).app V
        (m ⊗ₜ ((Tensor.sheafificationAdjunction
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
            (N.val ⊗ P.val)).app V (n ⊗ₜ p)) := by
  have hinv := inv_val_app_eq_of_hom_val_app_eq _
    (tensorSheafAssocLeft_hom_val_app_tmul O hO M N P V m n p)
  refine Eq.trans ?_ (tensorSheafAssocRight_hom_val_app_tmul O hO M N P V m n p)
  rw [← sheafify_map_associator_val_app_tmul O hO M N P V m n p, ← hinv]
  rfl

/-- The left unit constraint of the tensor product sheaf takes the local pure tensor `r ⊗ₜ m`
of a section `r` of the structure sheaf with a section `m` to `r • m`. -/
theorem tensorSheafLeftUnitor_hom_val_app_tmul
    (r : (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj.obj V) (m : M.val.obj
      V) :
    (tensorSheafLeftUnitor O hO M).hom.val.app V
        (((Tensor.sheafificationAdjunction
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
            (𝟙_ (PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
              hO).obj) ⊗ M.val)).app V (r ⊗ₜ m)) = r • m :=
  (congrArg (fun z ↦ ((Tensor.sheafificationAdjunction
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).counit.app
      M).val.app V z)
      (Tensor.unit_naturality_apply
        (R := ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩)
        (λ_ M.val).hom V (r ⊗ₜ m))).trans
    ((congrArg (fun φ ↦ φ.app V ((λ_ M.val).hom.app V (r ⊗ₜ m)))
      (Adjunction.right_triangle_components (Tensor.sheafificationAdjunction
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩) M)).trans
      (ModuleCat.MonoidalCategory.leftUnitor_hom_apply r m))

end Steps

section MonoidalStructure

attribute [local instance] Strict.monoidalCategory

variable (M N P : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
  hO)) (V : Cᵒᵖ)

/-- The associator of the monoidal structure of sheaves of modules takes the local pure tensor
of a local pure tensor `m ⊗ₜ n` with a section `p` to the local pure tensor of `m` with the
local pure tensor `n ⊗ₜ p`. -/
theorem associator_hom_val_app_tmul
    (m : M.val.obj V) (n : N.val.obj V) (p : P.val.obj V) :
    (α_ M N P).hom.val.app V
        (((Tensor.sheafificationAdjunction
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
            ((M ⊗ N).val ⊗ P.val)).app V
          (((Tensor.sheafificationAdjunction
            ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
              (M.val ⊗ N.val)).app V (m ⊗ₜ n) ⊗ₜ p)) =
      ((Tensor.sheafificationAdjunction
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
          (M.val ⊗ (N ⊗ P).val)).app V
        (m ⊗ₜ ((Tensor.sheafificationAdjunction
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
            (N.val ⊗ P.val)).app V (n ⊗ₜ p)) :=
  (hom_val_app_congr (associator_eq_tensorSheafAssociator O hO M N P) V _).trans
    (tensorSheafAssociator_hom_val_app_tmul O hO M N P V m n p)

/-- The inverse associator of the monoidal structure of sheaves of modules takes the local pure
tensor of a section `m` with a local pure tensor `n ⊗ₜ p` to the local pure tensor of the local
pure tensor `m ⊗ₜ n` with `p`. -/
theorem associator_inv_val_app_tmul
    (m : M.val.obj V) (n : N.val.obj V) (p : P.val.obj V) :
    (α_ M N P).inv.val.app V
        (((Tensor.sheafificationAdjunction
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
            (M.val ⊗ (N ⊗ P).val)).app V
          (m ⊗ₜ ((Tensor.sheafificationAdjunction
            ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
              (N.val ⊗ P.val)).app V (n ⊗ₜ p))) =
      ((Tensor.sheafificationAdjunction
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
          ((M ⊗ N).val ⊗ P.val)).app V
        (((Tensor.sheafificationAdjunction
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
            (M.val ⊗ N.val)).app V (m ⊗ₜ n) ⊗ₜ p) :=
  inv_val_app_eq_of_hom_val_app_eq _ (associator_hom_val_app_tmul O hO M N P V m n p)

/-- The left unitor of the monoidal structure of sheaves of modules takes the local pure tensor
`r ⊗ₜ m` of a section `r` of the structure sheaf with a section `m` to `r • m`. -/
theorem leftUnitor_hom_val_app_tmul
    (r : (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj.obj V) (m : M.val.obj
      V) :
    (λ_ M).hom.val.app V
        (((Tensor.sheafificationAdjunction
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
          ((𝟙_ (SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
            hO))).val ⊗ M.val)).app V
            (r ⊗ₜ m)) = r • m :=
  (hom_val_app_congr (leftUnitor_eq_tensorSheafLeftUnitor O hO M) V _).trans
    (tensorSheafLeftUnitor_hom_val_app_tmul O hO M V r m)

/-- The right unitor of the monoidal structure of sheaves of modules takes the local pure tensor
`m ⊗ₜ r` of a section `m` with a section `r` of the structure sheaf to `r • m`. -/
theorem rightUnitor_hom_val_app_tmul
    (m : M.val.obj V) (r : (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj.obj
      V) :
    (ρ_ M).hom.val.app V
        (((Tensor.sheafificationAdjunction
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
          (M.val ⊗ (𝟙_ (SheafOfModules.{w}
            (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))).val)).app V
            (m ⊗ₜ r)) = r • m :=
  (hom_val_app_congr (rightUnitor_eq_tensorSheafRightUnitor O hO M) V _).trans
    (tensorLeftFunctorObjUnitIso_hom_app O hO M V m r)

end MonoidalStructure

end DCAG.SheafOfModules

end
