/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/Picard.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Skeletal
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Picard.EssentiallySmall.Invertible
public import Preliminaries.SheavesOfModules.PicardGroup.Basic

/-!
# The Picard group of a ringed site

## References

* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
* [Stacks Project, Tag 040C](https://stacks.math.columbia.edu/tag/040C)
-/

@[expose] public section

open CategoryTheory

universe v u w

namespace DCAG.SheafOfModules.Picard

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- A small abelian group of the isomorphism classes of invertible sheaves of modules, with the
tensor product as addition. -/
structure PicardGroupData where
  /-- A small type of isomorphism classes. -/
  carrier : Type (max (max u v) w)
  /-- Identification of the carrier with the categorical isomorphism classes. -/
  classEquiv : Skeleton (InvertibleModules O hO) ≃ carrier
  /-- The abelian group structure on the carrier. -/
  addCommGroup : AddCommGroup carrier
  /-- Under `classEquiv`, the tensor product sheaf represents addition. -/
  classEquiv_tensor :
    letI := addCommGroup
    ∀ (L N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
      (hL : IsInvertible O hO L) (hN : IsInvertible O hO N)
      (hLN : IsInvertible O hO ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
          (L)).obj (N)))),
      classEquiv (toSkeleton (C := InvertibleModules O hO) ⟨L, hL⟩) +
          classEquiv (toSkeleton (C := InvertibleModules O hO) ⟨N, hN⟩) =
        classEquiv (toSkeleton (C := InvertibleModules O hO)
          ⟨(((DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
              (L)).obj (N)), hLN⟩)

variable [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The isomorphism classes of invertible sheaves of modules, as an abelian group. -/
noncomputable def picardGroupData : PicardGroupData O hO := by
  let S := Skeleton (InvertibleModules O hO)
  let _ : CommGroup S := picardSkeletonCommGroup O hO
  have : ObjectProperty.EssentiallySmall.{max (max u v) w}
      (IsInvertible O hO : ObjectProperty (SheafOfModules.{w}
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))) :=
    essentiallySmall_isInvertible O hO
  have : EssentiallySmall.{max (max u v) w} (InvertibleModules O hO) := inferInstance
  have : Small.{max (max u v) w} S := small_skeleton_of_essentiallySmall (InvertibleModules O hO)
  let eShrink : S ≃ Shrink.{max (max u v) w} S := equivShrink S
  let _ : CommGroup (Shrink.{max (max u v) w} S) := eShrink.symm.commGroup
  refine
    { carrier := Additive (Shrink.{max (max u v) w} S)
      classEquiv :=
        { toFun := fun s ↦ Additive.ofMul (eShrink s)
          invFun := fun s ↦ eShrink.symm (Additive.toMul s)
          left_inv := fun s ↦ by simp
          right_inv := fun s ↦ by simp }
      addCommGroup := inferInstance
      classEquiv_tensor := ?_ }
  intro L N hL hN hLN
  let A : InvertibleModules O hO := ⟨L, hL⟩
  let B : InvertibleModules O hO := ⟨N, hN⟩
  let T : InvertibleModules O hO := ⟨(((DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
      (L)).obj (N)), hLN⟩
  change Additive.ofMul (eShrink (toSkeleton A)) + Additive.ofMul (eShrink (toSkeleton B)) =
    Additive.ofMul (eShrink (toSkeleton T))
  refine Additive.ofMul.injective ?_
  calc eShrink (toSkeleton A) * eShrink (toSkeleton B)
      = eShrink (picardSkeletonMul O hO (toSkeleton A) (toSkeleton B)) := by
        have hm (x y : S) : eShrink x * eShrink y = eShrink (x * y) := by
          change eShrink (eShrink.symm (eShrink x) * eShrink.symm (eShrink y)) = _
          simp
        rw [hm]
        rfl
    _ = eShrink (toSkeleton T) := congrArg eShrink (picardSkeletonMul_toSkeleton O hO A B)

/-- The Picard group of `O`: the group of isomorphism classes of
invertible sheaves of `O`-modules, as a small type. -/
@[stacks 01CX "the Picard group",
  stacks 040C "the Picard group",
  ega "IV 21.3.2" "Pic(X) definition", sga "6 X 5.1" "Pic(X) definition"]
noncomputable def PicardGroup : Type (max (max u v) w) :=
  (picardGroupData O hO).carrier

/-- The Picard group is an abelian group. -/
@[stacks 01CX "abelian group structure", stacks 040C "abelian group structure"]
noncomputable instance instAddCommGroupPicardGroup : AddCommGroup (PicardGroup O hO) :=
  (picardGroupData O hO).addCommGroup

/-- The class of an invertible sheaf of modules in the Picard group. -/
@[stacks 040C "class of an invertible module", ega "IV 21.3.2" "cl(L)"]
noncomputable abbrev classOf (L : SheafOfModules.{w}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    (hL : IsInvertible O hO L) : PicardGroup O hO :=
  (picardGroupData O hO).classEquiv (toSkeleton (C := InvertibleModules O hO) ⟨L, hL⟩)

omit [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Each element of the Picard group is the class of an invertible sheaf of modules. -/
theorem exists_classOf_eq (p : PicardGroup O hO) :
    ∃ (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
      (hL : IsInvertible O hO L), classOf O hO L hL = p := by
  obtain ⟨c, rfl⟩ := (picardGroupData O hO).classEquiv.surjective p
  obtain ⟨L, rfl⟩ : ∃ L, toSkeleton L = c := ⟨_, toSkeleton_fromSkeleton_obj c⟩
  exact ⟨L.obj, L.property, rfl⟩

omit [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Two invertible sheaves of modules determine the same Picard class exactly when they are
isomorphic, so the elements of the Picard group are the isomorphism classes. -/
@[stacks 040C "elements are isomorphism classes of invertible modules",
  ega "IV 21.3.2" "cl(L)=cl(L') iff iso"]
theorem classOf_eq_classOf_iff (L N : SheafOfModules.{w}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    (hL : IsInvertible O hO L) (hN : IsInvertible O hO N) :
    classOf O hO L hL = classOf O hO N hN ↔ Nonempty (L ≅ N) := by
  change (picardGroupData O hO).classEquiv _ = (picardGroupData O hO).classEquiv _ ↔ _
  rw [Equiv.apply_eq_iff_eq, toSkeleton_eq_toSkeleton_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨(ObjectProperty.ι _).mapIso e⟩, fun ⟨e⟩ ↦ ⟨ObjectProperty.isoMk _ e⟩⟩

omit [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The class of `L ⊗ N` is the sum of the classes. -/
@[stacks 01CX "addition is tensor product", stacks 040C "addition is tensor product"]
theorem classOf_tensor (L N : SheafOfModules.{w}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    (hL : IsInvertible O hO L) (hN : IsInvertible O hO N)
    (hLN : IsInvertible O hO ((((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
        (L)).obj (N)))) :
    classOf O hO L hL + classOf O hO N hN =
      classOf O hO ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
          (L)).obj (N))) hLN :=
  (picardGroupData O hO).classEquiv_tensor L N hL hN hLN

end DCAG.SheafOfModules.Picard
