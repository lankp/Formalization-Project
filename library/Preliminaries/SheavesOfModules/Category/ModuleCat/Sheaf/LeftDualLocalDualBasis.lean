/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LeftDualLocalDualBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorAlgebraConstruction
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.Categories.Pullback
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.ModulesOnSites.Sheaf.DualBasisRetract
public import Preliminaries.ModulesOnSites.Sheaf.TensorAssociatorSections
public import Preliminaries.Tags.StacksAttribute

/-!
# The dual sheaf is a left dual: the snake identities for the canonical pairing

## Main definitions

* `DCAG.SheafOfModules.tensorPt`: a local pure tensor.
* `DCAG.SheafOfModules.exactPairingDualSheaf`: the dual sheaf is a left dual of `F`, with the
  canonical coevaluation and evaluation, for a sheaf of modules carrying finite dual bases on a
  family covering the final object.
* `DCAG.SheafOfModules.exactPairingDualSheafOfRetract`: a sheaf of modules which is locally a
  retract of a finite free one has its dual sheaf as a left dual.

## Main results

* `DCAG.SheafOfModules.tensorPt_whiskerRight`: Right whiskering on a local pure tensor acts on the
  first factor.
* `DCAG.SheafOfModules.tensorPt_whiskerLeft`: Left whiskering on a local pure tensor acts on the
  second factor.
* `DCAG.SheafOfModules.tensorPt_smul_left`: a local pure tensor is homogeneous in its first factor.
* `DCAG.SheafOfModules.tensorPt_smul_right`: a local pure tensor is homogeneous in its second
  factor.
* `DCAG.SheafOfModules.tensorPt_sum_left`: a local pure tensor is additive in its first factor.
* `DCAG.SheafOfModules.tensorPt_sum_right`: a local pure tensor is additive in its second factor.
* `DCAG.SheafOfModules.tensorPt_associator_inv`: the inverse associator on local pure tensors.
* `DCAG.SheafOfModules.rightUnitor_inv_eq_tensorPt`: the inverse right unitor takes a local section
  to its pure tensor with `1`.
* `DCAG.SheafOfModules.leftUnitor_inv_eq_tensorPt`: the inverse left unitor takes a local section to
  the pure tensor of `1` with it.
* `DCAG.SheafOfModules.tensorPt_unit_right`: a local pure tensor with a section of the structure
  sheaf in the second slot absorbs that section as a scalar into the first.
* `DCAG.SheafOfModules.tensorPt_unit_left`: a local pure tensor with a section of the structure
  sheaf in the first slot absorbs that section as a scalar into the second.
* `DCAG.SheafOfModules.evaluation_tensorPt`: the canonical evaluation pairing on a local pure tensor
  is the value of the functional on the section.
* `DCAG.SheafOfModules.coevaluation_app_eq_sum`: the canonical coevaluation at an arbitrary section
  of the structure sheaf, over an object carrying a finite dual basis: it is `∑ i, (r • eᵢ) ⊗ λᵢ`.
* `DCAG.SheafOfModules.evaluation_coevaluation_tensorPt`: the second snake identity on a local pure
  tensor over an object with a finite dual basis: both sides are `r • x`, by `∑ i, λᵢ(x) • eᵢ = x`.
* `DCAG.SheafOfModules.coevaluation_evaluation_tensorPt`: the first snake identity on a local pure
  tensor over an object with a finite dual basis: both sides are `r • μ`, by `μ = ∑ i, μ(eᵢ) • λᵢ`.
* `DCAG.SheafOfModules.presheaf_hom_ext_of_coversTop`: a morphism of presheaves of modules into a
  sheaf is determined by its components over the objects admitting a morphism into a member of a
  family covering the final object.
* `DCAG.SheafOfModules.hom_ext_of_coversTop_tensorPt`: two morphisms out of a tensor product sheaf
  agree as soon as they agree on the local pure tensors over the objects admitting a morphism into a
  member of a covering family.
* `DCAG.SheafOfModules.coevaluation_evaluation_dualSheaf`: the first snake identity for the
  canonical evaluation and coevaluation.
* `DCAG.SheafOfModules.evaluation_coevaluation_dualSheaf`: the second snake identity for the
  canonical evaluation and coevaluation.

## References

* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
* [Stacks Project, Tag 0FFP](https://stacks.math.columbia.edu/tag/0FFP)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
* [Stacks Project, Tag 0FNZ](https://stacks.math.columbia.edu/tag/0FNZ)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite SheafOfModules

open scoped TensorProduct

universe v u

namespace DCAG.SheafOfModules

attribute [local instance] Strict.monoidalCategory monoidalCategoryPresheafOfModules
  symmetricCategoryPresheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  [HasWeakSheafify J AddCommGrpCat.{max u v}]

/-! ### Local pure tensors -/

/-- A local pure tensor. -/
noncomputable def tensorPt (A B : SheafOfModules.{max u v}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
    (V : Cᵒᵖ) (a : A.val.obj V) (b : B.val.obj V) : (A ⊗ B).val.obj V :=
  ((Tensor.sheafificationAdjunction
    ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).unit.app
      (A.val ⊗ B.val)).app V (a ⊗ₜ b)

variable {A A' B B' : SheafOfModules.{max u v}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)}

/-- Right whiskering on a local pure tensor acts on the first factor. -/
lemma tensorPt_whiskerRight (f : A ⟶ A') (V : Cᵒᵖ) (a : A.val.obj V) (b : B.val.obj V) :
    (f ▷ B).val.app V (tensorPt 𝒪 h𝒪 A B V a b)
      = tensorPt 𝒪 h𝒪 A' B V (f.val.app V a) b :=
  (congrArg (fun φ : A ⊗ B ⟶ A' ⊗ B ↦ φ.val.app V (tensorPt 𝒪 h𝒪 A B V a b))
    (whiskerRight_eq_sheafify_map 𝒪 h𝒪 f B)).trans
      (Tensor.unit_naturality_apply
        (R := ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩)
        (f.val ▷ B.val) V (a ⊗ₜ b))

/-- Left whiskering on a local pure tensor acts on the second factor. -/
lemma tensorPt_whiskerLeft (g : B ⟶ B') (V : Cᵒᵖ) (a : A.val.obj V) (b : B.val.obj V) :
    (A ◁ g).val.app V (tensorPt 𝒪 h𝒪 A B V a b)
      = tensorPt 𝒪 h𝒪 A B' V a (g.val.app V b) :=
  (congrArg (fun φ : A ⊗ B ⟶ A ⊗ B' ↦ φ.val.app V (tensorPt 𝒪 h𝒪 A B V a b))
    (whiskerLeft_eq_sheafify_map 𝒪 h𝒪 A g)).trans
      (Tensor.unit_naturality_apply
        (R := ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩)
        (A.val ◁ g.val) V (a ⊗ₜ b))

/-- A local pure tensor is homogeneous in its first factor. -/
lemma tensorPt_smul_left (V : Cᵒᵖ) (r : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
  h𝒪).obj.obj V)
    (a : A.val.obj V) (b : B.val.obj V) :
    tensorPt 𝒪 h𝒪 A B V (r • a) b = r • tensorPt 𝒪 h𝒪 A B V a b :=
  (((Tensor.sheafificationAdjunction
    ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).unit.app
      (A.val ⊗ B.val)).app V).hom.map_smul r (a ⊗ₜ b)

/-- A local pure tensor is homogeneous in its second factor. -/
lemma tensorPt_smul_right (V : Cᵒᵖ) (r : (DCAG.SheafOfModules.TensorSheafification.structureSheaf
  𝒪 h𝒪).obj.obj V)
    (a : A.val.obj V) (b : B.val.obj V) :
    tensorPt 𝒪 h𝒪 A B V a (r • b) = r • tensorPt 𝒪 h𝒪 A B V a b := by
  have h : (a ⊗ₜ[(DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj V] (r •
    b))
      = r • (a ⊗ₜ[(DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj V] b) :=
    TensorProduct.tmul_smul r a b
  exact (congrArg (((Tensor.sheafificationAdjunction
    ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).unit.app
      (A.val ⊗ B.val)).app V) h).trans
    ((((Tensor.sheafificationAdjunction
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).unit.app
        (A.val ⊗ B.val)).app V).hom.map_smul r (a ⊗ₜ b))

/-- A pure tensor which is a sum of pure tensors in the objectwise tensor product gives the
corresponding sum of local pure tensors. -/
private lemma tensorPt_eq_sum_of_tmul_eq {V : Cᵒᵖ} {ι : Type*} (s : Finset ι) {a : A.val.obj V}
    {b : B.val.obj V} {a' : ι → A.val.obj V} {b' : ι → B.val.obj V}
    (h : (a ⊗ₜ[(DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj V] b)
      = ∑ i ∈ s, (a' i ⊗ₜ[(DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
        h𝒪).obj.obj V] b' i)) :
    tensorPt 𝒪 h𝒪 A B V a b = ∑ i ∈ s, tensorPt 𝒪 h𝒪 A B V (a' i) (b' i) :=
  (congrArg (((Tensor.sheafificationAdjunction
    ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).unit.app
      (A.val ⊗ B.val)).app V) h).trans
    (map_sum (((Tensor.sheafificationAdjunction
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).unit.app
        (A.val ⊗ B.val)).app V).hom _ s)

/-- A local pure tensor is additive in its first factor. -/
lemma tensorPt_sum_left (V : Cᵒᵖ) {ι : Type*} (s : Finset ι) (a : ι → A.val.obj V)
    (b : B.val.obj V) :
    tensorPt 𝒪 h𝒪 A B V (∑ i ∈ s, a i) b = ∑ i ∈ s, tensorPt 𝒪 h𝒪 A B V (a i) b :=
  tensorPt_eq_sum_of_tmul_eq 𝒪 h𝒪 s (TensorProduct.sum_tmul s a b)

/-- A local pure tensor is additive in its second factor. -/
lemma tensorPt_sum_right (V : Cᵒᵖ) {ι : Type*} (s : Finset ι) (a : A.val.obj V)
    (b : ι → B.val.obj V) :
    tensorPt 𝒪 h𝒪 A B V a (∑ i ∈ s, b i) = ∑ i ∈ s, tensorPt 𝒪 h𝒪 A B V a (b i) :=
  tensorPt_eq_sum_of_tmul_eq 𝒪 h𝒪 s (TensorProduct.tmul_sum a s b)

/-! ### The structural morphisms of Tag 01CA on local pure tensors -/

/-- The associator on local pure tensors. -/
lemma tensorPt_associator_hom
    (A B D : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪)) (V : Cᵒᵖ)
    (a : A.val.obj V) (b : B.val.obj V) (d : D.val.obj V) :
    (α_ A B D).hom.val.app V (tensorPt 𝒪 h𝒪 (A ⊗ B) D V (tensorPt 𝒪 h𝒪 A B V a b) d)
      = tensorPt 𝒪 h𝒪 A (B ⊗ D) V a (tensorPt 𝒪 h𝒪 B D V b d) :=
  associator_hom_val_app_tmul 𝒪 h𝒪 A B D V a b d

/-- The inverse associator on local pure tensors. -/
lemma tensorPt_associator_inv
    (A B D : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪)) (V : Cᵒᵖ)
    (a : A.val.obj V) (b : B.val.obj V) (d : D.val.obj V) :
    (α_ A B D).inv.val.app V (tensorPt 𝒪 h𝒪 A (B ⊗ D) V a (tensorPt 𝒪 h𝒪 B D V b d))
      = tensorPt 𝒪 h𝒪 (A ⊗ B) D V (tensorPt 𝒪 h𝒪 A B V a b) d :=
  associator_inv_val_app_tmul 𝒪 h𝒪 A B D V a b d

/-- The left unitor on a local pure tensor. -/
lemma tensorPt_leftUnitor_hom (V : Cᵒᵖ)
    (r : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj V) (a : A.val.obj
      V) :
    (λ_ A).hom.val.app V
        (tensorPt 𝒪 h𝒪 (𝟙_ (SheafOfModules.{max u v}
          (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))) A V r a)
      = r • a :=
  leftUnitor_hom_val_app_tmul 𝒪 h𝒪 A V r a

/-- The right unitor on a local pure tensor. -/
lemma tensorPt_rightUnitor_hom (V : Cᵒᵖ) (a : A.val.obj V)
    (r : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj V) :
    (ρ_ A).hom.val.app V
        (tensorPt 𝒪 h𝒪 A (𝟙_ (SheafOfModules.{max u v}
          (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))) V a r)
      = r • a :=
  rightUnitor_hom_val_app_tmul 𝒪 h𝒪 A V a r

/-- The inverse right unitor takes a local section to its pure tensor with `1`. -/
lemma rightUnitor_inv_eq_tensorPt (V : Cᵒᵖ) (a : A.val.obj V) :
    (ρ_ A).inv.val.app V a
      = tensorPt 𝒪 h𝒪 A (𝟙_ (SheafOfModules.{max u v}
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))) V a
          (1 : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj V) :=
  (congrArg ((ρ_ A).inv.val.app V)
      ((tensorPt_rightUnitor_hom 𝒪 h𝒪 V a 1).trans (one_smul _ a))).symm.trans
    (SheafOfModules.iso_inv_hom_app_apply (ρ_ A) V _)

/-- The inverse left unitor takes a local section to the pure tensor of `1` with it. -/
lemma leftUnitor_inv_eq_tensorPt (V : Cᵒᵖ) (a : A.val.obj V) :
    (λ_ A).inv.val.app V a
      = tensorPt 𝒪 h𝒪 (𝟙_ (SheafOfModules.{max u v}
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))) A V
          (1 : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj V) a :=
  (congrArg ((λ_ A).inv.val.app V)
      ((tensorPt_leftUnitor_hom 𝒪 h𝒪 V 1 a).trans (one_smul _ a))).symm.trans
    (SheafOfModules.iso_inv_hom_app_apply (λ_ A) V _)

/-- A local pure tensor with a section of the structure sheaf in the second slot absorbs that
section as a scalar into the first. -/
lemma tensorPt_unit_right (A : SheafOfModules.{max u v}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
    (V : Cᵒᵖ) (a : A.val.obj V) (s : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪).obj.obj V) :
    tensorPt 𝒪 h𝒪 A (𝟙_ (SheafOfModules.{max u v}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))) V a s
      = tensorPt 𝒪 h𝒪 A (𝟙_ (SheafOfModules.{max u v}
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))) V
          (s • a) (1 : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj V)
            := by
  have hs : (s : (SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
    h𝒪)).val.obj V)
      = s • unitOne (S := DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪) V :=
        toUnit_eq_smul V s
  refine Eq.trans (congrArg (tensorPt 𝒪 h𝒪 A
    (𝟙_ (SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)))
      V a) hs) ?_
  exact (tensorPt_smul_right 𝒪 h𝒪 V s a _).trans (tensorPt_smul_left 𝒪 h𝒪 V s a _).symm

/-- A local pure tensor with a section of the structure sheaf in the first slot absorbs that section
as a scalar into the second. -/
lemma tensorPt_unit_left (A : SheafOfModules.{max u v}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
    (V : Cᵒᵖ) (s : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj V) (a :
      A.val.obj V) :
    tensorPt 𝒪 h𝒪 (𝟙_ (SheafOfModules.{max u v}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))) A V s a
      = tensorPt 𝒪 h𝒪 (𝟙_ (SheafOfModules.{max u v}
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))) A V
          (1 : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj V) (s • a)
            := by
  have hs : (s : (SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
    h𝒪)).val.obj V)
      = s • unitOne (S := DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪) V :=
        toUnit_eq_smul V s
  refine Eq.trans (congrArg (fun z :
      (𝟙_ (SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
        h𝒪))).val.obj V =>
      tensorPt 𝒪 h𝒪 (𝟙_ (SheafOfModules.{max u v}
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))) A V z a)
    hs) ?_
  exact (tensorPt_smul_left 𝒪 h𝒪 V s _ a).trans (tensorPt_smul_right 𝒪 h𝒪 V s _ a).symm

/-! ### The canonical pairing on local pure tensors -/

/-- The canonical evaluation pairing on a local pure tensor is the value of the functional on the
section. -/
lemma evaluation_tensorPt (F : SheafOfModules.{max u v}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
    (V : Cᵒᵖ) (lam : (dualSheaf 𝒪 h𝒪 F).val.obj V) (x : F.val.obj V) :
    (evaluation 𝒪 h𝒪 F).val.app V (tensorPt 𝒪 h𝒪 (dualSheaf 𝒪 h𝒪 F) F V lam x)
      = evalSection 𝒪 F.val
          (SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)).val
            V lam x :=
  congrArg (fun φ ↦ φ.app V (lam ⊗ₜ x))
    (((Tensor.sheafificationAdjunction
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).homEquiv
      ((PresheafOfModules.tensorObj (O := 𝒪) ((dualSheaf 𝒪 h𝒪 F).val) (F.val)))
      (SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
        h𝒪))).apply_symm_apply
        (evaluationPresheaf 𝒪 h𝒪 F))

/-- The structure sheaf. -/
local notation "𝒮" => DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪

section Snake

variable (F : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
  h𝒪))
  {K : Type*} {X : K → C} (hX : J.CoversTop X) {I : K → Type*} [∀ k, Fintype (I k)]
  (b : ∀ k, FiniteDualBasis 𝒪 h𝒪 F (X k) (I k))

/-- The canonical coevaluation at an arbitrary section of the structure sheaf, over an object
carrying a finite dual basis: it is `∑ i, (r • eᵢ) ⊗ λᵢ`. -/
lemma coevaluation_app_eq_sum (U : C) {I' : Type*} [Fintype I']
    (c : FiniteDualBasis 𝒪 h𝒪 F U I')
    (r : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op U)) :
    (coevaluation 𝒪 h𝒪 F hX b).val.app (op U) r
      = ∑ i : I', tensorPt 𝒪 h𝒪 F (dualSheaf 𝒪 h𝒪 F) (op U) (r • c.e i) (c.lam i) := by
  have hr : (r : (SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
    h𝒪)).val.obj (op U))
      = r • unitOne (S := DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪) (op U) :=
    toUnit_eq_smul (op U) r
  refine Eq.trans (congrArg ((coevaluation 𝒪 h𝒪 F hX b).val.app (op U)) hr) ?_
  refine Eq.trans (((coevaluation 𝒪 h𝒪 F hX b).val.app (op U)).hom.map_smul r _) ?_
  refine Eq.trans (congrArg (r • ·)
    (coevaluation_app_one_eq_sum_of_dualBasis 𝒪 h𝒪 F hX b U c)) ?_
  refine Eq.trans Finset.smul_sum (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact (tensorPt_smul_left 𝒪 h𝒪 (op U) r (c.e i) (c.lam i)).symm

variable {F} in
/-- Reassociating `(f ⊗ λ) ⊗ x` and evaluating `λ` on `x` gives `λ(x) • f`. -/
private lemma whiskerLeft_evaluation_associator_tensorPt {U : C} (f : F.val.obj (op U))
    (lam : (dualSheaf 𝒪 h𝒪 F).val.obj (op U)) (x : F.val.obj (op U)) :
    (F ◁ evaluation 𝒪 h𝒪 F).val.app (op U)
        ((α_ F (dualSheaf 𝒪 h𝒪 F) F).hom.val.app (op U)
          (tensorPt 𝒪 h𝒪 (F ⊗ dualSheaf 𝒪 h𝒪 F) F (op U)
            (tensorPt 𝒪 h𝒪 F (dualSheaf 𝒪 h𝒪 F) (op U) f lam) x)) =
      tensorPt 𝒪 h𝒪 F (𝟙_ (SheafOfModules.{max u v} 𝒮)) (op U) (dualEval lam x • f)
        (1 : (𝒮).obj.obj (op U)) := by
  refine (congrArg ((F ◁ evaluation 𝒪 h𝒪 F).val.app (op U))
    (tensorPt_associator_hom 𝒪 h𝒪 F (dualSheaf 𝒪 h𝒪 F) F (op U) f lam x)).trans ?_
  refine (tensorPt_whiskerLeft 𝒪 h𝒪 (evaluation 𝒪 h𝒪 F) (op U) f _).trans ?_
  exact (congrArg (tensorPt 𝒪 h𝒪 F (𝟙_ (SheafOfModules.{max u v} 𝒮)) (op U) f)
    (evaluation_tensorPt 𝒪 h𝒪 F (op U) lam x)).trans
    (tensorPt_unit_right 𝒪 h𝒪 F (op U) f (dualEval lam x))

/-- The second snake identity on a local pure tensor over an object with a finite dual basis: both
sides are `r • x`, by `∑ i, λᵢ(x) • eᵢ = x`. -/
lemma evaluation_coevaluation_tensorPt (U : C) {I' : Type*} [Fintype I']
    (c : FiniteDualBasis 𝒪 h𝒪 F U I') (r : (𝒮).obj.obj (op U)) (x : F.val.obj (op U)) :
    (coevaluation 𝒪 h𝒪 F hX b ▷ F ≫ (α_ F (dualSheaf 𝒪 h𝒪 F) F).hom ≫
          F ◁ evaluation 𝒪 h𝒪 F).val.app (op U)
        (tensorPt 𝒪 h𝒪 (𝟙_ (SheafOfModules.{max u v} 𝒮)) F (op U) r x)
      = ((λ_ F).hom ≫ (ρ_ F).inv).val.app (op U)
        (tensorPt 𝒪 h𝒪 (𝟙_ (SheafOfModules.{max u v} 𝒮)) F (op U) r x) := by
  have hL := (tensorPt_whiskerRight 𝒪 h𝒪 (coevaluation 𝒪 h𝒪 F hX b) (op U) r x).trans
    ((congrArg (fun z ↦ tensorPt 𝒪 h𝒪 (F ⊗ dualSheaf 𝒪 h𝒪 F) F (op U) z x)
      (coevaluation_app_eq_sum 𝒪 h𝒪 F hX b U c r)).trans
      (tensorPt_sum_left 𝒪 h𝒪 (op U) Finset.univ _ x))
  have hsum : ∑ i, dualEval (c.lam i) x • (r • c.e i) = r • x :=
    (Finset.sum_congr rfl fun i _ ↦ smul_comm (dualEval (c.lam i) x) r (c.e i)).trans
      (Finset.smul_sum.symm.trans (congrArg (r • ·) (c.coord_smul 𝒪 h𝒪 x)))
  have hR := (congrArg ((ρ_ F).inv.val.app (op U)) (tensorPt_leftUnitor_hom 𝒪 h𝒪 (op U) r x)).trans
    (rightUnitor_inv_eq_tensorPt 𝒪 h𝒪 (op U) (r • x))
  rw [comp_val_app_apply, comp_val_app_apply, comp_val_app_apply]
  refine Eq.trans ?_ hR.symm
  refine (congrArg (fun z ↦ (F ◁ evaluation 𝒪 h𝒪 F).val.app (op U)
    ((α_ F (dualSheaf 𝒪 h𝒪 F) F).hom.val.app (op U) z)) hL).trans ?_
  refine (map_sum (((F ◁ evaluation 𝒪 h𝒪 F).val.app (op U)).hom.comp
    ((α_ F (dualSheaf 𝒪 h𝒪 F) F).hom.val.app (op U)).hom) _ Finset.univ).trans ?_
  refine (Finset.sum_congr rfl fun i _ ↦
    whiskerLeft_evaluation_associator_tensorPt 𝒪 h𝒪 (r • c.e i) (c.lam i) x).trans ?_
  exact (tensorPt_sum_left 𝒪 h𝒪 (A := F) (B := 𝟙_ (SheafOfModules.{max u v} 𝒮)) (op U)
    Finset.univ (fun i ↦ dualEval (c.lam i) x • (r • c.e i)) (1 : (𝒮).obj.obj (op U))).symm.trans
    (congrArg (fun z ↦ tensorPt 𝒪 h𝒪 F (𝟙_ (SheafOfModules.{max u v} 𝒮)) (op U) z
      (1 : (𝒮).obj.obj (op U))) hsum)

variable {F} in
/-- Reassociating `μ ⊗ (r • f ⊗ λ)` and evaluating `μ` on `r • f` gives `(r * μ(f)) • λ`. -/
private lemma whiskerRight_evaluation_associator_tensorPt {U : C}
    (mu lam : (dualSheaf 𝒪 h𝒪 F).val.obj (op U)) (r : (𝒮).obj.obj (op U))
    (f : F.val.obj (op U)) :
    (MonoidalCategoryStruct.whiskerRight (self := Strict.monoidalCategoryStruct 𝒪 h𝒪)
        (evaluation 𝒪 h𝒪 F) (dualSheaf 𝒪 h𝒪 F)).val.app (op U)
        ((α_ (dualSheaf 𝒪 h𝒪 F) F (dualSheaf 𝒪 h𝒪 F)).inv.val.app (op U)
          (tensorPt 𝒪 h𝒪 (dualSheaf 𝒪 h𝒪 F) (F ⊗ dualSheaf 𝒪 h𝒪 F) (op U) mu
            (tensorPt 𝒪 h𝒪 F (dualSheaf 𝒪 h𝒪 F) (op U) (r • f) lam))) =
      tensorPt 𝒪 h𝒪 (𝟙_ (SheafOfModules.{max u v} 𝒮)) (dualSheaf 𝒪 h𝒪 F) (op U)
        (1 : (𝒮).obj.obj (op U)) ((r * dualEval mu f) • lam) := by
  have hev : dualEval mu (r • f) = r * dualEval mu f :=
    evalSection_smul_right 𝒪 F.val (SheafOfModules.unit 𝒮).val (op U) r mu f
  refine (congrArg ((MonoidalCategoryStruct.whiskerRight
    (self := Strict.monoidalCategoryStruct 𝒪 h𝒪) (evaluation 𝒪 h𝒪 F)
    (dualSheaf 𝒪 h𝒪 F)).val.app (op U)) (tensorPt_associator_inv 𝒪 h𝒪 (dualSheaf 𝒪 h𝒪 F) F
      (dualSheaf 𝒪 h𝒪 F) (op U) mu (r • f) lam)).trans ?_
  refine (tensorPt_whiskerRight 𝒪 h𝒪 (evaluation 𝒪 h𝒪 F) (op U) _ lam).trans ?_
  exact (congrArg (fun z : (𝟙_ (SheafOfModules.{max u v} 𝒮)).val.obj (op U) ↦
    tensorPt 𝒪 h𝒪 (𝟙_ (SheafOfModules.{max u v} 𝒮)) (dualSheaf 𝒪 h𝒪 F) (op U) z lam)
    ((evaluation_tensorPt 𝒪 h𝒪 F (op U) mu (r • f)).trans hev)).trans
    (tensorPt_unit_left 𝒪 h𝒪 (dualSheaf 𝒪 h𝒪 F) (op U) (r * dualEval mu f) lam)

/-- The first snake identity on a local pure tensor over an object with a finite dual basis: both
sides are `r • μ`, by `μ = ∑ i, μ(eᵢ) • λᵢ`. -/
lemma coevaluation_evaluation_tensorPt (U : C) {I' : Type*} [Fintype I']
    (c : FiniteDualBasis 𝒪 h𝒪 F U I') (mu : (dualSheaf 𝒪 h𝒪 F).val.obj (op U))
    (r : (𝒮).obj.obj (op U)) :
    (dualSheaf 𝒪 h𝒪 F ◁ coevaluation 𝒪 h𝒪 F hX b ≫
          (α_ (dualSheaf 𝒪 h𝒪 F) F (dualSheaf 𝒪 h𝒪 F)).inv ≫
          MonoidalCategoryStruct.whiskerRight (self := Strict.monoidalCategoryStruct 𝒪 h𝒪)
            (evaluation 𝒪 h𝒪 F) (dualSheaf 𝒪 h𝒪 F)).val.app (op U)
        (tensorPt 𝒪 h𝒪 (dualSheaf 𝒪 h𝒪 F) (𝟙_ (SheafOfModules.{max u v} 𝒮)) (op U) mu r)
      = ((ρ_ (dualSheaf 𝒪 h𝒪 F)).hom ≫ (λ_ (dualSheaf 𝒪 h𝒪 F)).inv).val.app (op U)
        (tensorPt 𝒪 h𝒪 (dualSheaf 𝒪 h𝒪 F) (𝟙_ (SheafOfModules.{max u v} 𝒮)) (op U) mu r) := by
  have hL := (tensorPt_whiskerLeft 𝒪 h𝒪 (coevaluation 𝒪 h𝒪 F hX b) (op U) mu r).trans
    ((congrArg (tensorPt 𝒪 h𝒪 (dualSheaf 𝒪 h𝒪 F) (F ⊗ dualSheaf 𝒪 h𝒪 F) (op U) mu)
      (coevaluation_app_eq_sum 𝒪 h𝒪 F hX b U c r)).trans
      (tensorPt_sum_right 𝒪 h𝒪 (op U) Finset.univ mu _))
  have hsum : ∑ i, (r * dualEval mu (c.e i)) • c.lam i = r • mu :=
    (Finset.sum_congr rfl fun i _ ↦ mul_smul r (dualEval mu (c.e i)) (c.lam i)).trans
      (Finset.smul_sum.symm.trans (congrArg (r • ·) (c.eq_sum_smul_lam 𝒪 h𝒪 mu)))
  have hR := (congrArg ((λ_ (dualSheaf 𝒪 h𝒪 F)).inv.val.app (op U))
    (tensorPt_rightUnitor_hom 𝒪 h𝒪 (op U) mu r)).trans
    (leftUnitor_inv_eq_tensorPt 𝒪 h𝒪 (op U) (r • mu))
  rw [comp_val_app_apply, comp_val_app_apply, comp_val_app_apply]
  refine Eq.trans ?_ hR.symm
  refine (congrArg (fun z ↦ (MonoidalCategoryStruct.whiskerRight
    (self := Strict.monoidalCategoryStruct 𝒪 h𝒪) (evaluation 𝒪 h𝒪 F)
    (dualSheaf 𝒪 h𝒪 F)).val.app (op U)
      ((α_ (dualSheaf 𝒪 h𝒪 F) F (dualSheaf 𝒪 h𝒪 F)).inv.val.app (op U) z)) hL).trans ?_
  refine (map_sum (((MonoidalCategoryStruct.whiskerRight
    (self := Strict.monoidalCategoryStruct 𝒪 h𝒪) (evaluation 𝒪 h𝒪 F)
    (dualSheaf 𝒪 h𝒪 F)).val.app (op U)).hom.comp
      ((α_ (dualSheaf 𝒪 h𝒪 F) F (dualSheaf 𝒪 h𝒪 F)).inv.val.app (op U)).hom) _ Finset.univ).trans ?_
  refine (Finset.sum_congr rfl fun i _ ↦
    whiskerRight_evaluation_associator_tensorPt 𝒪 h𝒪 mu (c.lam i) r (c.e i)).trans ?_
  exact (tensorPt_sum_right (A := 𝟙_ (SheafOfModules.{max u v} 𝒮)) 𝒪 h𝒪 (op U) Finset.univ
    (1 : (𝒮).obj.obj (op U)) (fun i ↦ (r * dualEval mu (c.e i)) • c.lam i)).symm.trans
    (congrArg (tensorPt 𝒪 h𝒪 (𝟙_ (SheafOfModules.{max u v} 𝒮)) (dualSheaf 𝒪 h𝒪 F) (op U)
      (1 : (𝒮).obj.obj (op U))) hsum)

end Snake

/-! ### From local pure tensors to morphisms -/

omit [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  [HasWeakSheafify J AddCommGrpCat.{max u v}] in
/-- A morphism of presheaves of modules into a sheaf is determined by its components over the
objects admitting a morphism into a member of a family covering the final object. -/
lemma presheaf_hom_ext_of_coversTop {K : Type*} {X : K → C} (hX : J.CoversTop X)
    {P : PresheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪).obj}
    {D : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)}
    (φ ψ : P ⟶ (SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪) ⋙
      PresheafOfModules.restrictScalars (𝟙
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj)).obj D)
    (h : ∀ (k : K) (W : C) (_ : W ⟶ X k) (t : P.obj (op W)),
      φ.app (op W) t = ψ.app (op W) t) : φ = ψ := by
  refine (PresheafOfModules.toPresheaf (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
    h𝒪).obj).map_injective
    (NatTrans.ext (funext fun V ↦ ?_))
  refine D.isSheaf.hom_ext (hX.cover V.unop) _ _ ?_
  rintro ⟨W, a, ⟨k, ⟨q⟩⟩⟩
  have hW : ((PresheafOfModules.toPresheaf
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj).map φ).app
        (op W)
      = ((PresheafOfModules.toPresheaf (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
        h𝒪).obj).map ψ).app
        (op W) := by
    ext t
    exact h k W q t
  exact (((PresheafOfModules.toPresheaf (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
    h𝒪).obj).map φ).naturality
      a.op).symm.trans
    ((congrArg (fun z ↦ ((PresheafOfModules.toPresheaf
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj).obj P).map a.op ≫ z)
          hW).trans
      (((PresheafOfModules.toPresheaf (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
        h𝒪).obj).map ψ).naturality
        a.op))

/-- Two morphisms out of a tensor product sheaf agree as soon as they agree on the local pure
tensors over the objects admitting a morphism into a member of a covering family. -/
lemma hom_ext_of_coversTop_tensorPt {K : Type*} {X : K → C} (hX : J.CoversTop X)
    {D : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)}
      (f g : A ⊗ B ⟶ D)
    (h : ∀ (k : K) (W : C) (_ : W ⟶ X k) (a : A.val.obj (op W)) (b : B.val.obj (op W)),
      f.val.app (op W) (tensorPt 𝒪 h𝒪 A B (op W) a b)
        = g.val.app (op W) (tensorPt 𝒪 h𝒪 A B (op W) a b)) : f = g := by
  refine Tensor.sheafification_hom_ext
    (presheaf_hom_ext_of_coversTop 𝒪 h𝒪 hX _ _ fun k W q t ↦ ?_)
  exact ConcreteCategory.congr_hom
    (ModuleCat.MonoidalCategory.tensor_ext fun a c ↦ h k W q a c) t

/-! ### The exact pairing -/

section Pairing

variable (F : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
  h𝒪))
  {K : Type*} {X : K → C} (hX : J.CoversTop X) {I : K → Type*} [∀ k, Fintype (I k)]
  (b : ∀ k, FiniteDualBasis 𝒪 h𝒪 F (X k) (I k))

/-- The first snake identity for the canonical evaluation and coevaluation. -/
theorem coevaluation_evaluation_dualSheaf :
    dualSheaf 𝒪 h𝒪 F ◁ coevaluation 𝒪 h𝒪 F hX b ≫
        (α_ (dualSheaf 𝒪 h𝒪 F) F (dualSheaf 𝒪 h𝒪 F)).inv ≫
        MonoidalCategoryStruct.whiskerRight
        (self := Strict.monoidalCategoryStruct 𝒪 h𝒪)
        (evaluation 𝒪 h𝒪 F) (dualSheaf 𝒪 h𝒪 F)
      = (ρ_ (dualSheaf 𝒪 h𝒪 F)).hom ≫ (λ_ (dualSheaf 𝒪 h𝒪 F)).inv :=
  hom_ext_of_coversTop_tensorPt 𝒪 h𝒪
    (A := dualSheaf 𝒪 h𝒪 F)
    (B := 𝟙_ (SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪)))
    (D := 𝟙_ (SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪)) ⊗ dualSheaf 𝒪 h𝒪 F)
    hX _ _ fun k W q mu r ↦
      coevaluation_evaluation_tensorPt 𝒪 h𝒪 F hX b W ((b k).restrict 𝒪 h𝒪 q) mu r

/-- The second snake identity for the canonical evaluation and coevaluation. -/
theorem evaluation_coevaluation_dualSheaf :
    coevaluation 𝒪 h𝒪 F hX b ▷ F ≫ (α_ F (dualSheaf 𝒪 h𝒪 F) F).hom ≫
        F ◁ evaluation 𝒪 h𝒪 F
      = (λ_ F).hom ≫ (ρ_ F).inv :=
  hom_ext_of_coversTop_tensorPt 𝒪 h𝒪
    (A := 𝟙_ (SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪))) (B := F)
    (D := F ⊗ 𝟙_ (SheafOfModules.{max u v}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)))
    hX _ _ fun k W q r x ↦
      evaluation_coevaluation_tensorPt 𝒪 h𝒪 F hX b W ((b k).restrict 𝒪 h𝒪 q) r x

/-- The dual sheaf is a left dual of `F`, with the canonical coevaluation and evaluation, for a
sheaf of modules carrying finite dual bases on a family covering the final object. -/
@[instance_reducible]
noncomputable def exactPairingDualSheaf : ExactPairing F (dualSheaf 𝒪 h𝒪 F) where
  coevaluation' := coevaluation 𝒪 h𝒪 F hX b
  evaluation' := evaluation 𝒪 h𝒪 F
  coevaluation_evaluation' := coevaluation_evaluation_dualSheaf 𝒪 h𝒪 F hX b
  evaluation_coevaluation' := evaluation_coevaluation_dualSheaf 𝒪 h𝒪 F hX b

end Pairing

section Retract

variable (F : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
  h𝒪))
  {K : Type*} {X : K → C} (hX : J.CoversTop X) {I : K → Type (max u v)}
  [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
  [∀ k, HasWeakSheafify (J.over (X k)) AddCommGrpCat.{max u v}]
  [∀ k, (J.over (X k)).WEqualsLocallyBijective AddCommGrpCat.{max u v}]

/-- A sheaf of modules which is locally a retract of a finite free one has its dual sheaf as a left
dual. -/
@[stacks 0FNV "the dual sheaf is a left dual", instance_reducible]
noncomputable def exactPairingDualSheafOfRetract
    (h : ∀ k, Retract (F.over (X k))
      (free (R := (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).over (X k)) (I
        k))) :
    ExactPairing F (dualSheaf 𝒪 h𝒪 F) :=
  exactPairingDualSheaf 𝒪 h𝒪 F hX fun k ↦ FiniteDualBasis.ofRetract 𝒪 h𝒪 (h k)

end Retract

end DCAG.SheafOfModules

end
