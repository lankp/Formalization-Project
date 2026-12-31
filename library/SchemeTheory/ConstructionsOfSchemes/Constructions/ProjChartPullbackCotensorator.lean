/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartPullbackCotensorator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.Categories.Monoidal.TensorPow
public import Preliminaries.SheavesOfModules.TensorPowerAssoc.SheafOfModules
public import Preliminaries.SheavesOfModules.TensorSheafSpellingIso.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartSectionPullbackMul
public import SchemeTheory.PropertiesOfSchemes.SectionRingProjTheta.PowerCompareAgreement

/-!
# The cotensorator of an inverse image

Let `j : Y' ⟶ Y` be a morphism of schemes. The comparison `δ_{A,B} : j^*(A ⊗ B) ⟶ j^*A ⊗ j^*B`
([Stacks, Tag 01CD]) is natural in both variables. For an invertible `𝒪_Y`-module `L` it gives the
successor step of the comparison `(j^*L) ^⊗ n ≅ j^*(L ^⊗ n)`, so the pullback of global sections of
the powers of `L` is multiplicative.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjChartPullbackCotensorator.pullbackCotensorator`: The cotensorator
  `j^*(A ⊗ B) ⟶ j^*A ⊗ j^*B` for the monoidal structure of the tensor powers
  `CategoryTheory.MonoidalCategory.tensorPow`, from the comparison for the tensor product of sheaves
  of modules.

## Main results

* `DCAG.AlgebraicGeometry.ProjChartPullbackCotensorator.pullbackCotensorator_tensorHom`, and its two
  whiskered forms `..._whiskerRight` and `..._whiskerLeft`: the cotensorator is natural in both
  variables.
* `DCAG.AlgebraicGeometry.ProjChartPullbackCotensorator.pullbackPowIso_succ`: The comparison of the
  powers in degree `k + 1` is the cotensorator at `(L ^⊗ k, L)` followed by the comparison in degree
  `k` tensored with `j^*L`.
* `DCAG.AlgebraicGeometry.ProjChartPullbackCotensorator.pullbackNatTensorPowIso_inv_succ`: The
  inverse of the comparison of the powers in degree `k + 1` is the cotensorator at `(L ^⊗ k, L)`
  followed by that in degree `k` tensored with `j^*L`.
* `DCAG.AlgebraicGeometry.ProjChartPullbackCotensorator.pullSection_mulSections`: The pullback of a
  product of global sections of tensor powers is the product of the pullbacks.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open CategoryTheory.MonoidalCategory (tensorPow)
open DCAG.GradedSections (mulMap)
open DCAG.AmplePullbackPart1 (tensorIsoTensorModules)
open DCAG.RelativeVeryAmple (tensorModules pullbackTensorModulesIso pullbackTensorPowModuleIso)
open DCAG.Ample (tensorPowModule tensorPowModuleAddIso tensorPowModuleOneIso IsInvertibleModule)
open DCAG.AlgebraicGeometry.ProjChartRatioPullback (pullSection pullbackNatTensorPowIso)
open DCAG.AlgebraicGeometry.ProjChartFromRatios (secOf mulSections)
open DCAG.AlgebraicGeometry.ProjChartSectionPullback (pullbackNatTensorPowIso_inv)

universe u

namespace DCAG.AlgebraicGeometry.ProjChartPullbackCotensorator

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

attribute [local implicit_reducible] tensorPow
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
  PresheafOfModules.toPresheaf PresheafOfModulesOfCommRing.Monoidal.tensorObj
  TopCat.Sheaf TopCat.Presheaf.IsSheaf AlgebraicGeometry.SheafedSpace.sheaf

/-! ### The tensor product sheaf -/

/-- The tensor product of two morphisms of `𝒪_Z`-modules, on `DCAG.RelativeVeryAmple.tensorModules`.
-/
def tensorModulesMap (Z : Scheme.{u}) {A A' B B' : Z.Modules} (a : A ⟶ A') (b : B ⟶ B') :
    tensorModules Z A B ⟶ tensorModules Z A' B' :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨Z.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
      Z.presheaf (forget₂ CommRingCat RingCat)
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf Z)⟩).map a).app B ≫
    ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨Z.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
      Z.presheaf (forget₂ CommRingCat RingCat)
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf Z)⟩).obj A').map b

variable {Y Y' : Scheme.{u}} (j : Y' ⟶ Y)

/-- The isomorphism `j^*(A ⊗ B) ≅ j^*A ⊗ j^*B` ([Stacks, Tag 01CD]). -/
def pullbackTensorModules (A B : Y.Modules) :
    (Scheme.Modules.pullback j).obj (tensorModules Y A B) ≅
      tensorModules Y' ((Scheme.Modules.pullback j).obj A)
        ((Scheme.Modules.pullback j).obj B) :=
  pullbackTensorModulesIso j A B

/-- The comparison of the monoidal tensor product with the tensor product sheaf is natural in both
variables. -/
private theorem tensorIsoTensorModules_naturality (Z : Scheme.{u}) {A A' B B' : Z.Modules}
    (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ g) ≫ (tensorIsoTensorModules Z A' B').hom
      = (tensorIsoTensorModules Z A B).hom ≫ tensorModulesMap Z f g := by
  have comparison (A B : Z.Modules) : (tensorIsoTensorModules Z A B).hom =
      (DCAG.TensorSheafSpellingIso.monoidalTensorIso Z A B).hom :=
    congrArg Iso.hom (DCAG.SheafOfModules.Invertible.tensorIso_eq_tensorObjIso Z.presheaf
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf Z) A B)
  rw [comparison, comparison]
  exact DCAG.TensorSheafSpellingIso.monoidalTensorIso_naturality Z f g

/-- The same naturality read along the inverse comparison. -/
private theorem tensorIsoTensorModules_inv_naturality (Z : Scheme.{u}) {A A' B B' : Z.Modules}
    (f : A ⟶ A') (g : B ⟶ B') :
    (tensorIsoTensorModules Z A B).inv ≫ (f ⊗ₘ g)
      = tensorModulesMap Z f g ≫ (tensorIsoTensorModules Z A' B').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← tensorIsoTensorModules_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The isomorphism `j^*(A ⊗ B) ≅ j^*A ⊗ j^*B` is natural in both modules. -/
theorem pullbackTensorModules_naturality {A A' B B' : Y.Modules} (a : A ⟶ A') (b : B ⟶ B') :
    (Scheme.Modules.pullback j).map (tensorModulesMap Y a b) ≫ (pullbackTensorModules j A' B').hom
      = (pullbackTensorModules j A B).hom ≫
        tensorModulesMap Y' ((Scheme.Modules.pullback j).map a)
          ((Scheme.Modules.pullback j).map b) :=
  (DCAG.PullbackTensorIso.pullbackTensorIso j.toLRSHom.toShHom).hom.naturality
    (((a, b) : ((A, B) : Y.Modules × Y.Modules) ⟶ (A', B')))

/-! ### The cotensorator -/

/-- The cotensorator `j^*(A ⊗ B) ⟶ j^*A ⊗ j^*B` for the monoidal structure of the tensor powers
`CategoryTheory.MonoidalCategory.tensorPow`, from the comparison for the tensor product of sheaves
of modules ([Stacks, Tag 01CD]). -/
def pullbackCotensorator (A B : Y.Modules) :
    (Scheme.Modules.pullback j).obj (A ⊗ B) ⟶
      (Scheme.Modules.pullback j).obj A ⊗ (Scheme.Modules.pullback j).obj B :=
  (Scheme.Modules.pullback j).map (tensorIsoTensorModules Y A B).hom ≫
    (pullbackTensorModules j A B).hom ≫
      (tensorIsoTensorModules Y' ((Scheme.Modules.pullback j).obj A)
        ((Scheme.Modules.pullback j).obj B)).inv

/-- The cotensorator as a composite of three morphisms. -/
theorem pullbackCotensorator_eq (A B : Y.Modules) :
    pullbackCotensorator j A B
      = (Scheme.Modules.pullback j).map (tensorIsoTensorModules Y A B).hom ≫
        (pullbackTensorModules j A B).hom ≫
          (tensorIsoTensorModules Y' ((Scheme.Modules.pullback j).obj A)
            ((Scheme.Modules.pullback j).obj B)).inv := rfl

/-- The cotensorator is natural in both variables. -/
theorem pullbackCotensorator_tensorHom {A A' B B' : Y.Modules} (a : A ⟶ A') (b : B ⟶ B') :
    (Scheme.Modules.pullback j).map (a ⊗ₘ b) ≫ pullbackCotensorator j A' B'
      = pullbackCotensorator j A B ≫
        ((Scheme.Modules.pullback j).map a ⊗ₘ (Scheme.Modules.pullback j).map b) := by
  simp only [pullbackCotensorator, Category.assoc]
  rw [← Functor.map_comp_assoc, tensorIsoTensorModules_naturality, Functor.map_comp_assoc,
    reassoc_of% (pullbackTensorModules_naturality j a b), ← tensorIsoTensorModules_inv_naturality]

/-- The cotensorator is natural in the first variable. -/
theorem pullbackCotensorator_whiskerRight {A A' : Y.Modules} (h : A ⟶ A') (B : Y.Modules) :
    (Scheme.Modules.pullback j).map (h ▷ B) ≫ pullbackCotensorator j A' B
      = pullbackCotensorator j A B ≫
        ((Scheme.Modules.pullback j).map h ▷ (Scheme.Modules.pullback j).obj B) := by
  rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
    ← (Scheme.Modules.pullback j).map_id B, pullbackCotensorator_tensorHom]

/-- The cotensorator is natural in the second variable. -/
theorem pullbackCotensorator_whiskerLeft (A : Y.Modules) {B B' : Y.Modules} (k : B ⟶ B') :
    (Scheme.Modules.pullback j).map (A ◁ k) ≫ pullbackCotensorator j A B'
      = pullbackCotensorator j A B ≫
        ((Scheme.Modules.pullback j).obj A ◁ (Scheme.Modules.pullback j).map k) := by
  rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
    ← (Scheme.Modules.pullback j).map_id A, pullbackCotensorator_tensorHom]

/-! ### The successor step of the comparison of the tensor powers -/

variable (L : Y.Modules) [IsInvertibleModule Y L]

/-- The multiplication `L ^⊗ k ⊗ L ^⊗ 1 ≅ L ^⊗ (k + 1)` of the tensor powers, for
`DCAG.RelativeVeryAmple.tensorModules`. -/
def natTensorPowSuccIso (Z : Scheme.{u}) (M : Z.Modules) [IsInvertibleModule Z M] (k : ℕ) :
    tensorModules Z (tensorPow M k) (tensorPowModule Z M 1) ≅ tensorPow M (k + 1) :=
  tensorPowModuleAddIso Z M (k : ℤ) 1

/-- The multiplication in bidegree `(k, 1)` is the isomorphism `DCAG.Ample.tensorPowModuleOneIso` of
the first power with `M`, tensored with the `k`-th power. -/
private theorem tensorPowModuleAddIso_one (Z : Scheme.{u}) (M : Z.Modules)
    [IsInvertibleModule Z M] (k : ℕ) :
    tensorPowModuleAddIso Z M (k : ℤ) 1
      = (tensorIsoTensorModules Z (tensorPow M k) (tensorPowModule Z M 1)).symm ≪≫
        whiskerLeftIso (tensorPow M k) (tensorPowModuleOneIso Z M) :=
  congrArg (fun z ↦ (tensorIsoTensorModules Z (tensorPow M k)
      (tensorPowModule Z M 1)).symm ≪≫ z)
    (AlgebraicGeometry.SheafOfModules.tensorPowAddIso_one_right_natCast Z.presheaf
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf Z) M k)

/-- `natTensorPowSuccIso` in the forward direction. -/
theorem natTensorPowSuccIso_hom (Z : Scheme.{u}) (M : Z.Modules) [IsInvertibleModule Z M]
    (k : ℕ) :
    (natTensorPowSuccIso Z M k).hom
      = (tensorIsoTensorModules Z (tensorPow M k) (tensorPowModule Z M 1)).inv ≫
        (tensorPow M k ◁ (tensorPowModuleOneIso Z M).hom) :=
  congrArg Iso.hom (tensorPowModuleAddIso_one Z M k)

/-- `natTensorPowSuccIso` in the backward direction. -/
theorem natTensorPowSuccIso_inv (Z : Scheme.{u}) (M : Z.Modules) [IsInvertibleModule Z M]
    (k : ℕ) :
    (natTensorPowSuccIso Z M k).inv
      = (tensorPow M k ◁ (tensorPowModuleOneIso Z M).inv) ≫
        (tensorIsoTensorModules Z (tensorPow M k) (tensorPowModule Z M 1)).hom :=
  congrArg Iso.inv (tensorPowModuleAddIso_one Z M k)

/-- The comparison `j^*(L ^⊗ n) ≅ (j^*L) ^⊗ n` for the powers
`CategoryTheory.MonoidalCategory.tensorPow`. -/
def pullbackPowIso (n : ℕ) :
    (Scheme.Modules.pullback j).obj (tensorPow L n) ≅
      tensorPow ((Scheme.Modules.pullback j).obj L) n :=
  pullbackTensorPowModuleIso j L n

/-- The comparison of the powers is the inverse of
`DCAG.AlgebraicGeometry.ProjChartRatioPullback.pullbackNatTensorPowIso`, which is how the
pullback of a section is read. -/
theorem pullbackPowIso_hom (n : ℕ) :
    (pullbackPowIso j L n).hom = (pullbackNatTensorPowIso j L n).inv :=
  (pullbackNatTensorPowIso_inv j L n).symm

/-- The recursion for the comparison of the powers, with all transports of the exponent. -/
private theorem pullbackPowIso_hom_succ_literal (k : ℕ) :
    (pullbackPowIso j L (k + 1)).hom
      = (Scheme.Modules.pullback j).map
            ((DCAG.RelativeVeryAmple.tensorPowModuleCongr Y L
                (show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring)).hom ≫
              (tensorPowModuleAddIso Y L (k : ℤ) 1).inv) ≫
          (pullbackTensorModulesIso j (tensorPowModule Y L (k : ℤ))
            (tensorPowModule Y L 1)).hom ≫
            (DCAG.RelativeVeryAmple.tensorModulesMapIso Y' (pullbackPowIso j L k)
              ((Scheme.Modules.pullback j).mapIso (tensorPowModuleOneIso Y L) ≪≫
                (tensorPowModuleOneIso Y' ((Scheme.Modules.pullback j).obj L)).symm)).hom ≫
              (tensorPowModuleAddIso Y' ((Scheme.Modules.pullback j).obj L) (k : ℤ) 1).hom ≫
                (DCAG.RelativeVeryAmple.tensorPowModuleCongr Y'
                  ((Scheme.Modules.pullback j).obj L)
                  (show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring)).hom := rfl

/-- The recursion for the comparison of the powers, without the transports of the degree `k + 1`. -/
private theorem pullbackPowIso_hom_succ_aux (k : ℕ) :
    (pullbackPowIso j L (k + 1)).hom
      = (Scheme.Modules.pullback j).map (natTensorPowSuccIso Y L k).inv ≫
        (pullbackTensorModules j (tensorPow L k) (tensorPowModule Y L 1)).hom ≫
          tensorModulesMap Y' (pullbackPowIso j L k).hom
              ((Scheme.Modules.pullback j).map (tensorPowModuleOneIso Y L).hom ≫
                (tensorPowModuleOneIso Y' ((Scheme.Modules.pullback j).obj L)).inv) ≫
            (natTensorPowSuccIso Y' ((Scheme.Modules.pullback j).obj L) k).hom := by
  have hhead : (Scheme.Modules.pullback j).map
          ((DCAG.RelativeVeryAmple.tensorPowModuleCongr Y L
              (show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring)).hom ≫
            (tensorPowModuleAddIso Y L (k : ℤ) 1).inv)
        = (Scheme.Modules.pullback j).map (natTensorPowSuccIso Y L k).inv :=
    congrArg (Scheme.Modules.pullback j).map (Category.id_comp _)
  have htail : (tensorPowModuleAddIso Y' ((Scheme.Modules.pullback j).obj L) (k : ℤ) 1).hom ≫
          (DCAG.RelativeVeryAmple.tensorPowModuleCongr Y' ((Scheme.Modules.pullback j).obj L)
            (show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring)).hom
        = (natTensorPowSuccIso Y' ((Scheme.Modules.pullback j).obj L) k).hom :=
    Category.comp_id _
  refine (pullbackPowIso_hom_succ_literal j L k).trans ?_
  rw [hhead]
  exact congrArg (fun z ↦ (Scheme.Modules.pullback j).map (natTensorPowSuccIso Y L k).inv ≫
      (pullbackTensorModules j (tensorPow L k) (tensorPowModule Y L 1)).hom ≫
        tensorModulesMap Y' (pullbackPowIso j L k).hom
            ((Scheme.Modules.pullback j).map (tensorPowModuleOneIso Y L).hom ≫
              (tensorPowModuleOneIso Y' ((Scheme.Modules.pullback j).obj L)).inv) ≫ z) htail

/-- The comparison of the powers in degree `k + 1` is the cotensorator at `(L ^⊗ k, L)` followed by
the comparison in degree `k` tensored with `j^*L`. -/
theorem pullbackPowIso_succ (k : ℕ) :
    (pullbackPowIso j L (k + 1)).hom
      = pullbackCotensorator j (tensorPow L k) L ≫
        ((pullbackPowIso j L k).hom ▷ (Scheme.Modules.pullback j).obj L) := by
  rw [pullbackPowIso_hom_succ_aux, natTensorPowSuccIso_inv, natTensorPowSuccIso_hom,
    Functor.map_comp_assoc,
    ← reassoc_of% (tensorIsoTensorModules_inv_naturality Y' (pullbackPowIso j L k).hom
      ((Scheme.Modules.pullback j).map (tensorPowModuleOneIso Y L).hom ≫
        (tensorPowModuleOneIso Y' ((Scheme.Modules.pullback j).obj L)).inv)),
    ← reassoc_of% (pullbackCotensorator_eq j (tensorPow L k) (tensorPowModule Y L 1)),
    reassoc_of% (pullbackCotensorator_whiskerLeft j (tensorPow L k)
      (tensorPowModuleOneIso Y L).inv),
    ← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
    ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id]

/-- The inverse of the comparison of the powers in degree `k + 1` is the cotensorator at `(L ^⊗ k,
L)` followed by that in degree `k` tensored with `j^*L`. -/
theorem pullbackNatTensorPowIso_inv_succ (k : ℕ) :
    (pullbackNatTensorPowIso j L (k + 1)).inv
      = pullbackCotensorator j (tensorPow L k) L ≫
        ((pullbackNatTensorPowIso j L k).inv ▷ (Scheme.Modules.pullback j).obj L) := by
  rw [← pullbackPowIso_hom, ← pullbackPowIso_hom, pullbackPowIso_succ]

/-! ### Multiplicativity of the pullback of sections, unconditionally -/

/-- The pullback of a product of global sections of tensor powers is the product of the pullbacks.
-/
theorem pullSection_mulSections {n m : ℕ} (s : Γ(tensorPow L n, ⊤))
    (t : Γ(tensorPow L m, ⊤)) :
    pullSection j L (n + m) (mulSections L s t)
      = mulSections ((Scheme.Modules.pullback j).obj L) (pullSection j L n s)
          (pullSection j L m t) :=
  DCAG.AlgebraicGeometry.ProjChartSectionPullback.pullSection_mulSections_of_succ
    j L (fun A ↦ pullbackCotensorator j A L)
    (fun h ↦ pullbackCotensorator_whiskerRight j h L)
    (pullbackNatTensorPowIso_inv_succ j L) s t

end DCAG.AlgebraicGeometry.ProjChartPullbackCotensorator
