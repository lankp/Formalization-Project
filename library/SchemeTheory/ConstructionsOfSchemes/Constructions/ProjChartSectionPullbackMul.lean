/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartSectionPullbackMul.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.Categories.Monoidal.TensorPow
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartRatioPullback
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.PullbackUnitSection

/-!
# The pullback of a product of global sections of tensor powers

Let `j : Y' ⟶ Y` be a morphism of schemes and `L` an invertible `𝒪_Y`-module. A sufficient condition
for `j^*(s · t) = j^*s · j^*t`, for global sections `s` of `L ^⊗ n` and `t` of `L ^⊗ m`, in terms of
the comparison `(j^*L) ^⊗ n ≅ j^*(L ^⊗ n)`.

## Main results

* `DCAG.AlgebraicGeometry.ProjChartSectionPullback.pullbackNatTensorPowIso_inv`: The inverse of
  `DCAG.AlgebraicGeometry.ProjChartRatioPullback.pullbackNatTensorPowIso` is the comparison
  `DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso` of the integer tensor powers.
* `DCAG.AlgebraicGeometry.ProjChartSectionPullback.pullbackNatTensorPowIso_inv_zero`: In degree zero
  the comparison of the powers is the comparison of the structure sheaves.
* `DCAG.AlgebraicGeometry.ProjChartSectionPullback.secOf_pullSection`: The pullback of a global
  section of `L ^⊗ n`, as a morphism out of the monoidal unit, is the image under `j^*` of the
  section, preceded by `DCAG.PullbackUnitSection.unitPullback` and followed by the comparison of the
  powers.
* `DCAG.AlgebraicGeometry.ProjChartSectionPullback.pullSection_mulSections_of_mulMap`: The pullback
  of a product of global sections of tensor powers is the product of the pullbacks, if
  multiplication by the pullback of the first factor is the image under `j^*` of multiplication by
  this factor, up to the comparison of the powers.
* `DCAG.AlgebraicGeometry.ProjChartSectionPullback.mulMap_comp_pullbackNatTensorPowIso_inv` and
  `pullSection_mulSections_of_succ`: the pullback is multiplicative in all degrees, if a
  cotensorator for `j^*` gives the successor step of the comparison of the powers.

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace
open CategoryTheory.MonoidalCategory (tensorPow)
open DCAG.GradedSections (mul mulMap mul_def mulMap_zero mulMap_succ)
open DCAG.SectionProduct (globalSection)
open DCAG.AlgebraicGeometry.ProjChartFromRatios (secOf mulSections globalSection_secOf
  secOf_globalSection mulSections_globalSection)
open DCAG.AlgebraicGeometry.ProjChartRatioPullback (pullSection pullbackNatTensorPowIso)
open DCAG.PullbackUnitSection (unitPullback unitPullbackHom unitPullbackIso
  pullbackSectionHom_globalSection)
open DCAG.RelativeVeryAmple (pullbackTensorPowModuleIso)

universe v u w

namespace DCAG.AlgebraicGeometry.ProjChartSectionPullback

/-- A morphism with a retraction can be cancelled at the front of a composite. -/
private theorem cancel_front {E : Type w} [Category.{v} E] {A B C D : E} (p : A ⟶ B) (q : B ⟶ A)
    (hpq : p ≫ q = 𝟙 A) (g : A ⟶ C) (h : C ⟶ D) : p ≫ (q ≫ g) ≫ h = g ≫ h := by
  rw [Category.assoc, ← Category.assoc p, hpq, Category.id_comp]

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

attribute [local implicit_reducible] tensorPow

variable {Y Y' : Scheme.{u}} (j : Y' ⟶ Y) (L : Y.Modules)
  [DCAG.Ample.IsInvertibleModule Y L]

/-! ### The comparison of the powers, identified -/

/-- The inverse of `DCAG.AlgebraicGeometry.ProjChartRatioPullback.pullbackNatTensorPowIso` is the
comparison `DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso` of the integer tensor powers. -/
theorem pullbackNatTensorPowIso_inv (n : ℕ) :
    (pullbackNatTensorPowIso j L n).inv = (pullbackTensorPowModuleIso j L n).hom :=
  Eq.trans (Category.comp_id _)
    (Eq.trans (congrArg (fun z ↦ z ≫ (pullbackTensorPowModuleIso j L n).hom)
        ((Scheme.Modules.pullback j).map_id (tensorPow L n)))
      (Category.id_comp _))

/-- In degree zero the comparison of the powers is the comparison of the structure sheaves. -/
theorem pullbackNatTensorPowIso_inv_zero :
    (pullbackNatTensorPowIso j L 0).inv = unitPullbackHom j :=
  pullbackNatTensorPowIso_inv j L 0

/-! ### The pulled-back section as a morphism out of the unit -/

/-- The pullback of a global section of `L ^⊗ n`, as a morphism out of the monoidal unit, is the
image under `j^*` of the section, preceded by `DCAG.PullbackUnitSection.unitPullback` and followed
by the comparison of the powers. -/
theorem secOf_pullSection (n : ℕ) (x : Γ(tensorPow L n, ⊤)) :
    secOf ((Scheme.Modules.pullback j).obj L) (pullSection j L n x)
      = unitPullback j ≫ (Scheme.Modules.pullback j).map (secOf L x) ≫
          (pullbackNatTensorPowIso j L n).inv := by
  refine (DCAG.SectionRingGeometric.schemeGlobalSectionsAddEquiv Y'
    (tensorPow ((Scheme.Modules.pullback j).obj L) n)).symm_apply_eq.mpr ?_
  change pullSection j L n x = globalSection Y' _ _
  rw [← Category.assoc, DCAG.SectionProduct.globalSection_comp _ _ (unitPullback j ≫
      (Scheme.Modules.pullback j).map (secOf L x)) (pullbackNatTensorPowIso j L n).inv,
    ← pullbackSectionHom_globalSection j (tensorPow L n) (secOf L x), globalSection_secOf]
  rfl

/-! ### The reduction to one identity of morphisms -/

/-- A product of global sections of tensor powers is the global section of the product of the
morphisms out of the unit that they define. -/
private theorem mulSections_eq_globalSection_mul {X : Scheme.{u}} (M : X.Modules)
    {n m : ℕ} (s : Γ(tensorPow M n, ⊤)) (t : Γ(tensorPow M m, ⊤)) :
    mulSections M s t = globalSection X _ (mul (secOf M s) (secOf M t)) := by
  rw [← mulSections_globalSection, globalSection_secOf, globalSection_secOf]

/-- The pullback of a product of global sections of tensor powers is the product of the pullbacks,
if multiplication by the pullback of the first factor is the image under `j^*` of multiplication by
this factor, up to the comparison of the powers. -/
theorem pullSection_mulSections_of_mulMap {n m : ℕ} (s : Γ(tensorPow L n, ⊤))
    (t : Γ(tensorPow L m, ⊤))
    (hmul : (Scheme.Modules.pullback j).map (mulMap (secOf L s) m) ≫
          (pullbackNatTensorPowIso j L (n + m)).inv
        = (pullbackNatTensorPowIso j L m).inv ≫
          mulMap (secOf ((Scheme.Modules.pullback j).obj L) (pullSection j L n s)) m) :
    pullSection j L (n + m) (mulSections L s t)
      = mulSections ((Scheme.Modules.pullback j).obj L) (pullSection j L n s)
          (pullSection j L m t) := by
  have h2 : secOf L (mulSections L s t) = mul (secOf L s) (secOf L t) := by
    rw [mulSections_eq_globalSection_mul, secOf_globalSection]
  have hL : pullSection j L (n + m) (mulSections L s t)
      = globalSection Y' _ (secOf ((Scheme.Modules.pullback j).obj L)
          (pullSection j L (n + m) (mulSections L s t))) :=
    (globalSection_secOf _ _).symm
  rw [hL, mulSections_eq_globalSection_mul ((Scheme.Modules.pullback j).obj L),
    secOf_pullSection j L (n + m) (mulSections L s t), h2,
    secOf_pullSection j L m t, mul_def, mul_def, (Scheme.Modules.pullback j).map_comp]
  simp only [Category.assoc]
  rw [hmul]

/-! ### Degree zero in the second factor -/

/-- In degree zero, multiplication by the pullback of a section is the image under `j^*` of
multiplication by the section, up to the comparison of the powers. -/
theorem mulMap_comp_pullbackNatTensorPowIso_inv_zero {n : ℕ} (s : Γ(tensorPow L n, ⊤)) :
    (Scheme.Modules.pullback j).map (mulMap (secOf L s) 0) ≫
        (pullbackNatTensorPowIso j L (n + 0)).inv
      = (pullbackNatTensorPowIso j L 0).inv ≫
        mulMap (secOf ((Scheme.Modules.pullback j).obj L) (pullSection j L n s)) 0 := by
  rw [mulMap_zero, mulMap_zero, secOf_pullSection, pullbackNatTensorPowIso_inv_zero]
  exact (cancel_front (unitPullbackHom j) (unitPullback j)
    (unitPullbackIso j).hom_inv_id _ _).symm

/-! ### Every degree, from the successor recursion of the comparison -/

/-- Multiplication by the pullback of a section is the image under `j^*` of multiplication by the
section, up to the comparison of the powers and a cotensorator for `j^*`, natural in the first
variable, that gives the successor step of this comparison. -/
theorem mulMap_comp_pullbackNatTensorPowIso_inv
    (δ : (A : Y.Modules) → (Scheme.Modules.pullback j).obj (A ⊗ L) ⟶
      (Scheme.Modules.pullback j).obj A ⊗ (Scheme.Modules.pullback j).obj L)
    (hδ : ∀ {A A' : Y.Modules} (h : A ⟶ A'),
      (Scheme.Modules.pullback j).map (h ▷ L) ≫ δ A'
        = δ A ≫ ((Scheme.Modules.pullback j).map h ▷ (Scheme.Modules.pullback j).obj L))
    (hsucc : ∀ k : ℕ, (pullbackNatTensorPowIso j L (k + 1)).inv
      = δ (tensorPow L k) ≫ ((pullbackNatTensorPowIso j L k).inv ▷
          (Scheme.Modules.pullback j).obj L))
    {n : ℕ} (s : Γ(tensorPow L n, ⊤)) : ∀ m : ℕ,
    (Scheme.Modules.pullback j).map (mulMap (secOf L s) m) ≫
        (pullbackNatTensorPowIso j L (n + m)).inv
      = (pullbackNatTensorPowIso j L m).inv ≫
        mulMap (secOf ((Scheme.Modules.pullback j).obj L) (pullSection j L n s)) m
  | 0 => mulMap_comp_pullbackNatTensorPowIso_inv_zero j L s
  | m + 1 => by
      have ih := mulMap_comp_pullbackNatTensorPowIso_inv δ hδ hsucc s m
      change _ ≫ (pullbackNatTensorPowIso j L (n + m + 1)).inv = _
      rw [mulMap_succ, mulMap_succ, hsucc (n + m), hsucc m, ← Category.assoc,
        hδ (mulMap (secOf L s) m), Category.assoc, ← MonoidalCategory.comp_whiskerRight,
        ih, MonoidalCategory.comp_whiskerRight, Category.assoc]

/-- The pullback of a product of global sections of tensor powers is the product of the pullbacks,
if a cotensorator for `j^*`, natural in the first variable, gives the successor step of the
comparison of the powers. -/
theorem pullSection_mulSections_of_succ
    (δ : (A : Y.Modules) → (Scheme.Modules.pullback j).obj (A ⊗ L) ⟶
      (Scheme.Modules.pullback j).obj A ⊗ (Scheme.Modules.pullback j).obj L)
    (hδ : ∀ {A A' : Y.Modules} (h : A ⟶ A'),
      (Scheme.Modules.pullback j).map (h ▷ L) ≫ δ A'
        = δ A ≫ ((Scheme.Modules.pullback j).map h ▷ (Scheme.Modules.pullback j).obj L))
    (hsucc : ∀ k : ℕ, (pullbackNatTensorPowIso j L (k + 1)).inv
      = δ (tensorPow L k) ≫ ((pullbackNatTensorPowIso j L k).inv ▷
          (Scheme.Modules.pullback j).obj L))
    {n m : ℕ} (s : Γ(tensorPow L n, ⊤)) (t : Γ(tensorPow L m, ⊤)) :
    pullSection j L (n + m) (mulSections L s t)
      = mulSections ((Scheme.Modules.pullback j).obj L) (pullSection j L n s)
          (pullSection j L m t) :=
  pullSection_mulSections_of_mulMap j L s t
    (mulMap_comp_pullbackNatTensorPowIso_inv j L δ hδ hsucc s m)

end DCAG.AlgebraicGeometry.ProjChartSectionPullback
