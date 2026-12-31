/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjEulerSequence/KoszulContraction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.RingedSpace.PrecedingIdealSections
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Defs
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.ModulesOnSites.Sheaf.KoszulSectionwiseDifferential
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerComparison

/-!
# Contraction of exterior powers of a sheaf of modules

## Main definitions

* `SheafOfModules.exteriorContraction`: the contraction `⋀^{n+1} M ⟶ ⋀^n M` of a morphism `φ : M ⟶
  𝒪`.

## Main results

* `SheafOfModules.extPowCmp_app_exteriorContraction_ιMulti`: the contraction of `s₀ ∧ ⋯ ∧ sₙ` is the
  alternating sum of the `φ(sₖ) • s₀ ∧ ⋯ ∧ ŝₖ ∧ ⋯ ∧ sₙ`.
* `SheafOfModules.exteriorContraction_comp_exteriorContraction`: the square of the contraction is
  zero.

## References

* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf Opposite TopologicalSpace
open scoped ExteriorAlgebra

universe v u w

/-! ### The two spellings of the module-level contraction -/

namespace exteriorPower

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- The contractions `exteriorPower.contraction` and `Koszul.d` agree. -/
theorem contraction_eq_koszulD (φ : Module.Dual R M) (n : ℕ) :
    contraction φ n = Koszul.d φ n := by
  refine linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  simp only [LinearMap.compAlternatingMap_apply]
  rw [contraction_ιMulti, DCAG.RegularSequence.koszulD_ιMulti]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul R ((-1 : ℤ) ^ (i : ℕ)), smul_smul]
  push_cast
  rfl

end exteriorPower

/-! ### The sectionwise functional of a morphism into the unit sheaf of modules -/

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  {M : SheafOfModules.{w} (toRingCat J Osharp)}

/-- The linear form on the sections over an object that a morphism into the structure sheaf gives.
-/
noncomputable def unitDualApp (φ : M ⟶ SheafOfModules.unit (toRingCat J Osharp)) (X : Cᵒᵖ) :
    Module.Dual ((Osharp.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj X) (M.val.obj X) :=
  (φ.val.app X).hom

/-- The linear forms on sections that a morphism into the structure sheaf gives. -/
noncomputable def unitDual (φ : M ⟶ SheafOfModules.unit (toRingCat J Osharp)) :
    PresheafOfModules.SectionwiseDual.{v, u, w, w} M.val where
  app X := unitDualApp φ X
  naturality f m := (PresheafOfModules.naturality_apply φ.val f m).symm

/-! ### The contraction -/

/-- The square of the contraction of the presheaf of exterior powers is zero. -/
theorem extPowKoszulD_comp_extPowKoszulD
    (φ : M ⟶ SheafOfModules.unit (toRingCat J Osharp)) (n : ℕ) :
    (unitDual φ).extPowKoszulD (n + 1) ≫ (unitDual φ).extPowKoszulD n = 0 := by
  refine PresheafOfModules.hom_ext fun X ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  refine Subtype.ext ?_
  refine Eq.trans ((unitDual φ).extPowKoszulDApp_coe n X _) ?_
  refine Eq.trans (congrArg (Koszul.contraction ((unitDual φ).app X))
    ((unitDual φ).extPowKoszulDApp_coe (n + 1) X x)) ?_
  exact CliffordAlgebra.contractLeft_contractLeft ((unitDual φ).app X) _

section Contraction

variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

variable (M)

/-- The contraction of the sheafification of the presheaf of exterior powers. -/
@[sga "7 XII 1.3.1" "more general"]
noncomputable def sectionwiseExteriorContraction
    (φ : M ⟶ SheafOfModules.unit (toRingCat J Osharp)) (n : ℕ) :
    (sectionwiseExteriorAlgebra J (𝟙 Osharp.obj) M.val).piece ((n + 1 : ℕ) : ℤ) ⟶
      (sectionwiseExteriorAlgebra J (𝟙 Osharp.obj) M.val).piece ((n : ℕ) : ℤ) :=
  (PresheafOfModules.sheafification (toRingCatMap J (𝟙 Osharp.obj))).map
    ((unitDual φ).extPowKoszulD n)

variable (A : GradedAlgebra.{w, w} (toRingCat J Osharp)) (gen : M ⟶ A.piece 1)
  (hA : GradedAlgebra.IsExteriorAlgebra A gen)
  (φ : M ⟶ SheafOfModules.unit (toRingCat J Osharp))

/-- The contraction `⋀^{n+1} M ⟶ ⋀^n M` of a morphism `φ : M ⟶ 𝒪`. -/
noncomputable def exteriorContraction (n : ℕ) :
    A.piece ((n + 1 : ℕ) : ℤ) ⟶ A.piece ((n : ℕ) : ℤ) :=
  (exteriorPieceIso M A gen hA ((n + 1 : ℕ) : ℤ)).inv ≫
    sectionwiseExteriorContraction M φ n ≫ (exteriorPieceIso M A gen hA ((n : ℕ) : ℤ)).hom

/-- On sections of the presheaf of exterior powers, `exteriorContraction` is the contraction. -/
theorem extPowCmp_app_exteriorContraction (n : ℕ) (X : Cᵒᵖ)
    (x : (PresheafOfModules.extPow (n + 1) M.val).obj X) :
    (exteriorContraction M A gen hA φ n).val.app X
        ((A.extPowCmp (hO := (toRingCat J Osharp).property) gen hA.1 (n + 1)).app X x) =
      (A.extPowCmp (hO := (toRingCat J Osharp).property) gen hA.1 n).app X
        (((unitDual φ).extPowKoszulD n).app X x) := by
  have hcmp : ∀ (k : ℕ) (y : (PresheafOfModules.extPow k M.val).obj X),
      (A.extPowCmp (hO := (toRingCat J Osharp).property) gen hA.1 k).app X y =
        (exteriorPieceIso M A gen hA (k : ℤ)).hom.val.app X
          (PresheafOfModules.Hom.app (PresheafOfModules.sheafifyUnit
            (toRingCatMap J (𝟙 Osharp.obj)) (PresheafOfModules.extPow k M.val)) X y) :=
    fun k y ↦ PresheafOfModules.hom_congr_apply
      (extPowCmp_eq_sheafifyUnit_comp M A gen hA.1 hA k) X y
  rw [hcmp, hcmp]
  exact congrArg (fun z ↦ (exteriorPieceIso M A gen hA ((n : ℕ) : ℤ)).hom.val.app X z)
    (Eq.trans (congrArg (fun z ↦ (sectionwiseExteriorContraction M φ n).val.app X z)
      (iso_inv_hom_app_apply (exteriorPieceIso M A gen hA ((n + 1 : ℕ) : ℤ)) X _))
      (PresheafOfModules.unit_naturality_apply ((unitDual φ).extPowKoszulD n) X x))

/-- The contraction of `s₀ ∧ ⋯ ∧ sₙ` is the alternating sum of the `φ(sₖ) • s₀ ∧ ⋯ ∧ ŝₖ ∧ ⋯ ∧ sₙ`.
-/
theorem extPowCmp_app_exteriorContraction_ιMulti (n : ℕ) (X : Cᵒᵖ)
    (s : Fin (n + 1) → M.val.obj X) :
    (exteriorContraction M A gen hA φ n).val.app X
        ((A.extPowCmp (hO := (toRingCat J Osharp).property) gen hA.1 (n + 1)).app X
          (exteriorPower.ιMulti
            ((Osharp.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj X) (n + 1) s)) =
      (A.extPowCmp (hO := (toRingCat J Osharp).property) gen hA.1 n).app X
        (∑ k : Fin (n + 1),
          ((-1 : (Osharp.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj X) ^ (k : ℕ) *
              unitDualApp φ X (s k)) •
            exteriorPower.ιMulti
              ((Osharp.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj X) n
              fun j ↦ s (k.succAbove j)) := by
  refine Eq.trans (extPowCmp_app_exteriorContraction M A gen hA φ n X _) ?_
  exact congrArg
    (fun z ↦ (A.extPowCmp (hO := (toRingCat J Osharp).property) gen hA.1 n).app X z)
    (DCAG.RegularSequence.koszulD_ιMulti ((unitDual φ).app X) n s)

/-- In degree one, the contraction of `s` is `φ(s)`. -/
theorem extPowCmp_app_exteriorContraction_one (X : Cᵒᵖ) (s : M.val.obj X) :
    (exteriorContraction M A gen hA φ 0).val.app X
        ((A.extPowCmp (hO := (toRingCat J Osharp).property) gen hA.1 1).app X
          (exteriorPower.ιMulti
            ((Osharp.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj X) 1 fun _ ↦ s)) =
      (A.extPowCmp (hO := (toRingCat J Osharp).property) gen hA.1 0).app X
        (unitDualApp φ X s •
          exteriorPower.ιMulti
            ((Osharp.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj X) 0 fun _ ↦ s) := by
  refine Eq.trans (extPowCmp_app_exteriorContraction_ιMulti M A gen hA φ 0 X fun _ ↦ s) ?_
  refine congrArg
    (fun z ↦ (A.extPowCmp (hO := (toRingCat J Osharp).property) gen hA.1 0).app X z) ?_
  refine Eq.trans (Fin.sum_univ_one _) ?_
  rw [Fin.val_zero, pow_zero, one_mul]

/-- The square of the contraction is zero. -/
theorem exteriorContraction_comp_exteriorContraction (n : ℕ) :
    exteriorContraction M A gen hA φ (n + 1) ≫ exteriorContraction M A gen hA φ n = 0 := by
  have hzero : (PresheafOfModules.sheafification (toRingCatMap J (𝟙 Osharp.obj))).map
      ((unitDual φ).extPowKoszulD (n + 1) ≫ (unitDual φ).extPowKoszulD n) = 0 :=
    Eq.trans (congrArg (fun f ↦ (PresheafOfModules.sheafification
        (toRingCatMap J (𝟙 Osharp.obj))).map f) (extPowKoszulD_comp_extPowKoszulD φ n))
      (Functor.map_zero _ _ _)
  have hsq : sectionwiseExteriorContraction M φ (n + 1) ≫ sectionwiseExteriorContraction M φ n
      = 0 :=
    Eq.trans ((PresheafOfModules.sheafification (toRingCatMap J (𝟙 Osharp.obj))).map_comp
      ((unitDual φ).extPowKoszulD (n + 1)) ((unitDual φ).extPowKoszulD n)).symm hzero
  rw [exteriorContraction, exteriorContraction, Category.assoc, Category.assoc,
    ← Category.assoc (exteriorPieceIso M A gen hA ((n + 1 : ℕ) : ℤ)).hom _ _,
    (exteriorPieceIso M A gen hA ((n + 1 : ℕ) : ℤ)).hom_inv_id, Category.id_comp,
    ← Category.assoc (sectionwiseExteriorContraction M φ (n + 1)) _ _, hsq, Limits.zero_comp,
    Limits.comp_zero]

end Contraction

end SheafOfModules

end
