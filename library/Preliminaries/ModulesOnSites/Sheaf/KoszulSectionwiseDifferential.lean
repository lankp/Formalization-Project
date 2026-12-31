/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/KoszulSectionwiseDifferential.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.ModulesOnSites.Sheaf.SectionwiseAlgebras
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.MoreOnAlgebra.Semilinear

/-!
# The Koszul differential on exterior powers of a presheaf of modules

## References

* [Stacks Project, Tag 0622](https://stacks.math.columbia.edu/tag/0622)
-/

@[expose] public section

open CategoryTheory Opposite
open scoped ExteriorAlgebra

universe v u w a

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- A linear functional `F(X) ⟶ O(X)` for each object `X`, compatible with restriction. -/
structure SectionwiseDual (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) where
  /-- The functional over an object of the site. -/
  app (X : Cᵒᵖ) : Module.Dual ((O ⋙ forget₂ CommRingCat RingCat).obj X) (F.obj X)
  /-- Compatibility with restriction: the functional of the smaller object computes the
  restriction of the scalar. -/
  naturality {X Y : Cᵒᵖ} (f : X ⟶ Y) (m : F.obj X) :
    ((O ⋙ forget₂ CommRingCat RingCat).map f).hom (app X m) = app Y (F.restrictₛₗ f m)

namespace SectionwiseDual

variable {F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)}

/-- The Koszul differential `⋀^{n+1} F(X) ⟶ ⋀^n F(X)` of a functional. -/
noncomputable def extPowKoszulDApp (θ : SectionwiseDual.{v, u, w, a} F) (n : ℕ) (X : Cᵒᵖ) :
    (extPow (n + 1) F).obj X →ₗ[(O ⋙ forget₂ _ RingCat).obj X] (extPow n F).obj X :=
  Koszul.d (θ.app X) n

/-- `extPowKoszulDApp` is contraction with the functional. -/
theorem extPowKoszulDApp_coe (θ : SectionwiseDual.{v, u, w, a} F) (n : ℕ) (X : Cᵒᵖ)
    (x : (extPow (n + 1) F).obj X) :
    ((extPowSections n F X (θ.extPowKoszulDApp n X x) :
          ⋀[(O ⋙ forget₂ _ RingCat).obj X]^n (F.obj X)) :
        ExteriorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) =
      Koszul.contraction (θ.app X)
        ((extPowSections (n + 1) F X x : ⋀[(O ⋙ forget₂ _ RingCat).obj X]^(n + 1) (F.obj X)) :
          ExteriorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) := rfl

/-- The Koszul differential `⋀^{n+1} F ⟶ ⋀^n F` of a functional. -/
noncomputable def extPowKoszulD (θ : SectionwiseDual.{v, u, w, a} F) (n : ℕ) :
    extPow (n + 1) F ⟶ extPow n F where
  app X := ModuleCat.ofHom (θ.extPowKoszulDApp n X)
  naturality f := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext
    (Koszul.mapₛₗ_contraction _ _ _ _ (fun m ↦ θ.naturality f m) _).symm)

/-- The exterior powers of `F`, zero in negative degrees. -/
noncomputable abbrev extPowFamily (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) :
    ℤ → PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat) :=
  DCAG.GradedAlgebra.extendFamily fun n : ℕ ↦ extPow n F

/-- The Koszul differential in all integer degrees. -/
noncomputable def extKoszulD (θ : SectionwiseDual.{v, u, w, a} F) :
    (n : ℤ) → (extPowFamily F n ⟶ extPowFamily F (n - 1))
  | Int.ofNat 0 => 0
  | Int.ofNat (m + 1) =>
      θ.extPowKoszulD m ≫
        eqToHom (congrArg (extPowFamily F)
          (show ((m : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) - 1 by lia))
  | Int.negSucc _ => 0

/-- A section of an exterior power as an element of the exterior algebra. -/
noncomputable def extCoe (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) :
    (n : ℤ) → (X : Cᵒᵖ) → (extPowFamily F n).obj X →
      ExteriorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)
  | Int.ofNat k, X => fun x ↦
      ((extPowSections k F X x : ⋀[(O ⋙ forget₂ _ RingCat).obj X]^k (F.obj X)) :
        ExteriorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X))
  | Int.negSucc _, _ => fun _ ↦ 0

/-- `extCoe` takes values in the exterior power of its degree. -/
theorem extCoe_mem (k : ℕ) (X : Cᵒᵖ) (x : (extPowFamily F ((k : ℕ) : ℤ)).obj X) :
    extCoe F ((k : ℕ) : ℤ) X x ∈ ⋀[(O ⋙ forget₂ _ RingCat).obj X]^k (F.obj X) :=
  Subtype.property (extPowSections k F X x)

/-- `extCoe` is zero in negative degrees. -/
private theorem extCoe_eq_zero_of_neg {n : ℤ} (hn : n < 0) (X : Cᵒᵖ)
    (x : (extPowFamily F n).obj X) : extCoe F n X x = 0 := by
  cases n with
  | ofNat k => exact absurd hn (Int.not_lt.2 (Int.natCast_nonneg k))
  | negSucc k => rfl

/-- `extCoe` is injective. -/
theorem extCoe_injective (n : ℤ) (X : Cᵒᵖ) : Function.Injective (extCoe F n X) := by
  match n with
  | Int.ofNat k => exact fun x y h ↦ Subtype.ext h
  | Int.negSucc k =>
    exact fun x y _ ↦ by
      rw [DCAG.GradedAlgebra.extendFamily_section_eq_zero (by lia : (Int.negSucc k) < 0) X x,
        DCAG.GradedAlgebra.extendFamily_section_eq_zero (by lia : (Int.negSucc k) < 0) X y]

/-- `extCoe` is additive. -/
theorem extCoe_add (n : ℤ) (X : Cᵒᵖ) (x y : (extPowFamily F n).obj X) :
    extCoe F n X (x + y) = extCoe F n X x + extCoe F n X y := by
  match n with
  | Int.ofNat _ => rfl
  | Int.negSucc _ => exact (add_zero 0).symm

/-- `extCoe` takes zero to zero. -/
theorem extCoe_zero (n : ℤ) (X : Cᵒᵖ) : extCoe F n X 0 = 0 := by
  match n with
  | Int.ofNat _ => rfl
  | Int.negSucc _ => rfl

/-- `extCoe` commutes with multiplication by integers. -/
theorem extCoe_zsmul (n : ℤ) (X : Cᵒᵖ) (c : ℤ) (x : (extPowFamily F n).obj X) :
    extCoe F n X (c • x) = c • extCoe F n X x := by
  match n with
  | Int.ofNat _ => rfl
  | Int.negSucc _ => exact (smul_zero c).symm

/-- `extCoe` respects equalities of degrees. -/
theorem extCoe_degCast {n m : ℤ} (h : n = m) (X : Cᵒᵖ) (x : (extPowFamily F n).obj X) :
    extCoe F m X
        (DCAG.degCast (F := fun q : ℤ ↦ ((extPowFamily F q).obj X : Type (max w a))) h x) =
      extCoe F n X x := by
  subst h; rfl

/-- `extCoe` respects the isomorphisms of equal degrees. -/
theorem extCoe_app_eqToHom {i j : ℤ} (h : i = j) (X : Cᵒᵖ) (y : (extPowFamily F i).obj X) :
    extCoe F j X (PresheafOfModules.Hom.app (eqToHom (congrArg (extPowFamily F) h)) X y) =
      extCoe F i X y := by
  subst h; rfl

/-- `extCoe` is multiplicative. -/
theorem extCoe_mul (n m : ℤ) (X : Cᵒᵖ) (x : (extPowFamily F n).obj X)
    (y : (extPowFamily F m).obj X) :
    extCoe F (n + m) X
        (((extPowGradedAlgebra F).extend.mul n m).app X x y) =
      extCoe F n X x * extCoe F m X y := by
  match n, m with
  | Int.ofNat k, Int.ofNat l => rfl
  | Int.ofNat k, Int.negSucc l =>
    rw [show (((extPowGradedAlgebra F).extend.mul (Int.ofNat k) (Int.negSucc l)).app X x y) = 0 from
        (extPowGradedAlgebra F).extendMul_app_eq_zero_of_neg_right _ (by lia) X x y,
      extCoe_zero, extCoe_eq_zero_of_neg (by lia : (Int.negSucc l) < 0) X y, mul_zero]
  | Int.negSucc k, m =>
    rw [show (((extPowGradedAlgebra F).extend.mul (Int.negSucc k) m).app X x y) = 0 from
        (extPowGradedAlgebra F).extendMul_app_eq_zero_of_neg_left (by lia) _ X x y,
      extCoe_zero, extCoe_eq_zero_of_neg (by lia : (Int.negSucc k) < 0) X x, zero_mul]

/-- The Koszul differential in positive degree is contraction with the functional. -/
theorem extCoe_extKoszulD_succ (θ : SectionwiseDual.{v, u, w, a} F) (m : ℕ) (X : Cᵒᵖ)
    (x : (extPow (m + 1) F).obj X) :
    extCoe F (((m + 1 : ℕ) : ℤ) - 1) X
        (PresheafOfModules.Hom.app (θ.extKoszulD ((m + 1 : ℕ) : ℤ)) X x) =
      Koszul.contraction (θ.app X) (extCoe F ((m + 1 : ℕ) : ℤ) X x) := by
  have hm : ((m : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) - 1 := by lia
  exact (extCoe_app_eqToHom hm X (θ.extPowKoszulDApp m X x)).trans
    (θ.extPowKoszulDApp_coe m X x)

/-- The Koszul differential is contraction with the functional. -/
theorem extCoe_extKoszulD (θ : SectionwiseDual.{v, u, w, a} F) (n : ℤ) (X : Cᵒᵖ)
    (x : (extPowFamily F n).obj X) :
    extCoe F (n - 1) X (PresheafOfModules.Hom.app (θ.extKoszulD n) X x) =
      Koszul.contraction (θ.app X) (extCoe F n X x) := by
  match n with
  | Int.ofNat 0 =>
    rw [show PresheafOfModules.Hom.app (θ.extKoszulD (Int.ofNat 0)) X x = 0 from rfl,
      extCoe_zero]
    exact (Koszul.contraction_eq_zero_of_mem_zero (θ.app X) (by
      exact (extPowSections 0 F X x).2)).symm
  | Int.ofNat (m + 1) => exact θ.extCoe_extKoszulD_succ m X x
  | Int.negSucc k =>
    rw [extCoe_eq_zero_of_neg (by lia : (Int.negSucc k) - 1 < 0), extCoe_eq_zero_of_neg
      (by lia : (Int.negSucc k) < 0), map_zero]

/-- The Koszul differential satisfies the graded Leibniz rule. -/
theorem extKoszulD_mul (θ : SectionwiseDual.{v, u, w, a} F) (n m : ℤ) (X : Cᵒᵖ)
    (x : (extPowFamily F n).obj X) (y : (extPowFamily F m).obj X) :
    PresheafOfModules.Hom.app (θ.extKoszulD (n + m)) X
        (((extPowGradedAlgebra F).extend.mul n m).app X x y) =
      DCAG.degCast (F := fun q : ℤ ↦ ((extPowFamily F q).obj X : Type (max w a)))
          (by ring : (n - 1) + m = n + m - 1)
          (((extPowGradedAlgebra F).extend.mul (n - 1) m).app X
            (PresheafOfModules.Hom.app (θ.extKoszulD n) X x) y) +
        (Int.negOnePow n : ℤ) •
          DCAG.degCast (F := fun q : ℤ ↦ ((extPowFamily F q).obj X : Type (max w a)))
            (by ring : n + (m - 1) = n + m - 1)
            (((extPowGradedAlgebra F).extend.mul n (m - 1)).app X x
              (PresheafOfModules.Hom.app (θ.extKoszulD m) X y)) := by
  refine extCoe_injective (n + m - 1) X ?_
  rw [extCoe_add, extCoe_zsmul, extCoe_degCast, extCoe_degCast, extCoe_mul, extCoe_mul,
    extCoe_extKoszulD, extCoe_extKoszulD, extCoe_extKoszulD, extCoe_mul]
  rcases lt_or_ge n 0 with hn | hn
  · rw [extCoe_eq_zero_of_neg hn]
    simp
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have hsign : ((Int.negOnePow (k : ℤ) : ℤ)) = (-1 : ℤ) ^ k := by
      rw [Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val]
      norm_num
    rw [Koszul.contraction_mul_of_mem (θ.app X) k (extCoe_mem k X x)]
    congr 1
    rw [hsign, ← Int.cast_smul_eq_zsmul ((O ⋙ forget₂ CommRingCat RingCat).obj X)]
    push_cast
    ring_nf

/-- The Koszul differential of a section `e` of degree one is `θ(e)`. -/
theorem extKoszulD_extPowGen (θ : SectionwiseDual.{v, u, w, a} F) (X : Cᵒᵖ) (e : F.obj X) :
    PresheafOfModules.Hom.app (θ.extKoszulD 1) X
        (PresheafOfModules.Hom.app (extPowGen F) X e) =
      θ.app X e • (extPowGradedAlgebra F).extend.one.eval X := by
  refine extCoe_injective ((1 : ℤ) - 1) X ?_
  refine (θ.extCoe_extKoszulD 1 X _).trans ?_
  exact (by
    rw [Koszul.contraction, CliffordAlgebra.contractLeft_ι, Algebra.algebraMap_eq_smul_one] :
    Koszul.contraction (θ.app X) (ExteriorAlgebra.ι _ e) = θ.app X e • 1)

/-- The Koszul differential squares to zero. -/
theorem extKoszulD_comp (θ : SectionwiseDual.{v, u, w, a} F) (n : ℤ) :
    θ.extKoszulD n ≫ θ.extKoszulD (n - 1) = 0 := by
  refine PresheafOfModules.hom_ext fun X ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  refine extCoe_injective (n - 1 - 1) X ?_
  refine (θ.extCoe_extKoszulD (n - 1) X _).trans ?_
  refine (congrArg _ (θ.extCoe_extKoszulD n X x)).trans ?_
  exact (CliffordAlgebra.contractLeft_contractLeft (θ.app X) (extCoe F n X x)).trans
    (extCoe_zero (n - 1 - 1) X).symm

end SectionwiseDual

end PresheafOfModules
