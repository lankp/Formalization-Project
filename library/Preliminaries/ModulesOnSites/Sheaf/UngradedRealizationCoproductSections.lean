/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UngradedRealizationCoproductSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.UngradedRealizationModuleDirectSum

/-!
# The module of a graded module as a coproduct, on sections
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u w

namespace DCAG

section DirectSumIota

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {ι : Type} [DecidableEq ι] (N : ι → SheafOfModules.{w} R) [HasCoproduct N]

/-- `sheafifyDirectSumIso` respects the inclusions. -/
theorem sheafification_map_inclHom_comp_sheafifyDirectSumIso_hom (i : ι) :
    (PresheafOfModules.sheafification (𝟙 R.obj)).map (inclHom (fun j ↦ (N j).val) i) ≫
        (sheafifyDirectSumIso N).hom =
      (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app (N i) ≫ Sigma.ι N i :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitOfPreserves (PresheafOfModules.sheafification (𝟙 R.obj))
      (directSumIsColimit fun j ↦ (N j).val))
    ((IsColimit.precomposeHomEquiv (sheafificationDirectSumComponentIso N) _).symm
      (colimit.isColimit (Discrete.functor N))) (Discrete.mk i)

/-- The inverse of `sheafifyDirectSumIso` respects the inclusions. -/
@[reassoc]
theorem counit_comp_sigma_ι_comp_sheafifyDirectSumIso_inv (i : ι) :
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app (N i) ≫
        Sigma.ι N i ≫ (sheafifyDirectSumIso N).inv =
      (PresheafOfModules.sheafification (𝟙 R.obj)).map (inclHom (fun j ↦ (N j).val) i) := by
  rw [← Category.assoc]
  exact (Iso.comp_inv_eq _).2 (sheafification_map_inclHom_comp_sheafifyDirectSumIso_hom N i).symm

end DirectSumIota

section Sheafify

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {M₀ : PresheafOfModules.{w} R.obj} {M : SheafOfModules.{w} R}

/-- `sheafifyHomOfPresheafHom c` extends `c`. -/
theorem sheafifyUnit_comp_sheafifyHomOfPresheafHom (c : M₀ ⟶ M.val) :
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app M₀ ≫
        (SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).map
          (sheafifyHomOfPresheafHom c) = c :=
  (PresheafOfModules.sheafificationAdjunction_homEquiv_apply (𝟙 R.obj)
      (sheafifyHomOfPresheafHom c)).trans
    ((PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj) (P := M₀) (F := M)).apply_symm_apply c)

/-- `sheafifyHomOfPresheafHom c` is `c` on sections of the presheaf. -/
theorem sheafifyHomOfPresheafHom_unit_apply (c : M₀ ⟶ M.val) (X : Cᵒᵖ) (z : M₀.obj X) :
    PresheafOfModules.Hom.app (sheafifyHomOfPresheafHom c).val X
        (PresheafOfModules.Hom.app
          ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app M₀) X z) =
      PresheafOfModules.Hom.app c X z :=
  PresheafOfModules.hom_congr_apply (sheafifyUnit_comp_sheafifyHomOfPresheafHom c) X z

end Sheafify

end DCAG

namespace SheafOfModules

open DCAG

namespace GradedModule

section Ungraded

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasSheafify J RingCat.{w}] [J.WEqualsLocallyBijective RingCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A : GradedAlgebra.{w, w} R} [A.IsCommutative] (M : GradedModule.{w, w, w} A)

/-- Sheaves of modules have coproducts indexed by `ℕ`. -/
local instance hasColimitsOfShapeDiscreteNat :
    HasColimitsOfShape (Discrete ℕ) (SheafOfModules.{w} R) :=
  haveI := PresheafOfModules.hasColimitsOfShape.{w} R.obj (Discrete ℕ)
  SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf R _

/-- `coprodDirectSumHom` on a homogeneous section is `ungradedIncl`. -/
theorem coprodDirectSumHom_of (U : Cᵒᵖ) (n : ℕ) (x : (M.piece (n : ℤ)).val.obj U) :
    PresheafOfModules.Hom.app M.coprodDirectSumHom U
        (DirectSum.of (fun i : ℕ ↦ ((M.piece (i : ℤ)).val.obj U : Type w)) n x) =
      M.ungradedIncl (n : ℤ) x := by
  rw [show PresheafOfModules.Hom.app M.coprodDirectSumHom U
        (DirectSum.of (fun i : ℕ ↦ ((M.piece (i : ℤ)).val.obj U : Type w)) n x) =
      PresheafOfModules.Hom.app
        (M.toPresheafGradedModule.directSumHom A.ungradedStructureMap
          (A.toPresheafGradedAlgebra.toTotalSheaf J) M.ungradedSheaf M.toUngradedSheaf
          (GradedModule.structureHom_comp_toTotalSheaf (A := A) (J := J))) U
        (DCAG.directSumNatToIntApp (fun m : ℤ ↦ (M.piece m).val) U
          (DirectSum.of _ n x)) from rfl,
    DCAG.directSumNatToIntApp_of]
  rfl

/-- `coprodIsoUngradedSheaf` respects the inclusions. -/
theorem counit_comp_sigma_ι_comp_coprodIsoUngradedSheaf_hom
    (hzero : ∀ n : ℤ, n < 0 → Limits.IsZero (M.piece n)) (n : ℕ) :
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app (M.piece (n : ℤ)) ≫
        Sigma.ι (fun i : ℕ ↦ M.piece (i : ℤ)) n ≫ (M.coprodIsoUngradedSheaf hzero).hom =
      (PresheafOfModules.sheafification (𝟙 R.obj)).map
          (DCAG.inclHom (fun i : ℕ ↦ (M.piece (i : ℤ)).val) n) ≫
        DCAG.sheafifyHomOfPresheafHom M.coprodDirectSumHom :=
  DCAG.counit_comp_sigma_ι_comp_sheafifyDirectSumIso_inv_assoc
    (fun i : ℕ ↦ M.piece (i : ℤ)) n
    (DCAG.sheafifyHomOfPresheafHom M.coprodDirectSumHom)

/-- `coprodIsoUngradedSheaf` takes a section of the `n`-th summand to its image under
`ungradedIncl`. -/
theorem coprodIsoUngradedSheaf_hom_sigma_ι
    (hzero : ∀ n : ℤ, n < 0 → Limits.IsZero (M.piece n)) (U : Cᵒᵖ) (n : ℕ)
    (x : (M.piece (n : ℤ)).val.obj U) :
    (M.coprodIsoUngradedSheaf hzero).hom.val.app U
        (PresheafOfModules.Hom.app
          (Sigma.ι (fun i : ℕ ↦ M.piece (i : ℤ)) n).val U x) =
      M.ungradedIncl (n : ℤ) x := by
  have hx : PresheafOfModules.Hom.app
      ((SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).map
        ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app
          (M.piece (n : ℤ)))) U
      (PresheafOfModules.Hom.app
        ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app
          ((M.piece (n : ℤ)).val)) U x) = x :=
    PresheafOfModules.hom_congr_apply
      ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).right_triangle_components
        (M.piece (n : ℤ))) U x
  refine Eq.trans (congrArg (fun y ↦ (M.coprodIsoUngradedSheaf hzero).hom.val.app U
    (PresheafOfModules.Hom.app (Sigma.ι (fun i : ℕ ↦ M.piece (i : ℤ)) n).val U y)) hx.symm) ?_
  refine Eq.trans (congrArg
    (fun f ↦ f.val.app U
      (PresheafOfModules.Hom.app
        ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app
          ((M.piece (n : ℤ)).val)) U x))
    (M.counit_comp_sigma_ι_comp_coprodIsoUngradedSheaf_hom hzero n)) ?_
  refine Eq.trans (congrArg
    (fun y ↦ PresheafOfModules.Hom.app
      (DCAG.sheafifyHomOfPresheafHom M.coprodDirectSumHom).val U y)
    (PresheafOfModules.unit_naturality_apply (α := 𝟙 R.obj)
      (DCAG.inclHom (fun i : ℕ ↦ (M.piece (i : ℤ)).val) n) U x)) ?_
  exact (DCAG.sheafifyHomOfPresheafHom_unit_apply M.coprodDirectSumHom U
    (DirectSum.of (fun i : ℕ ↦ ((M.piece (i : ℤ)).val.obj U : Type w)) n x)).trans
    (M.coprodDirectSumHom_of U n x)

/-- The product of homogeneous sections in the module is the graded one. -/
theorem ungradedIncl_smul_ungradedIncl (U : Cᵒᵖ) (i n : ℤ) (y : (A.piece i).val.obj U)
    (x : (M.piece n).val.obj U) :
    A.ungradedIncl i y • M.ungradedIncl n x = M.ungradedIncl (n + i) (M.smul n i U x y) :=
  ((M.toUngradedSheaf.app U).hom.map_smul (A.toPresheafGradedAlgebra.incl i y)
      (M.toPresheafGradedModule.incl n x)).symm.trans
    (congrArg (fun z ↦ M.toUngradedSheaf.app U z)
      (M.toPresheafGradedModule.incl_smul_incl i n y x))

/-- `ungradedIncl` respects equalities of degrees. -/
theorem ungradedIncl_eqToHom (U : Cᵒᵖ) {d d' : ℤ} (e : d = d') (z : (M.piece d).val.obj U) :
    M.ungradedIncl d' ((eqToHom (congrArg M.piece e)).val.app U z) = M.ungradedIncl d z := by
  subst e; rfl

/-- `coprodIsoUngradedSheaf` respects multiplication by homogeneous sections of the algebra. -/
theorem coprodIsoUngradedSheaf_hom_sigma_ι_smul
    (hzero : ∀ n : ℤ, n < 0 → Limits.IsZero (M.piece n)) (U : Cᵒᵖ) (k n m : ℕ)
    (hm : (n : ℤ) + (k : ℤ) = (m : ℤ)) (y : (A.piece (k : ℤ)).val.obj U)
    (x : (M.piece (n : ℤ)).val.obj U) :
    A.ungradedIncl (k : ℤ) y • M.ungradedIncl (n : ℤ) x =
      (M.coprodIsoUngradedSheaf hzero).hom.val.app U
        (PresheafOfModules.Hom.app (Sigma.ι (fun i : ℕ ↦ M.piece (i : ℤ)) m).val U
          ((eqToHom (congrArg M.piece hm)).val.app U (M.smul (n : ℤ) (k : ℤ) U x y))) := by
  rw [M.coprodIsoUngradedSheaf_hom_sigma_ι hzero U m
      ((eqToHom (congrArg M.piece hm)).val.app U (M.smul (n : ℤ) (k : ℤ) U x y)),
    M.ungradedIncl_eqToHom U hm (M.smul (n : ℤ) (k : ℤ) U x y),
    M.ungradedIncl_smul_ungradedIncl U (k : ℤ) (n : ℤ) y x]

end Ungraded

end GradedModule

end SheafOfModules
