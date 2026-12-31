/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GluedTwistAlgebra/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Glueing.OModuleBilinearGluing
public import SchemeTheory.ConstructionsOfSchemes.TwistDataConstruction.Absolute
public import SchemeTheory.ConstructionsOfSchemes.TwistGluedProduct.Comparison

/-!
# The product of sections of the glued twists over the affine opens of the base

Let `A` be a quasi-coherent graded algebra over a scheme `S`. The products and the units of the
twists on the `Proj A(U)`, for `U` affine, define local products and units on the glued twists, and
these are independent of `U` [Stacks, Tag 01NR].

## Main definitions

* `chartSections`: over an open which lies over an affine open `m`, the sections of the glued twist
  are the sections of the twist on `Proj A(m)`.
* `congrLocalBilinear`: the transport of a bilinear map over an open along isomorphisms of the three
  modules over this open.
* `pushLocalBilinear`: the direct image of a bilinear map of sheaves of modules, as a bilinear map
  over an open.
* `mulData`: the product of the glued twists over `m`, defined by the product on `Proj A(m)`.
* `oneData`: the unit of the glued twists over `m`, defined by the unit section on `Proj A(m)`.

## Main results

* `trans_mul`: the transition isomorphisms carry products to products.
* `trans_one`: the transition isomorphisms carry the unit section to the unit section.

## References

* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01MO](https://stacks.math.columbia.edu/tag/01MO)
* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ChartTransNonNested
open DCAG.AlgebraicGeometry.ChartTransRelativeProj
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists

namespace DCAG.AlgebraicGeometry.GluedTwistAlgebra

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-! ### The cover -/

/-- The inverse image in the relative `Proj` of an affine open of the base. -/
abbrev cover (m : S.affineOpens) : (relativeProj A).scheme.Opens :=
  (relativeProj A).toBase ⁻¹ᵁ (m.1 : S.Opens)

/-- The inverse images of the affine opens of the base cover the relative `Proj`. -/
theorem iSup_cover : (⨆ m : S.affineOpens, cover A m) = ⊤ :=
  RelativeProjTwistGlue.iSup_toBase_preimage_eq_top (relativeProj A)

/-! ### Sections of a glued twist -/

/-- The direct image on the relative `Proj` of the `n`-th twist on `Proj A(m)`, for an affine open
`m` of the base. -/
abbrev chartModule (n : ℤ) (m : S.affineOpens) :
    PresheafOfModules.{u} (relativeProj A).scheme.ringCatSheaf.obj :=
  pushforwardVal ((relativeProj A).chart (m.1 : S.Opens) m.2)
    (twistingSheaf (A.grading (m.1 : S.Opens)) n)

/-- Over an open which lies over an affine open `m`, the sections of the glued twist are the
sections of the twist on `Proj A(m)`. -/
def chartSections (n : ℤ) (m : S.affineOpens)
    {V : (relativeProj A).scheme.Opens} (hV : V ≤ cover A m) :
    (gluedTwist A n).val.obj (op V)
      ≃ₗ[(relativeProj A).scheme.ringCatSheaf.obj.obj (op V)]
      (chartModule A n m).obj (op V) :=
  SchemeModuleGlue.chartSectionsLinearEquiv
    (modelData A n).toChartGlueData.toOModuleGlueData m hV

/-- The isomorphisms `chartSections` commute with restriction. -/
theorem chartSections_resLE (n : ℤ) (m : S.affineOpens)
    {V W : (relativeProj A).scheme.Opens} (hV : V ≤ cover A m) (hWV : W ≤ V)
    (x : (gluedTwist A n).val.obj (op V)) :
    chartSections A n m (hWV.trans hV) ((gluedTwist A n).val.resLE hWV x)
      = (chartModule A n m).resLE hWV (chartSections A n m hV x) :=
  TopCat.Sheaf.GlueData.sectionsEquiv_map
    (modelData A n).toChartGlueData.toOModuleGlueData.toAddGlueData.toGlueData m hV hWV x

/-- The isomorphisms `chartSections` for two affine opens differ by the transition isomorphism. -/
theorem trans_chartSections (n : ℤ) (m l : S.affineOpens)
    {V : (relativeProj A).scheme.Opens} (hm : V ≤ cover A m) (hl : V ≤ cover A l)
    (x : (gluedTwist A n).val.obj (op V)) :
    (modelData A n).trans m l hm hl (chartSections A n m hm x)
      = chartSections A n l hl x :=
  TopCat.Sheaf.GlueData.trans_sectionsEquiv
    (modelData A n).toChartGlueData.toOModuleGlueData.toAddGlueData.toGlueData m l hm hl x

/-! ### Products of sections of the twists -/

/-- The restriction of the unit section of `𝒪(0)` is the unit section. -/
theorem map_absoluteTwistUnit {R : Type u} {σ : Type u} [CommRing R] [SetLike σ R]
    [AddSubgroupClass σ R] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {X Y : ((AlgebraicGeometry.Proj 𝒜).Opens)ᵒᵖ} (f : X ⟶ Y) :
    (twistingSheaf 𝒜 0).val.map f (absoluteTwistUnit 𝒜 X.unop) = absoluteTwistUnit 𝒜 Y.unop :=
  TwistDataConstruction.twist_ext 𝒜 fun x ↦
    (TwistDataConstruction.twistUnit_val 𝒜 (X := X) (f.unop x)).trans
      (TwistDataConstruction.twistUnit_val 𝒜 (X := Y) x).symm

/-! ### The transition isomorphisms -/

section Trans


/-- The inverse of `cmpGen` carries products to products. -/
theorem symm_cmpGen_mul
    (W U : S.Opens) (hW : IsAffineOpen W) (hU : IsAffineOpen U)
    (i j : ℤ) (hpre : (relativeProj A).toBase ⁻¹ᵁ W ≤ (relativeProj A).toBase ⁻¹ᵁ U)
    (V : (relativeProj A).scheme.Opens) (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W)
    (a : (pushforwardVal ((relativeProj A).chart W hW)
      (twistingSheaf (A.grading W) i)).obj (op V))
    (b : (pushforwardVal ((relativeProj A).chart W hW)
      (twistingSheaf (A.grading W) j)).obj (op V)) :
    ((cmpGen A W U hW hU (i + j) hpre).app V hV).symm
        (absoluteTwistProduct (A.grading W) i j ((relativeProj A).chart W hW ⁻¹ᵁ V) a b)
      = absoluteTwistProduct (A.grading U) i j ((relativeProj A).chart U hU ⁻¹ᵁ V)
          (((cmpGen A W U hW hU i hpre).app V hV).symm a)
          (((cmpGen A W U hW hU j hpre).app V hV).symm b) := by
  have key := TwistGluedProduct.cmpGen_mul A W U hW hU hpre i j V hV
    (((cmpGen A W U hW hU i hpre).app V hV).symm a)
    (((cmpGen A W U hW hU j hpre).app V hV).symm b)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at key
  exact ((cmpGen A W U hW hU (i + j) hpre).app V hV).injective
    ((LinearEquiv.apply_symm_apply _ _).trans key.symm)

/-- The inverse of `cmpGen` carries the unit section to the unit section. -/
theorem symm_cmpGen_one
    (W U : S.Opens) (hW : IsAffineOpen W) (hU : IsAffineOpen U)
    (hpre : (relativeProj A).toBase ⁻¹ᵁ W ≤ (relativeProj A).toBase ⁻¹ᵁ U)
    (V : (relativeProj A).scheme.Opens) (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W) :
    ((cmpGen A W U hW hU 0 hpre).app V hV).symm
        (absoluteTwistUnit (A.grading W) ((relativeProj A).chart W hW ⁻¹ᵁ V))
      = absoluteTwistUnit (A.grading U) ((relativeProj A).chart U hU ⁻¹ᵁ V) :=
  ((cmpGen A W U hW hU 0 hpre).app V hV).injective
    ((LinearEquiv.apply_symm_apply _ _).trans
      (TwistGluedProduct.cmpGen_one A W U hW hU hpre V hV).symm)

/-- The isomorphisms of the glueing data `modelData` are the `cmpGen`. -/
theorem modelData_cmp (n : ℤ) (r m : S.affineOpens) (hr : cover A r ≤ cover A m) :
    (modelData A n).cmp r m hr
      = cmpGen A (r.1 : S.Opens) (m.1 : S.Opens) r.2 m.2 n hr :=
  rfl

/-- The isomorphism from the twist on `Proj A(M)` to that on `Proj A(L)` through `Proj A(R)` carries
products to products. -/
theorem symm_comp_cmpGen_mul
    (R M L : S.Opens) (hR : IsAffineOpen R) (hM : IsAffineOpen M) (hL : IsAffineOpen L) (i j : ℤ)
    (hRM : (relativeProj A).toBase ⁻¹ᵁ R ≤ (relativeProj A).toBase ⁻¹ᵁ M)
    (hRL : (relativeProj A).toBase ⁻¹ᵁ R ≤ (relativeProj A).toBase ⁻¹ᵁ L)
    (V : (relativeProj A).scheme.Opens) (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ R)
    (a : (pushforwardVal ((relativeProj A).chart M hM)
      (twistingSheaf (A.grading M) i)).obj (op V))
    (b : (pushforwardVal ((relativeProj A).chart M hM)
      (twistingSheaf (A.grading M) j)).obj (op V)) :
    ((cmpGen A R L hR hL (i + j) hRL).app V hV).symm
        ((cmpGen A R M hR hM (i + j) hRM).app V hV
          (absoluteTwistProduct (A.grading M) i j ((relativeProj A).chart M hM ⁻¹ᵁ V) a b))
      = absoluteTwistProduct (A.grading L) i j ((relativeProj A).chart L hL ⁻¹ᵁ V)
          (((cmpGen A R L hR hL i hRL).app V hV).symm
            ((cmpGen A R M hR hM i hRM).app V hV a))
          (((cmpGen A R L hR hL j hRL).app V hV).symm
            ((cmpGen A R M hR hM j hRM).app V hV b)) := by
  rw [TwistGluedProduct.cmpGen_mul A R M hR hM hRM i j V hV a b]
  exact symm_cmpGen_mul A R L hR hL i j hRL V hV _ _

/-- The isomorphism from the twist on `Proj A(M)` to that on `Proj A(L)` through `Proj A(R)` carries
the unit section to the unit section. -/
theorem symm_comp_cmpGen_one
    (R M L : S.Opens) (hR : IsAffineOpen R) (hM : IsAffineOpen M) (hL : IsAffineOpen L)
    (hRM : (relativeProj A).toBase ⁻¹ᵁ R ≤ (relativeProj A).toBase ⁻¹ᵁ M)
    (hRL : (relativeProj A).toBase ⁻¹ᵁ R ≤ (relativeProj A).toBase ⁻¹ᵁ L)
    (V : (relativeProj A).scheme.Opens) (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ R) :
    ((cmpGen A R L hR hL 0 hRL).app V hV).symm
        ((cmpGen A R M hR hM 0 hRM).app V hV
          (absoluteTwistUnit (A.grading M) ((relativeProj A).chart M hM ⁻¹ᵁ V)))
      = absoluteTwistUnit (A.grading L) ((relativeProj A).chart L hL ⁻¹ᵁ V) := by
  rw [TwistGluedProduct.cmpGen_one A R M hR hM hRM V hV]
  exact symm_cmpGen_one A R L hR hL hRL V hV

/-- Over an affine open whose inverse image is contained in those of `m` and `l`, the transition
isomorphism is `cmpGen` for `m` followed by the inverse of `cmpGen` for `l`. -/
theorem trans_app_cmpGen (n : ℤ) (m l r : S.affineOpens) (hk : cover A r ≤ cover A m ⊓ cover A l)
    {V : (relativeProj A).scheme.Opens} (hr : V ≤ cover A r)
    (hm : V ≤ cover A m) (hl : V ≤ cover A l) (s : (chartModule A n m).obj (op V)) :
    (modelData A n).trans m l hm hl s
      = ((cmpGen A (r.1 : S.Opens) (l.1 : S.Opens) r.2 l.2 n
            (hk.trans inf_le_right)).app V hr).symm
          ((cmpGen A (r.1 : S.Opens) (m.1 : S.Opens) r.2 m.2 n
            (hk.trans inf_le_left)).app V hr s) := by
  refine Eq.trans ((modelData A n).trans_app_of_le m l hm hl r hk hr s) ?_
  exact congrArg₂
    (fun (e₁ : TopCat.Sheaf.LocalModuleEquiv (chartModule A n l) (chartModule A n r) (cover A r))
        (e₂ : TopCat.Sheaf.LocalModuleEquiv (chartModule A n m) (chartModule A n r)
          (cover A r)) ↦ ((e₁.app V hr).symm) (e₂.app V hr s))
    (modelData_cmp A n r l (hk.trans inf_le_right))
    (modelData_cmp A n r m (hk.trans inf_le_left))

/-- Over an affine open contained in `m` and `l`, the transition isomorphism carries products to
products. -/
theorem trans_mul_of_le (i j : ℤ) (m l r : S.affineOpens) (hrm : (r.1 : S.Opens) ≤ (m.1 : S.Opens))
    (hrl : (r.1 : S.Opens) ≤ (l.1 : S.Opens))
    {V : (relativeProj A).scheme.Opens} (hr : V ≤ cover A r)
    (hm : V ≤ cover A m) (hl : V ≤ cover A l)
    (a : (chartModule A i m).obj (op V)) (b : (chartModule A j m).obj (op V)) :
    (modelData A (i + j)).trans m l hm hl
        (absoluteTwistProduct (A.grading (m.1 : S.Opens)) i j
          ((relativeProj A).chart (m.1 : S.Opens) m.2 ⁻¹ᵁ V) a b)
      = absoluteTwistProduct (A.grading (l.1 : S.Opens)) i j
          ((relativeProj A).chart (l.1 : S.Opens) l.2 ⁻¹ᵁ V)
          ((modelData A i).trans m l hm hl a)
          ((modelData A j).trans m l hm hl b) := by
  have hk : cover A r ≤ cover A m ⊓ cover A l :=
    le_inf (Scheme.Hom.preimage_mono _ hrm) (Scheme.Hom.preimage_mono _ hrl)
  refine Eq.trans (trans_app_cmpGen A (i + j) m l r hk hr hm hl _) ?_
  refine Eq.trans (symm_comp_cmpGen_mul A (r.1 : S.Opens) (m.1 : S.Opens)
    (l.1 : S.Opens) r.2 m.2 l.2 i j (hk.trans inf_le_left) (hk.trans inf_le_right) V hr a b) ?_
  exact congrArg₂ (absoluteTwistProduct (A.grading (l.1 : S.Opens)) i j
      ((relativeProj A).chart (l.1 : S.Opens) l.2 ⁻¹ᵁ V))
    (trans_app_cmpGen A i m l r hk hr hm hl a).symm
    (trans_app_cmpGen A j m l r hk hr hm hl b).symm

/-- Over an affine open contained in `m` and `l`, the transition isomorphism carries the unit
section to the unit section. -/
theorem trans_one_of_le
    (m l r : S.affineOpens) (hrm : (r.1 : S.Opens) ≤ (m.1 : S.Opens))
    (hrl : (r.1 : S.Opens) ≤ (l.1 : S.Opens))
    {V : (relativeProj A).scheme.Opens} (hr : V ≤ cover A r)
    (hm : V ≤ cover A m) (hl : V ≤ cover A l) :
    (modelData A 0).trans m l hm hl
        (absoluteTwistUnit (A.grading (m.1 : S.Opens))
          ((relativeProj A).chart (m.1 : S.Opens) m.2 ⁻¹ᵁ V))
      = absoluteTwistUnit (A.grading (l.1 : S.Opens))
          ((relativeProj A).chart (l.1 : S.Opens) l.2 ⁻¹ᵁ V) := by
  have hk : cover A r ≤ cover A m ⊓ cover A l :=
    le_inf (Scheme.Hom.preimage_mono _ hrm) (Scheme.Hom.preimage_mono _ hrl)
  refine Eq.trans (trans_app_cmpGen A 0 m l r hk hr hm hl _) ?_
  exact symm_comp_cmpGen_one A (r.1 : S.Opens) (m.1 : S.Opens) (l.1 : S.Opens)
    r.2 m.2 l.2 (hk.trans inf_le_left) (hk.trans inf_le_right) V hr

/-- Two sections over an open which lies over `m` and `l` are equal if their restrictions to the
inverse images of the affine opens contained in `m` and `l` are. -/
private theorem eq_of_resLE_eq_of_le (n : ℤ) (m l : S.affineOpens)
    {V : (relativeProj A).scheme.Opens} (hm : V ≤ cover A m) (hl : V ≤ cover A l)
    (x y : (chartModule A n l).obj (op V))
    (h : ∀ r : S.affineOpens, (r.1 : S.Opens) ≤ (m.1 : S.Opens) → (r.1 : S.Opens) ≤ l.1 →
      (chartModule A n l).resLE (inf_le_left : V ⊓ cover A r ≤ V) x
        = (chartModule A n l).resLE (inf_le_left : V ⊓ cover A r ≤ V) y) : x = y :=
  TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf
    (isSheaf_pushChart A (l.1 : S.Opens) l.2 n)
    (fun r : {r : S.affineOpens // (r.1 : S.Opens) ≤ (m.1 : S.Opens) ⊓ (l.1 : S.Opens)} ↦
      V ⊓ cover A r.1) (fun _ ↦ inf_le_left)
    (TopCat.Sheaf.le_iSup_inf_of_le
      (le_iSup_preimage_inf A (m.1 : S.Opens) (l.1 : S.Opens) V hm hl))
    fun r ↦ h r.1 (r.2.trans inf_le_left) (r.2.trans inf_le_right)

/-- The transition isomorphisms carry products to products. -/
theorem trans_mul (i j : ℤ) (m l : S.affineOpens)
    {V : (relativeProj A).scheme.Opens} (hm : V ≤ cover A m) (hl : V ≤ cover A l)
    (a : (chartModule A i m).obj (op V)) (b : (chartModule A j m).obj (op V)) :
    (modelData A (i + j)).trans m l hm hl
        (absoluteTwistProduct (A.grading (m.1 : S.Opens)) i j
          ((relativeProj A).chart (m.1 : S.Opens) m.2 ⁻¹ᵁ V) a b)
      = absoluteTwistProduct (A.grading (l.1 : S.Opens)) i j
          ((relativeProj A).chart (l.1 : S.Opens) l.2 ⁻¹ᵁ V)
          ((modelData A i).trans m l hm hl a)
          ((modelData A j).trans m l hm hl b) := by
  refine eq_of_resLE_eq_of_le A (i + j) m l hm hl _ _ fun r hrm hrl ↦ ?_
  have h₀ : V ⊓ cover A r ≤ V := inf_le_left
  refine Eq.trans ((modelData A (i + j)).trans_map m l hm hl h₀ _).symm ?_
  refine Eq.trans (congrArg (fun z ↦ (modelData A (i + j)).trans m l
      (h₀.trans hm) (h₀.trans hl) z)
      (TwistGluedProduct.push_resLE_product (A.grading (m.1 : S.Opens))
        ((relativeProj A).chart (m.1 : S.Opens) m.2) i j h₀ a b)) ?_
  refine Eq.trans (trans_mul_of_le A i j m l r hrm hrl inf_le_right
    (h₀.trans hm) (h₀.trans hl) _ _) ?_
  refine Eq.trans ?_ (TwistGluedProduct.push_resLE_product (A.grading (l.1 : S.Opens))
      ((relativeProj A).chart (l.1 : S.Opens) l.2) i j h₀ _ _).symm
  exact congrArg₂ (absoluteTwistProduct (A.grading (l.1 : S.Opens)) i j
      ((relativeProj A).chart (l.1 : S.Opens) l.2 ⁻¹ᵁ (V ⊓ cover A r)))
    ((modelData A i).trans_map m l hm hl h₀ a)
    ((modelData A j).trans_map m l hm hl h₀ b)

/-- The transition isomorphisms carry the unit section to the unit section. -/
theorem trans_one (m l : S.affineOpens)
    {V : (relativeProj A).scheme.Opens} (hm : V ≤ cover A m) (hl : V ≤ cover A l) :
    (modelData A 0).trans m l hm hl
        (absoluteTwistUnit (A.grading (m.1 : S.Opens))
          ((relativeProj A).chart (m.1 : S.Opens) m.2 ⁻¹ᵁ V))
      = absoluteTwistUnit (A.grading (l.1 : S.Opens))
          ((relativeProj A).chart (l.1 : S.Opens) l.2 ⁻¹ᵁ V) := by
  refine eq_of_resLE_eq_of_le A 0 m l hm hl _ _ fun r hrm hrl ↦ ?_
  have h₀ : V ⊓ cover A r ≤ V := inf_le_left
  refine Eq.trans ((modelData A 0).trans_map m l hm hl h₀ _).symm ?_
  refine Eq.trans (congrArg (fun z ↦ (modelData A 0).trans m l
      (h₀.trans hm) (h₀.trans hl) z) (TwistGluedProduct.push_resLE_unit (A.grading (m.1 : S.Opens))
      ((relativeProj A).chart (m.1 : S.Opens) m.2) h₀)) ?_
  refine Eq.trans (trans_one_of_le A m l r hrm hrl inf_le_right
    (h₀.trans hm) (h₀.trans hl)) ?_
  exact (TwistGluedProduct.push_resLE_unit (A.grading (l.1 : S.Opens))
      ((relativeProj A).chart (l.1 : S.Opens) l.2) h₀).symm

end Trans

/-! ### Direct images and transport of local products -/

section Transport

variable {X Y : Scheme.{u}}

/-- The direct image of a bilinear map of sheaves of modules, as a bilinear map over an open. -/
def pushLocalBilinear (f : Y ⟶ X) {M N P : Y.Modules}
    (β : SheafOfModules.BilinearMap M N P) (T : X.Opens) :
    TopCat.Sheaf.LocalBilinearMap (pushforwardVal f M) (pushforwardVal f N)
      (pushforwardVal f P) T where
  app V _ := β.app (op (f ⁻¹ᵁ V))
  map_smul_left V _ r s t := β.map_smul_left (op (f ⁻¹ᵁ V)) (f.app V r) s t
  map_smul_right V _ r s t := β.map_smul_right (op (f ⁻¹ᵁ V)) (f.app V r) s t
  naturality _ hWV s t := TopCat.Sheaf.bilinear_app_resLE β (f.preimage_mono hWV) s t

/-- The direct image of a global section of a sheaf of modules, as a compatible family of sections
over an open. -/
def pushLocalSection (f : Y ⟶ X) {M : Y.Modules} (s : M.sections) (T : X.Opens) :
    TopCat.Sheaf.LocalSectionData (pushforwardVal f M) T where
  app V _ := s.eval (op (f ⁻¹ᵁ V))
  naturality _ hWV := PresheafOfModules.sections_property s (homOfLE (f.preimage_mono hWV)).op

variable {𝒪 : (Opens (X : TopCat.{u}))ᵒᵖ ⥤ RingCat.{u}}

/-- The transport of a bilinear map over an open along isomorphisms of the three modules over this
open. -/
def congrLocalBilinear {M N P M' N' P' : PresheafOfModules.{u} 𝒪} {T : Opens X}
    (eM : TopCat.Sheaf.LocalModuleEquiv M M' T) (eN : TopCat.Sheaf.LocalModuleEquiv N N' T)
    (eP : TopCat.Sheaf.LocalModuleEquiv P P' T)
    (g : TopCat.Sheaf.LocalBilinearMap M' N' P' T) :
    TopCat.Sheaf.LocalBilinearMap M N P T where
  app V hV :=
    AddMonoidHom.mk'
      (fun s ↦ AddMonoidHom.mk'
        (fun t ↦ (eP.app V hV).symm (g.app V hV (eM.app V hV s) (eN.app V hV t)))
        (fun t t' ↦
          (congrArg (eP.app V hV).symm
            ((congrArg (g.app V hV (eM.app V hV s)) (map_add (eN.app V hV) t t')).trans
              (g.app_add_right V hV _ _ _))).trans (map_add (eP.app V hV).symm _ _)))
      (fun s s' ↦ AddMonoidHom.ext fun t ↦
        (congrArg (eP.app V hV).symm
          ((congrArg (fun z ↦ g.app V hV z (eN.app V hV t)) (map_add (eM.app V hV) s s')).trans
            (g.app_add_left V hV _ _ _))).trans (map_add (eP.app V hV).symm _ _))
  map_smul_left V hV r s t :=
    (congrArg (eP.app V hV).symm
      ((congrArg (fun z ↦ g.app V hV z (eN.app V hV t)) (map_smul (eM.app V hV) r s)).trans
        (g.map_smul_left V hV r _ _))).trans (map_smul (eP.app V hV).symm r _)
  map_smul_right V hV r s t :=
    (congrArg (eP.app V hV).symm
      ((congrArg (g.app V hV (eM.app V hV s)) (map_smul (eN.app V hV) r t)).trans
        (g.map_smul_right V hV r _ _))).trans (map_smul (eP.app V hV).symm r _)
  naturality hV hWV s t :=
    (congrArg (eP.app _ (hWV.trans hV)).symm
      ((congrArg₂ (fun u v ↦ g.app _ (hWV.trans hV) u v)
          (eM.naturality hV hWV s) (eN.naturality hV hWV t)).trans
        (g.naturality hV hWV (eM.app _ hV s) (eN.app _ hV t)))).trans
      (eP.symm_naturality hV hWV (g.app _ hV (eM.app _ hV s) (eN.app _ hV t)))

/-- The transport of a compatible family of sections over an open along an isomorphism of modules
over this open. -/
def congrLocalSection {M M' : PresheafOfModules.{u} 𝒪} {T : Opens X}
    (eM : TopCat.Sheaf.LocalModuleEquiv M M' T) (d : TopCat.Sheaf.LocalSectionData M' T) :
    TopCat.Sheaf.LocalSectionData M T where
  app V hV := (eM.app V hV).symm (d.app V hV)
  naturality hV hWV :=
    (eM.symm_naturality hV hWV (d.app _ hV)).symm.trans
      (congrArg (eM.app _ (hWV.trans hV)).symm (d.naturality hV hWV))

end Transport

/-! ### The product on the direct images -/

/-- The product of sections of the twists on `Proj A(m)`, on the direct images. -/
def chartProd (i j : ℤ) (m : S.affineOpens) {V : (relativeProj A).scheme.Opens}
    (a : (chartModule A i m).obj (op V)) (b : (chartModule A j m).obj (op V)) :
    (chartModule A (i + j) m).obj (op V) :=
  TwistDataConstruction.twistProd (A.grading (m.1 : S.Opens)) i j
    (X := op ((relativeProj A).chart (m.1 : S.Opens) m.2 ⁻¹ᵁ V)) a b

/-- The unit section of `𝒪(0)` on `Proj A(m)`, as a section of the direct image. -/
def chartUnit (m : S.affineOpens) {V : (relativeProj A).scheme.Opens} :
    (chartModule A 0 m).obj (op V) :=
  TwistDataConstruction.twistUnit (A.grading (m.1 : S.Opens))
    (X := op ((relativeProj A).chart (m.1 : S.Opens) m.2 ⁻¹ᵁ V))

/-- The product of sections of the twists on `Proj A(m)` is associative. -/
theorem chartProd_heq_assoc (i j k : ℤ) (m : S.affineOpens)
    {V : (relativeProj A).scheme.Opens} (a : (chartModule A i m).obj (op V))
    (b : (chartModule A j m).obj (op V)) (c : (chartModule A k m).obj (op V)) :
    HEq (chartProd A (i + j) k m (chartProd A i j m a b) c)
      (chartProd A i (j + k) m a (chartProd A j k m b c)) :=
  TwistDataConstruction.twistProd_heq_assoc (A.grading (m.1 : S.Opens)) i j k a b c

/-- The unit section is a left unit for the product on `Proj A(m)`. -/
theorem chartProd_heq_one_mul (i : ℤ) (m : S.affineOpens)
    {V : (relativeProj A).scheme.Opens} (a : (chartModule A i m).obj (op V)) :
    HEq (chartProd A 0 i m (chartUnit A m) a) a :=
  TwistDataConstruction.twistProd_heq_one_mul (A.grading (m.1 : S.Opens)) i a

/-- The unit section is a right unit for the product on `Proj A(m)`. -/
theorem chartProd_heq_mul_one (i : ℤ) (m : S.affineOpens)
    {V : (relativeProj A).scheme.Opens} (a : (chartModule A i m).obj (op V)) :
    HEq (chartProd A i 0 m a (chartUnit A m)) a :=
  TwistDataConstruction.twistProd_heq_mul_one (A.grading (m.1 : S.Opens)) i a

/-! ### The glued twist over an affine open of the base -/

/-- The isomorphism over `m` of the glued twist with the direct image of the twist on `Proj A(m)`.
-/
def chartEquiv (n : ℤ) (m : S.affineOpens) :
    TopCat.Sheaf.LocalModuleEquiv (gluedTwist A n).val (chartModule A n m) (cover A m) where
  app _ hV := chartSections A n m hV
  naturality hV hWV x := chartSections_resLE A n m hV hWV x

/-- The map from the sections of the glued twist to those of the twist on `Proj A(m)`. -/
def toChart (n : ℤ) (m : S.affineOpens) {V : (relativeProj A).scheme.Opens} (hV : V ≤ cover A m)
    (x : (gluedTwist A n).val.obj (op V)) : (chartModule A n m).obj (op V) :=
  chartSections A n m hV x

/-- The map from the sections of the twist on `Proj A(m)` to those of the glued twist, inverse to
`toChart`. -/
def ofChart (n : ℤ) (m : S.affineOpens) {V : (relativeProj A).scheme.Opens} (hV : V ≤ cover A m)
    (a : (chartModule A n m).obj (op V)) : (gluedTwist A n).val.obj (op V) :=
  (chartSections A n m hV).symm a

/-- The composite of `ofChart` and `toChart` is the identity. -/
theorem toChart_ofChart (n : ℤ) (m : S.affineOpens)
    {V : (relativeProj A).scheme.Opens} (hV : V ≤ cover A m)
    (a : (chartModule A n m).obj (op V)) : toChart A n m hV (ofChart A n m hV a) = a :=
  LinearEquiv.apply_symm_apply _ _

/-- The composite of `toChart` and `ofChart` is the identity. -/
theorem ofChart_toChart (n : ℤ) (m : S.affineOpens)
    {V : (relativeProj A).scheme.Opens} (hV : V ≤ cover A m)
    (x : (gluedTwist A n).val.obj (op V)) : ofChart A n m hV (toChart A n m hV x) = x :=
  LinearEquiv.symm_apply_apply _ _

/-- The maps `toChart` for two affine opens differ by the transition isomorphism. -/
theorem trans_toChart (n : ℤ) (k l : S.affineOpens)
    {V : (relativeProj A).scheme.Opens} (hk : V ≤ cover A k) (hl : V ≤ cover A l)
    (x : (gluedTwist A n).val.obj (op V)) :
    (modelData A n).trans k l hk hl (toChart A n k hk x) = toChart A n l hl x :=
  trans_chartSections A n k l hk hl x

/-- The maps `ofChart` for two affine opens differ by the transition isomorphism. -/
theorem ofChart_trans (n : ℤ) (k l : S.affineOpens)
    {V : (relativeProj A).scheme.Opens} (hk : V ≤ cover A k) (hl : V ≤ cover A l)
    (z : (chartModule A n k).obj (op V)) :
    ofChart A n l hl ((modelData A n).trans k l hk hl z) = ofChart A n k hk z := by
  refine Eq.trans (congrArg (fun w ↦ ofChart A n l hl
      ((modelData A n).trans k l hk hl w)) (toChart_ofChart A n k hk z).symm) ?_
  exact Eq.trans (congrArg (ofChart A n l hl) (trans_toChart A n k l hk hl _))
    (ofChart_toChart A n l hl _)

/-! ### The local product and unit -/

section Algebra


/-- The product of the glued twists over `m`, defined by the product on `Proj A(m)`. -/
def mulData (i j : ℤ) (m : S.affineOpens) :
    TopCat.Sheaf.LocalBilinearMap (gluedTwist A i).val
      (gluedTwist A j).val (gluedTwist A (i + j)).val (cover A m) :=
  congrLocalBilinear (chartEquiv A i m) (chartEquiv A j m)
    (chartEquiv A (i + j) m)
    (pushLocalBilinear ((relativeProj A).chart (m.1 : S.Opens) m.2)
      (ProjConeTwist.twistMul (A.grading (m.1 : S.Opens)) i j) (cover A m))

/-- The unit of the glued twists over `m`, defined by the unit section on `Proj A(m)`. -/
def oneData (m : S.affineOpens) :
    TopCat.Sheaf.LocalSectionData (gluedTwist A 0).val (cover A m) :=
  congrLocalSection (chartEquiv A 0 m)
    (pushLocalSection ((relativeProj A).chart (m.1 : S.Opens) m.2)
      (ProjConeTwist.twistOne (A.grading (m.1 : S.Opens))) (cover A m))

end Algebra

end DCAG.AlgebraicGeometry.GluedTwistAlgebra

end
