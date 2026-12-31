/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GluedTwistSectionMap/Global.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Basis.ModuleHomOnBasis
public import SchemeTheory.ConstructionsOfSchemes.GluedTwistAlgebra.Basic
public import SchemeTheory.ConstructionsOfSchemes.GluedTwistSectionMap.Basic

/-!
# The map from a graded algebra to the direct image of the glued twists

Let `A` be a quasi-coherent graded algebra over a scheme `S`. The maps from the homogeneous sections
of `A` of degree `n` over the affine opens to the sections of the `n`-th glued twist commute with
restriction. So they define a morphism from `Aₙ` to the direct image of the glued twist [Stacks, Tag
01NR].

## Main definitions

* `psiGlued`: the morphism from `Aₙ` to the direct image of the `n`-th glued twist.
* `mkOfGradedAlgebra`: the twist datum of a graded algebra `B` whose homogeneous parts are the glued
  twists, for isomorphisms with the twisting sheaves compatible with products.

## Main results

* `gluedChartIso_inv_app`: on sections, the inverse of the isomorphism of the glued twist on `Proj
  A(U)` with `𝒪(n)` is the inverse of the bijection of sections of the gluing datum.
* `meetLoc_resTop_degreeSection`: over an affine open below `W ⊆ U`, the isomorphism of the twists
  carries the section of a homogeneous element `c ∈ A(U)` to the section of the restriction of `c`
  to `W`.
* `cmpGen_resTop_degreeSection`: for affine opens `W ⊆ U`, the isomorphism of the twists over the
  inverse image of `W` carries the section of a homogeneous element `c ∈ A(U)` to the section of the
  restriction of `c` to `W`.
* `trans_resTop_degreeSection`: for affine opens `l ⊆ m`, the transition isomorphism carries the
  section of a homogeneous element `c ∈ A(m)` to the section of the restriction of `c` to `l`.
* `gluedDegreeSection_resPiece`: the maps `gluedDegreeSection` commute with the restriction maps
  between affine opens.
* `psiGluedChart`: over an affine open `U`, `psiGlued` carries `a` to the section of the glued twist
  which corresponds to the global section of `𝒪(n)` on `Proj A(U)` defined by `a`.

## References

* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01MP](https://stacks.math.columbia.edu/tag/01MP)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ChartTransNonNested
open DCAG.AlgebraicGeometry.ChartTransRelativeProj
open DCAG.AlgebraicGeometry.NestedCocycleReduction
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists
open DCAG.AlgebraicGeometry.GluedTwistAlgebra
  (cover chartModule chartSections chartSections_resLE trans_chartSections modelData_cmp
    trans_app_cmpGen)

namespace DCAG.AlgebraicGeometry.GluedTwistSectionMap

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {S : Scheme.{u}} {A : SheafGradedAlgebra S}

/-- The morphism `Proj A(U) ⟶ Proj_S(A)` for an affine open `U` is an open immersion. -/
instance chartOI (A : SheafGradedAlgebra S) (m : S.affineOpens) :
    IsOpenImmersion ((relativeProj A).chart (m.1 : S.Opens) m.2) :=
  RelativeProjTwistGlue.isOpenImmersion_chart (relativeProj A) (m.1 : S.Opens) m.2

/-- The restriction of a global section of `𝒪(n)` on `Proj A(U)` to the inverse image of an open `W`
of the relative `Proj`. -/
abbrev chartResTop (A : SheafGradedAlgebra S) (n : ℤ) (m : S.affineOpens)
    (W : (relativeProj A).scheme.Opens)
    (t : (twistingSheaf (A.grading (m.1 : S.Opens)) n).val.obj (op ⊤)) :
    (chartModule A n m).obj (op W) :=
  resTop (A.grading (m.1 : S.Opens)) n ((relativeProj A).chart (m.1 : S.Opens) m.2 ⁻¹ᵁ W) t

/-! ### The isomorphism of the glued twist with `𝒪(n)` on sections -/

/-- The isomorphism of the glued twist on `Proj A(U)` with `𝒪(n)` is the one of the gluing datum. -/
theorem gluedChartIso_eq (n : ℤ) (m : S.affineOpens) :
    VeryAmpleTwist.gluedChartIso A n (m.1 : S.Opens) m.2
      = ChartTransRelativeProj.chartIso A n m (hchart := chartOI A m) :=
  rfl

/-- On sections, the inverse of the isomorphism of the glued twist on `Proj A(U)` with `𝒪(n)` is the
inverse of the bijection of sections of the gluing datum. -/
theorem gluedChartIso_inv_app (n : ℤ) (m : S.affineOpens)
    (V : (AlgebraicGeometry.Proj (A.grading (m.1 : S.Opens))).Opens)
    (a : (twistingSheaf (A.grading (m.1 : S.Opens)) n).val.obj (op V)) :
    (VeryAmpleTwist.gluedChartIso A n (m.1 : S.Opens) m.2).inv.val.app (op V) a
      = (SchemeModuleGlue.chartSectionEquiv (modelData A n).toChartGlueData m
          (hom_isOpenImmersion := chartOI A m)
          (RelativeProjTwistGlue.chart_image_top (relativeProj A) (m.1 : S.Opens) m.2).le
          V).symm a := by
  rw [gluedChartIso_eq]
  exact SchemeModuleGlue.chartIso_inv_app (modelData A n).toChartGlueData m
    (hom_isOpenImmersion := chartOI A m)
    (RelativeProjTwistGlue.chart_image_top (relativeProj A) (m.1 : S.Opens) m.2).le V a

/-- A global section `t` of `𝒪(n)` on `Proj A(U)` gives the section of the glued twist over the
image of `Proj A(U)` which corresponds to the restriction of `t`. -/
theorem restrictAppIso_chartSectionEquiv_top_symm (n : ℤ) (m : S.affineOpens)
    (hV : (relativeProj A).chart (m.1 : S.Opens) m.2 ''ᵁ
        (⊤ : (AlgebraicGeometry.Proj (A.grading (m.1 : S.Opens))).Opens) ≤ cover A m)
    (t : (twistingSheaf (A.grading (m.1 : S.Opens)) n).val.obj (op ⊤)) :
    (Scheme.Modules.restrictAppIso ((relativeProj A).chart (m.1 : S.Opens) m.2)
          (gluedTwist A n) ⊤).hom
        ((SchemeModuleGlue.chartSectionEquiv (modelData A n).toChartGlueData m
          (hom_isOpenImmersion := chartOI A m)
          (RelativeProjTwistGlue.chart_image_top (relativeProj A) (m.1 : S.Opens) m.2).le
          ⊤).symm t)
      = (chartSections A n m hV).symm (chartResTop A n m _ t) :=
  rfl

/-- The section of the glued twist defined by a global section `t` of `𝒪(n)` on `Proj A(U)` is the
one which corresponds to the restriction of `t`. -/
theorem gluedMapSection_top_eq (n : ℤ) (m : S.affineOpens)
    (hV : (relativeProj A).chart (m.1 : S.Opens) m.2 ''ᵁ
        (⊤ : (AlgebraicGeometry.Proj (A.grading (m.1 : S.Opens))).Opens) ≤ cover A m)
    (t : (twistingSheaf (A.grading (m.1 : S.Opens)) n).val.obj (op ⊤)) :
    gluedMapSection n (m.1 : S.Opens) m.2 ⊤ t
      = (chartSections A n m hV).symm (chartResTop A n m _ t) :=
  (congrArg (fun z ↦ (Scheme.Modules.restrictAppIso
        ((relativeProj A).chart (m.1 : S.Opens) m.2) (gluedTwist A n) ⊤).hom z)
    (gluedChartIso_inv_app n m ⊤ t)).trans
    (restrictAppIso_chartSectionEquiv_top_symm n m hV t)

/-- The section of the glued twist defined by a global section `t` of `𝒪(n)` on `Proj A(U)`
corresponds to the restriction of `t`. -/
theorem chartSections_gluedMapSection_top (n : ℤ) (m : S.affineOpens)
    (hV : (relativeProj A).chart (m.1 : S.Opens) m.2 ''ᵁ
        (⊤ : (AlgebraicGeometry.Proj (A.grading (m.1 : S.Opens))).Opens) ≤ cover A m)
    (t : (twistingSheaf (A.grading (m.1 : S.Opens)) n).val.obj (op ⊤)) :
    chartSections A n m hV (gluedMapSection n (m.1 : S.Opens) m.2 ⊤ t)
      = chartResTop A n m _ t :=
  (congrArg (chartSections A n m hV) (gluedMapSection_top_eq n m hV t)).trans
    (LinearEquiv.apply_symm_apply _ _)

/-! ### The isomorphisms of the twists on homogeneous elements -/

/-- The restriction of a global section to `V` and then to `V₀ ⊆ V` is its restriction to `V₀`. -/
theorem resLE_resTop (n : ℤ) (U : S.Opens) (hU : IsAffineOpen U)
    {V V₀ : (relativeProj A).scheme.Opens} (hV₀ : V₀ ≤ V)
    (t : (twistingSheaf (A.grading U) n).val.obj (op ⊤)) :
    (pushforwardVal ((relativeProj A).chart U hU) (twistingSheaf (A.grading U) n)).resLE hV₀
        (resTop (A.grading U) n ((relativeProj A).chart U hU ⁻¹ᵁ V) t)
      = resTop (A.grading U) n ((relativeProj A).chart U hU ⁻¹ᵁ V₀) t :=
  map_map_eq_map (twistingSheaf (A.grading U) n).val _ _ _ t

/-- For `W ⊆ V ⊆ U`, the global sections defined by the restriction of a homogeneous element to `W`,
directly and through `V`, are equal. -/
private theorem resTop_degreeSection_res_comp (k : ℕ) {W V U : S.Opens} (hWV : W ≤ V)
    (hVU : V ≤ U) (hW : IsAffineOpen W) (O : (relativeProj A).scheme.Opens)
    (c : (A.grading U) k) :
    resTop (A.grading W) (k : ℤ) ((relativeProj A).chart W hW ⁻¹ᵁ O)
        (degreeSection (A.grading W) k ⟨A.res (hWV.trans hVU) c, (A.res _).map_mem c.2⟩)
      = resTop (A.grading W) (k : ℤ) ((relativeProj A).chart W hW ⁻¹ᵁ O)
          (degreeSection (A.grading W) k ⟨A.res hWV (⟨A.res hVU c, (A.res hVU).map_mem c.2⟩ :
            (A.grading V) k), (A.res hWV).map_mem ((A.res hVU).map_mem c.2)⟩) :=
  congrArg (fun z : (A.grading W) k ↦
    resTop (A.grading W) (k : ℤ) ((relativeProj A).chart W hW ⁻¹ᵁ O) (degreeSection _ k z))
    (Subtype.ext (RingHom.congr_fun (A.resRingHom_comp hWV hVU) c.1))

/-- Over an affine open below `W ⊆ U`, the isomorphism of the twists carries the section of a
homogeneous element `c ∈ A(U)` to the section of the restriction of `c` to `W`. -/
theorem meetLoc_resTop_degreeSection (k : ℕ) (W U : S.Opens) (h : W ≤ U)
    (hW : IsAffineOpen W) (hU : IsAffineOpen U) (p : meetIndex W U) (c : (A.grading U) k)
    (V : (relativeProj A).scheme.Opens)
    (hVp : V ≤ (relativeProj A).toBase ⁻¹ᵁ (p.1.1 : S.Opens)) :
    (meetLoc A W U hW hU (k : ℤ) p).app V hVp
        (resTop (A.grading U) (k : ℤ) ((relativeProj A).chart U hU ⁻¹ᵁ V)
          (degreeSection (A.grading U) k c))
      = resTop (A.grading W) (k : ℤ) ((relativeProj A).chart W hW ⁻¹ᵁ V)
          (degreeSection (A.grading W) k ⟨A.res h c, (A.res h).map_mem c.2⟩) := by
  have hpW : (p.1.1 : S.Opens) ≤ W := p.2.trans inf_le_left
  have hpU : (p.1.1 : S.Opens) ≤ U := p.2.trans inf_le_right
  have h2 := cmpNested_resTop_degreeSection A (p.1.1 : S.Opens) U hpU p.1.2 hU k c V hVp
  have h3 := cmpNested_resTop_degreeSection A (p.1.1 : S.Opens) W hpW p.1.2 hW k
    ⟨A.res h c, (A.res h).map_mem c.2⟩ V hVp
  have h6 := h2.trans
    ((resTop_degreeSection_res_comp k hpW h p.1.2 V c).trans h3.symm)
  refine Eq.trans (congrArg (fun e : TopCat.Sheaf.LocalModuleEquiv
        (pushforwardVal ((relativeProj A).chart U hU) (twistingSheaf (A.grading U) (k : ℤ)))
        (pushforwardVal ((relativeProj A).chart W hW) (twistingSheaf (A.grading W) (k : ℤ)))
        ((relativeProj A).toBase ⁻¹ᵁ (p.1.1 : S.Opens)) ↦
      e.app V hVp (resTop (A.grading U) (k : ℤ) ((relativeProj A).chart U hU ⁻¹ᵁ V)
        (degreeSection (A.grading U) k c)))
    (meetLoc_eq A W U hW hU (k : ℤ) p hpW hpU)) ?_
  refine Eq.trans (modelPair_app
    (cmpNested A (p.1.1 : S.Opens) U hpU p.1.2 hU (k : ℤ))
    (cmpNested A (p.1.1 : S.Opens) W hpW p.1.2 hW (k : ℤ)) V hVp _) ?_
  refine Eq.trans (congrArg
    ((cmpNested A (p.1.1 : S.Opens) W hpW p.1.2 hW (k : ℤ)).app V hVp).symm h6) ?_
  exact LinearEquiv.symm_apply_apply _ _

/-- For affine opens `W ⊆ U`, the isomorphism of the twists over the inverse image of `W` carries
the section of a homogeneous element `c ∈ A(U)` to the section of the restriction of `c` to `W`. -/
theorem cmpGen_resTop_degreeSection (k : ℕ) (W U : S.Opens) (h : W ≤ U)
    (hW : IsAffineOpen W) (hU : IsAffineOpen U)
    (hpre : (relativeProj A).toBase ⁻¹ᵁ W ≤ (relativeProj A).toBase ⁻¹ᵁ U) (c : (A.grading U) k)
    (V : (relativeProj A).scheme.Opens) (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W) :
    (cmpGen A W U hW hU (k : ℤ) hpre).app V hV
        (resTop (A.grading U) (k : ℤ) ((relativeProj A).chart U hU ⁻¹ᵁ V)
          (degreeSection (A.grading U) k c))
      = resTop (A.grading W) (k : ℤ) ((relativeProj A).chart W hW ⁻¹ᵁ V)
          (degreeSection (A.grading W) k ⟨A.res h c, (A.res h).map_mem c.2⟩) := by
  refine TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf (isSheaf_pushChart A W hW (k : ℤ))
    (fun r : {r : S.affineOpens // (r.1 : S.Opens) ≤ W ⊓ U} ↦ V ⊓ cover A r.1)
    (fun _ ↦ inf_le_left)
    (TopCat.Sheaf.le_iSup_inf_of_le (le_iSup_preimage_inf A W U V hV (hV.trans hpre)))
    fun r ↦ ?_
  have hrW : (r.1.1 : S.Opens) ≤ W := r.2.trans inf_le_left
  have hrU : (r.1.1 : S.Opens) ≤ U := r.2.trans inf_le_right
  refine Eq.trans ((cmpGen A W U hW hU (k : ℤ) hpre).naturality hV inf_le_left _).symm ?_
  refine Eq.trans ?_ (resLE_resTop (k : ℤ) W hW (inf_le_left : V ⊓ cover A r.1 ≤ V)
    (degreeSection (A.grading W) k ⟨A.res h c, (A.res h).map_mem c.2⟩)).symm
  refine Eq.trans (congrArg ((cmpGen A W U hW hU (k : ℤ) hpre).app
      (V ⊓ cover A r.1) (inf_le_left.trans hV))
    (resLE_resTop (k : ℤ) U hU (inf_le_left : V ⊓ cover A r.1 ≤ V)
      (degreeSection (A.grading U) k c))) ?_
  refine Eq.trans (cmpGen_agreeOn_meetLoc A W U hW hU (k : ℤ) hpre r.1 hrW hrU
    (V ⊓ cover A r.1) (inf_le_left.trans hV) inf_le_right _) ?_
  exact meetLoc_resTop_degreeSection k W U h hW hU ⟨r.1, le_inf hrW hrU⟩ c
    (V ⊓ cover A r.1) inf_le_right

/-! ### The transition isomorphisms on homogeneous elements -/

/-- For affine opens `l ⊆ m`, the transition isomorphism carries the section of a homogeneous
element `c ∈ A(m)` to the section of the restriction of `c` to `l`. -/
theorem trans_resTop_degreeSection (k : ℕ)
    (m l : S.affineOpens) (hlm : (l.1 : S.Opens) ≤ (m.1 : S.Opens))
    (c : (A.grading (m.1 : S.Opens)) k) {V : (relativeProj A).scheme.Opens}
    (hm : V ≤ cover A m) (hl : V ≤ cover A l) :
    (modelData A (k : ℤ)).trans m l hm hl
        (resTop (A.grading (m.1 : S.Opens)) (k : ℤ)
          ((relativeProj A).chart (m.1 : S.Opens) m.2 ⁻¹ᵁ V)
          (degreeSection (A.grading (m.1 : S.Opens)) k c))
      = resTop (A.grading (l.1 : S.Opens)) (k : ℤ)
          ((relativeProj A).chart (l.1 : S.Opens) l.2 ⁻¹ᵁ V)
          (degreeSection (A.grading (l.1 : S.Opens)) k
            ⟨A.res hlm c, (A.res hlm).map_mem c.2⟩) := by
  refine TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf
    (isSheaf_pushChart A (l.1 : S.Opens) l.2 (k : ℤ))
    (fun r : {r : S.affineOpens // (r.1 : S.Opens) ≤ (l.1 : S.Opens) ⊓ (m.1 : S.Opens)} ↦
      V ⊓ cover A r.1) (fun _ ↦ inf_le_left)
    (TopCat.Sheaf.le_iSup_inf_of_le (le_iSup_preimage_inf A l.1 m.1 V hl hm)) fun r ↦ ?_
  have hrl : (r.1.1 : S.Opens) ≤ (l.1 : S.Opens) := r.2.trans inf_le_left
  have hrm : (r.1.1 : S.Opens) ≤ (m.1 : S.Opens) := r.2.trans inf_le_right
  have hk : cover A r.1 ≤ cover A m ⊓ cover A l :=
    le_inf (((relativeProj A).toBase).preimage_mono hrm)
      (((relativeProj A).toBase).preimage_mono hrl)
  refine ((modelData A (k : ℤ)).trans_map m l hm hl (inf_le_left : V ⊓ cover A r.1 ≤ V)
    _).symm.trans ?_
  refine Eq.trans ?_ (resLE_resTop (k : ℤ) l.1 l.2 (inf_le_left : V ⊓ cover A r.1 ≤ V)
    (degreeSection (A.grading l.1) k ⟨A.res hlm c, (A.res hlm).map_mem c.2⟩)).symm
  refine Eq.trans (congrArg ((modelData A (k : ℤ)).trans m l
      (inf_le_left.trans hm) (inf_le_left.trans hl))
    (resLE_resTop (k : ℤ) (m.1 : S.Opens) m.2 (inf_le_left : V ⊓ cover A r.1 ≤ V)
      (degreeSection (A.grading (m.1 : S.Opens)) k c))) ?_
  refine Eq.trans (trans_app_cmpGen A (k : ℤ) m l r.1 hk inf_le_right
    (inf_le_left.trans hm) (inf_le_left.trans hl) _) ?_
  refine Eq.trans (congrArg
    ((cmpGen A (r.1.1 : S.Opens) (l.1 : S.Opens) r.1.2 l.2 (k : ℤ)
      (hk.trans inf_le_right)).app (V ⊓ cover A r.1) inf_le_right).symm
    ((cmpGen_resTop_degreeSection k (r.1.1 : S.Opens) (m.1 : S.Opens) hrm r.1.2 m.2
        (hk.trans inf_le_left) c (V ⊓ cover A r.1) inf_le_right).trans
      ((resTop_degreeSection_res_comp k hrl hlm r.1.2 (V ⊓ cover A r.1) c).trans
        (cmpGen_resTop_degreeSection k (r.1.1 : S.Opens) (l.1 : S.Opens) hrl r.1.2 l.2
          (hk.trans inf_le_right) _ (V ⊓ cover A r.1) inf_le_right).symm))) ?_
  exact LinearEquiv.symm_apply_apply _ _

/-! ### The sections of the glued twist defined by homogeneous elements -/

/-- Transport along an equality of opens is compatible with the isomorphism between sections of the
glued twist and sections of `𝒪(n)`. -/
theorem chartSections_pushTransport (n : ℤ)
    (m : S.affineOpens) {W : (relativeProj A).scheme.Opens} (hW : W = cover A m)
    (hV : W ≤ cover A m) (z : (gluedTwist A n).val.obj (op W))
    (t : (twistingSheaf (A.grading (m.1 : S.Opens)) n).val.obj (op ⊤))
    (hcs : chartSections A n m hV z = chartResTop A n m W t) :
    chartSections A n m (le_refl (cover A m))
        (pushTransport (gluedTwist A n) (m.1 : S.Opens) hW z)
      = chartResTop A n m (cover A m) t := by
  cases hW
  exact hcs

/-- The section `gluedDegreeSection` is the section of the direct image which corresponds to the
global section of `𝒪(n)` on `Proj A(U)` defined by `a`. -/
theorem gluedDegreeSection_eq (n : ℕ) (m : S.affineOpens) (a : A.sectionPieces (m.1 : S.Opens) n) :
    gluedDegreeSection A n (m.1 : S.Opens) m.2 a
      = pushTransport (gluedTwist A (n : ℤ)) (m.1 : S.Opens)
          (RelativeProjTwistGlue.chart_image_top (relativeProj A) (m.1 : S.Opens) m.2)
          (gluedMapSection (n : ℤ) (m.1 : S.Opens) m.2 ⊤
            (degreeSection (A.grading (m.1 : S.Opens)) n
              ⟨DirectSum.of (A.sectionPieces (m.1 : S.Opens)) n a,
                A.of_mem_grading (m.1 : S.Opens) a⟩)) :=
  rfl

/-- The section `gluedDegreeSection` corresponds to the restriction of the global section of `𝒪(n)`
on `Proj A(U)` defined by `a`. -/
theorem chartSections_gluedDegreeSection (n : ℕ)
    (m : S.affineOpens) (a : A.sectionPieces (m.1 : S.Opens) n) :
    chartSections A (n : ℤ) m (le_refl (cover A m))
        (gluedDegreeSection A n (m.1 : S.Opens) m.2 a)
      = chartResTop A (n : ℤ) m (cover A m)
          (degreeSection (A.grading (m.1 : S.Opens)) n
            ⟨DirectSum.of (A.sectionPieces (m.1 : S.Opens)) n a,
              A.of_mem_grading (m.1 : S.Opens) a⟩) :=
  (congrArg (chartSections A (n : ℤ) m (le_refl (cover A m)))
      (gluedDegreeSection_eq n m a)).trans
    (chartSections_pushTransport (n : ℤ) m
      (RelativeProjTwistGlue.chart_image_top (relativeProj A) (m.1 : S.Opens) m.2)
      (RelativeProjTwistGlue.chart_image_top (relativeProj A) (m.1 : S.Opens) m.2).le _ _
      (chartSections_gluedMapSection_top (n : ℤ) m
        (RelativeProjTwistGlue.chart_image_top (relativeProj A) (m.1 : S.Opens) m.2).le _))

/-- The restriction maps of the direct image are the restriction maps between the inverse images. -/
theorem pushforward_presheaf_map_eq_resLE (M : (relativeProj A).scheme.Modules)
    {U U' : S.Opens} (h : U' ≤ U)
    (hcov : (relativeProj A).toBase ⁻¹ᵁ U' ≤ (relativeProj A).toBase ⁻¹ᵁ U)
    (z : M.val.obj (op ((relativeProj A).toBase ⁻¹ᵁ U))) :
    ((Scheme.Modules.pushforward (relativeProj A).toBase).obj M).presheaf.map (homOfLE h).op z
      = M.val.resLE hcov z := by
  rw [Scheme.Modules.pushforward_obj_presheaf_map]
  exact map_eq_map M.val _ _ z

/-! ### Restriction -/

/-- For affine opens `l ⊆ m`, the restriction to `l` of a section of the glued twist over `m`
corresponds, on `Proj A(l)`, to the image of its restriction under the transition isomorphism. -/
private theorem chartSections_pushforward_map (n : ℤ)
    (m l : S.affineOpens) (h : (l.1 : S.Opens) ≤ (m.1 : S.Opens)) (hcov : cover A l ≤ cover A m)
    (x : (gluedTwist A n).val.obj (op (cover A m))) :
    chartSections A n l (le_refl (cover A l))
        (((Scheme.Modules.pushforward (relativeProj A).toBase).obj
          (gluedTwist A n)).val.map (homOfLE h).op x)
      = (modelData A n).trans m l hcov le_rfl
          ((chartModule A n m).resLE hcov (chartSections A n m le_rfl x)) := by
  rw [← chartSections_resLE A n m le_rfl hcov x]
  exact (congrArg _ (pushforward_presheaf_map_eq_resLE (gluedTwist A n) h hcov x)).trans
    (trans_chartSections A n m l hcov le_rfl _).symm

/-- The maps `gluedDegreeSection` commute with the restriction maps between affine opens. -/
theorem gluedDegreeSection_resPiece (n : ℕ)
    (m l : S.affineOpens) (h : (l.1 : S.Opens) ≤ (m.1 : S.Opens))
    (a : A.sectionPieces (m.1 : S.Opens) n) :
    gluedDegreeSection A n (l.1 : S.Opens) l.2 (A.resPiece h n a)
      = ((Scheme.Modules.pushforward (relativeProj A).toBase).obj
          (gluedTwist A (n : ℤ))).val.map (homOfLE h).op
          (gluedDegreeSection A n (m.1 : S.Opens) m.2 a) := by
  have hcov : cover A l ≤ cover A m := ((relativeProj A).toBase).preimage_mono h
  let c : (A.grading (m.1 : S.Opens)) n :=
    ⟨DirectSum.of (A.sectionPieces (m.1 : S.Opens)) n a, A.of_mem_grading (m.1 : S.Opens) a⟩
  have hc : (⟨A.res h c, (A.res h).map_mem c.2⟩ : (A.grading (l.1 : S.Opens)) n)
      = ⟨DirectSum.of (A.sectionPieces (l.1 : S.Opens)) n (A.resPiece h n a),
          A.of_mem_grading (l.1 : S.Opens) (A.resPiece h n a)⟩ :=
    Subtype.ext (A.resRingHom_of h a)
  refine (chartSections A (n : ℤ) l (le_refl (cover A l))).injective ?_
  refine (chartSections_gluedDegreeSection n l (A.resPiece h n a)).trans ?_
  refine Eq.trans (congrArg (fun z ↦ chartResTop A (n : ℤ) l (cover A l) (degreeSection _ n z))
    hc.symm) ?_
  refine Eq.trans ?_ (chartSections_pushforward_map (n : ℤ) m l h hcov
    (gluedDegreeSection A n (m.1 : S.Opens) m.2 a)).symm
  rw [chartSections_gluedDegreeSection n m a]
  exact (trans_resTop_degreeSection n m l h c hcov le_rfl).symm.trans
    (congrArg _ (resLE_resTop (n : ℤ) (m.1 : S.Opens) m.2 hcov (degreeSection _ n c)).symm)

/-! ### The morphism to the direct image -/

/-- The affine opens of a scheme form a basis of its topology. -/
theorem isBasis_range_affineOpens (S : Scheme.{u}) :
    Opens.IsBasis (Set.range fun m : S.affineOpens ↦ (m.1 : S.Opens)) := by
  have heq : (Set.range fun m : S.affineOpens ↦ (m.1 : S.Opens)) = S.affineOpens := by
    ext W
    exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ m.property, fun hW ↦ ⟨⟨W, hW⟩, rfl⟩⟩
  rw [heq]
  exact S.isBasis_affineOpens

variable (A)

/-- The map from the homogeneous sections of `A` of degree `n` over an affine open `U` to the
sections of the direct image of the glued twist, as a morphism of modules. -/
def psiGluedAffineHom (n : ℕ) (m : S.affineOpens) :
    (A.piece (n : ℤ)).val.obj (op (m.1 : S.Opens)) ⟶
      ((Scheme.Modules.pushforward (relativeProj A).toBase).obj
        (gluedTwist A (n : ℤ))).val.obj (op (m.1 : S.Opens)) :=
  ConcreteCategory.ofHom (psiGluedAffine A n (m.1 : S.Opens) m.2)

/-- The morphism `psiGluedAffineHom` is given by `gluedDegreeSection`. -/
theorem psiGluedAffineHom_apply (n : ℕ)
    (m : S.affineOpens) (a : A.sectionPieces (m.1 : S.Opens) n) :
    psiGluedAffineHom A n m a = gluedDegreeSection A n (m.1 : S.Opens) m.2 a :=
  rfl

/-- The morphisms `psiGluedAffineHom` commute with the restriction maps between affine opens. -/
theorem isCompatibleOnBasis_psiGluedAffine (n : ℕ) :
    BasisRestriction.IsCompatibleOnBasis (A.piece (n : ℤ))
      ((Scheme.Modules.pushforward (relativeProj A).toBase).obj
        (gluedTwist A (n : ℤ)))
      (fun m : S.affineOpens ↦ (m.1 : S.Opens)) (psiGluedAffineHom A n) := by
  intro m l h s
  refine Eq.trans (psiGluedAffineHom_apply A n l _) ?_
  refine Eq.trans (gluedDegreeSection_resPiece n m l h s) ?_
  exact congrArg (fun z ↦ ((Scheme.Modules.pushforward (relativeProj A).toBase).obj
      (gluedTwist A (n : ℤ))).val.map (homOfLE h).op z)
    (psiGluedAffineHom_apply A n m s).symm

/-- The morphism from `Aₙ` to the direct image of the `n`-th glued twist [Stacks, Tag 01NR]. -/
def psiGlued (n : ℕ) :
    A.piece (n : ℤ) ⟶ (Scheme.Modules.pushforward (relativeProj A).toBase).obj
      (gluedTwist A (n : ℤ)) :=
  BasisRestriction.moduleSheafHomOfSectionHomOnBasis (A.piece (n : ℤ))
    ((Scheme.Modules.pushforward (relativeProj A).toBase).obj
      (gluedTwist A (n : ℤ)))
    (fun m : S.affineOpens ↦ (m.1 : S.Opens)) (psiGluedAffineHom A n)
    (isBasis_range_affineOpens S) (isCompatibleOnBasis_psiGluedAffine A n)

/-- Over an affine open, `psiGlued` is `psiGluedAffineHom`. -/
theorem psiGlued_app (n : ℕ) (m : S.affineOpens) :
    (psiGlued A n).val.app (op (m.1 : S.Opens)) = psiGluedAffineHom A n m :=
  BasisRestriction.moduleSheafHomOfSectionHomOnBasis_app (A.piece (n : ℤ))
    ((Scheme.Modules.pushforward (relativeProj A).toBase).obj
      (gluedTwist A (n : ℤ)))
    (fun m : S.affineOpens ↦ (m.1 : S.Opens)) (psiGluedAffineHom A n)
    (isBasis_range_affineOpens S) (isCompatibleOnBasis_psiGluedAffine A n) m

/-- Over an affine open `U`, `psiGlued` carries `a` to the section of the glued twist which
corresponds to the global section of `𝒪(n)` on `Proj A(U)` defined by `a`. -/
theorem psiGluedChart :
    PsiGluedChart (psiGlued A) := by
  intro U hU n a
  rw [psiGlued_app A n ⟨U, hU⟩]
  exact gluedMapSection_degreeSection A n U hU a

/-! ### The twist datum -/

variable {A}

/-- The twist datum of a graded algebra `B` whose homogeneous parts are the glued twists, for
isomorphisms with the twisting sheaves compatible with products. -/
def mkOfGradedAlgebra
    (B : SchemeGradedAlgebra (relativeProj A).scheme)
    (e : ∀ n : ℤ, B.piece n ≅ gluedTwist A n)
    (hD : IsGradedChartIso (GluedTwistChartData.chartData B e)) : TwistData A :=
  mk B e hD (psiGlued A) (psiGluedChart A)

end DCAG.AlgebraicGeometry.GluedTwistSectionMap

end
