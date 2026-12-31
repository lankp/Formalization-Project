/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GluedTwistAlgebra/Assemble.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.ModuleBilinearGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.GluedTwistSectionMap.Global

/-!
# The graded algebra of the twists on the relative `Proj`

Let `A` be a quasi-coherent graded algebra over a scheme `S`. The glued twists on the relative
`Proj` form a sheaf of `ℤ`-graded algebras whose restriction to `Proj A(U)`, for an affine open `U`,
is the algebra of the twists `𝒪(n)`. With the maps from the homogeneous parts of `A`, it is the
twist datum of [Stacks, Tag 01NR].

## Main definitions

* `gluedTwistAlgebra`: the sheaf of `ℤ`-graded algebras of the glued twists on the relative `Proj`.
* `twistDataOfGradedAlgebra`: the twists `𝒪(n)` on the relative `Proj` of a quasi-coherent graded
  algebra, with their products and the maps from the homogeneous parts of the algebra.

## Main results

* `mulData_agree`: the products over the inverse images of two affine opens agree on every open in
  both.
* `oneData_agree`: the unit sections over the inverse images of two affine opens agree on every open
  in both.
* `mulData_heq_assoc`: the product over the inverse image of an affine open is associative.
* `mulData_heq_one_mul`: the unit section over the inverse image of an affine open is a left unit.
* `mulData_heq_mul_one`: the unit section over the inverse image of an affine open is a right unit.
* `isGradedChartIso`: the isomorphisms of the homogeneous parts of `gluedTwistAlgebra` with the
  twists of `Proj A(U)` respect products and the unit section.
* `restrictAppIso_chartSectionEquiv_symm`: a section of `𝒪(n)` over an open `W` of `Proj A(m)` gives
  a section of the glued twist over the image of `W`.
* `gluedMapSection_eq`: the map `gluedMapSection` is the map from sections of `𝒪(n)` on `Proj A(m)`
  to sections of the glued twist.

## References

* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
* [Stacks Project, Tag 01MO](https://stacks.math.columbia.edu/tag/01MO)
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

/-! ### Equalities between twists of equal degree -/

/-- For equal degrees `n` and `n'`, equal sections of the twists on `Proj A(U)` define equal
sections of the glued twists. -/
theorem heq_ofChart (m : S.affineOpens) {V : (relativeProj A).scheme.Opens}
    (hV : V ≤ cover A m) {n n' : ℤ} (h : n = n')
    {a : (chartModule A n m).obj (op V)} {b : (chartModule A n' m).obj (op V)} (hab : HEq a b) :
    HEq (ofChart A n m hV a) (ofChart A n' m hV b) := by
  subst h
  exact heq_of_eq (congrArg (ofChart A n m hV) (eq_of_heq hab))

/-! ### Independence of the affine open -/

/-- The products of two sections of the glued twists computed on `Proj A(k)` and on `Proj A(l)` are
equal. -/
theorem ofChart_chartProd_agree (i j : ℤ) (k l : S.affineOpens)
    {V : (relativeProj A).scheme.Opens} (hVk : V ≤ cover A k) (hVl : V ≤ cover A l)
    (s : (gluedTwist A i).val.obj (op V))
    (t : (gluedTwist A j).val.obj (op V)) :
    ofChart A (i + j) k hVk
        (chartProd A i j k (toChart A i k hVk s) (toChart A j k hVk t))
      = ofChart A (i + j) l hVl
        (chartProd A i j l (toChart A i l hVl s) (toChart A j l hVl t)) := by
  refine Eq.trans (ofChart_trans A (i + j) k l hVk hVl _).symm ?_
  refine congrArg (ofChart A (i + j) l hVl) ?_
  refine Eq.trans (trans_mul A i j k l hVk hVl _ _) ?_
  exact congrArg₂ (fun a b ↦ chartProd A i j l (V := V) a b)
    (trans_toChart A i k l hVk hVl s) (trans_toChart A j k l hVk hVl t)

/-- The unit sections of `Proj A(k)` and `Proj A(l)` define the same section of the glued twist. -/
theorem ofChart_chartUnit_agree (k l : S.affineOpens)
    {V : (relativeProj A).scheme.Opens} (hVk : V ≤ cover A k) (hVl : V ≤ cover A l) :
    ofChart A 0 k hVk (chartUnit A k)
      = ofChart A 0 l hVl (chartUnit A l) := by
  refine Eq.trans (ofChart_trans A 0 k l hVk hVl _).symm ?_
  exact congrArg (ofChart A 0 l hVl)
    (trans_one A k l hVk hVl)

/-! ### The laws of an algebra -/

/-- The product of sections of the glued twists computed on `Proj A(m)` is associative. -/
theorem heq_ofChart_chartProd_assoc (i j k : ℤ) (m : S.affineOpens)
    {V : (relativeProj A).scheme.Opens} (hV : V ≤ cover A m)
    (x : (gluedTwist A i).val.obj (op V))
    (y : (gluedTwist A j).val.obj (op V))
    (z : (gluedTwist A k).val.obj (op V)) :
    HEq
      (ofChart A (i + j + k) m hV
        (chartProd A (i + j) k m
          (toChart A (i + j) m hV
            (ofChart A (i + j) m hV
              (chartProd A i j m (toChart A i m hV x) (toChart A j m hV y))))
          (toChart A k m hV z)))
      (ofChart A (i + (j + k)) m hV
        (chartProd A i (j + k) m (toChart A i m hV x)
          (toChart A (j + k) m hV
            (ofChart A (j + k) m hV
              (chartProd A j k m (toChart A j m hV y)
                (toChart A k m hV z)))))) := by
  simp only [toChart_ofChart]
  exact heq_ofChart A m hV (add_assoc i j k)
    (chartProd_heq_assoc A i j k m (toChart A i m hV x)
      (toChart A j m hV y) (toChart A k m hV z))

/-- The unit section of `Proj A(m)` is a left unit for the product of sections of the glued twists.
-/
theorem heq_ofChart_chartUnit_mul (i : ℤ) (m : S.affineOpens)
    {V : (relativeProj A).scheme.Opens} (hV : V ≤ cover A m)
    (x : (gluedTwist A i).val.obj (op V)) :
    HEq
      (ofChart A (0 + i) m hV
        (chartProd A 0 i m
          (toChart A 0 m hV (ofChart A 0 m hV (chartUnit A m)))
          (toChart A i m hV x))) x := by
  rw [toChart_ofChart]
  exact (heq_ofChart A m hV (zero_add i)
    (chartProd_heq_one_mul A i m (toChart A i m hV x))).trans
    (heq_of_eq (ofChart_toChart A i m hV x))

/-- The unit section of `Proj A(m)` is a right unit for the product of sections of the glued twists.
-/
theorem heq_ofChart_mul_chartUnit (i : ℤ) (m : S.affineOpens)
    {V : (relativeProj A).scheme.Opens} (hV : V ≤ cover A m)
    (x : (gluedTwist A i).val.obj (op V)) :
    HEq
      (ofChart A (i + 0) m hV
        (chartProd A i 0 m (toChart A i m hV x)
          (toChart A 0 m hV (ofChart A 0 m hV (chartUnit A m))))) x := by
  rw [toChart_ofChart]
  exact (heq_ofChart A m hV (add_zero i)
    (chartProd_heq_mul_one A i m (toChart A i m hV x))).trans
    (heq_of_eq (ofChart_toChart A i m hV x))

/-! ### The products over the affine opens -/

/-- The product over the inverse image of an affine open is the one transported from `Proj A(m)`. -/
theorem mulData_eq (i j : ℤ) (m : S.affineOpens) :
    mulData A i j m
      = congrLocalBilinear (chartEquiv A i m) (chartEquiv A j m)
          (chartEquiv A (i + j) m)
          (pushLocalBilinear ((relativeProj A).chart (m.1 : S.Opens) m.2)
            (TwistDataConstruction.twistMul (A.grading (m.1 : S.Opens)) i j) (cover A m)) :=
  rfl

/-- The unit section over the inverse image of an affine open is the one transported from `Proj
A(m)`. -/
theorem oneData_eq (m : S.affineOpens) :
    oneData A m
      = congrLocalSection (chartEquiv A 0 m)
          (pushLocalSection ((relativeProj A).chart (m.1 : S.Opens) m.2)
            (TwistDataConstruction.twistOne (A.grading (m.1 : S.Opens))) (cover A m)) :=
  rfl

/-- The product of two sections of the glued twists is the section defined by the product of the
corresponding sections on `Proj A(m)`. -/
theorem mulData_app (i j : ℤ) (m : S.affineOpens)
    {V : (relativeProj A).scheme.Opens} (hV : V ≤ cover A m)
    (s : (gluedTwist A i).val.obj (op V))
    (t : (gluedTwist A j).val.obj (op V)) :
    (mulData A i j m).app V hV s t
      = ofChart A (i + j) m hV
          (chartProd A i j m (toChart A i m hV s) (toChart A j m hV t)) := by
  have key : (ProjConeTwist.twistMul (A.grading (m.1 : S.Opens)) i j).app
        (op ((relativeProj A).chart (m.1 : S.Opens) m.2 ⁻¹ᵁ V))
        (toChart A i m hV s) (toChart A j m hV t)
      = chartProd A i j m (toChart A i m hV s) (toChart A j m hV t) :=
    ProjConeTwist.twistSection_ext (A.grading (m.1 : S.Opens)) fun x ↦
      (TwistDataConstruction.twistProd_val (A.grading (m.1 : S.Opens)) i j _ _ x).symm
  exact (congrArg (fun d ↦ TopCat.Sheaf.LocalBilinearMap.app d V hV s t)
    (mulData_eq A i j m)).trans (congrArg (ofChart A (i + j) m hV) key)

/-- The unit section of the glued twist is the section defined by the unit section on `Proj A(m)`.
-/
theorem oneData_app (m : S.affineOpens) {V : (relativeProj A).scheme.Opens}
    (hV : V ≤ cover A m) :
    (oneData A m).app V hV = ofChart A 0 m hV (chartUnit A m) := by
  have key : (ProjConeTwist.twistOne (A.grading (m.1 : S.Opens))).eval
        (op ((relativeProj A).chart (m.1 : S.Opens) m.2 ⁻¹ᵁ V))
      = chartUnit A m (V := V) :=
    ProjConeTwist.twistSection_ext (A.grading (m.1 : S.Opens)) fun x ↦
      (TwistDataConstruction.twistUnit_val (A.grading (m.1 : S.Opens)) x).symm
  exact (congrArg (fun d ↦ TopCat.Sheaf.LocalSectionData.app d V hV)
    (oneData_eq A m)).trans (congrArg (ofChart A 0 m hV) key)

/-! ### The conditions for gluing -/

/-- The products over the inverse images of two affine opens agree on every open in both. -/
theorem mulData_agree (i j : ℤ) (k l : S.affineOpens)
    (V : (relativeProj A).scheme.Opens) (hVk : V ≤ cover A k) (hVl : V ≤ cover A l) :
    (mulData A i j k).app V hVk = (mulData A i j l).app V hVl :=
  AddMonoidHom.ext fun s ↦ AddMonoidHom.ext fun t ↦
    ((mulData_app A i j k hVk s t).trans
        (ofChart_chartProd_agree A i j k l hVk hVl s t)).trans
      (mulData_app A i j l hVl s t).symm

/-- The unit sections over the inverse images of two affine opens agree on every open in both. -/
theorem oneData_agree (k l : S.affineOpens)
    (V : (relativeProj A).scheme.Opens) (hVk : V ≤ cover A k) (hVl : V ≤ cover A l) :
    (oneData A k).app V hVk = (oneData A l).app V hVl :=
  ((oneData_app A k hVk).trans (ofChart_chartUnit_agree A k l hVk hVl)).trans
    (oneData_app A l hVl).symm

/-- The product over the inverse image of an affine open is associative. -/
theorem mulData_heq_assoc (i j k : ℤ) (m : S.affineOpens)
    (V : (relativeProj A).scheme.Opens) (hV : V ≤ cover A m)
    (x : (gluedTwist A i).val.obj (op V))
    (y : (gluedTwist A j).val.obj (op V))
    (z : (gluedTwist A k).val.obj (op V)) :
    HEq ((mulData A (i + j) k m).app V hV ((mulData A i j m).app V hV x y) z)
      ((mulData A i (j + k) m).app V hV x ((mulData A j k m).app V hV y z)) := by
  rw [mulData_app, mulData_app, mulData_app, mulData_app]
  exact heq_ofChart_chartProd_assoc A i j k m hV x y z

/-- The unit section over the inverse image of an affine open is a left unit. -/
theorem mulData_heq_one_mul (i : ℤ) (m : S.affineOpens)
    (V : (relativeProj A).scheme.Opens) (hV : V ≤ cover A m)
    (x : (gluedTwist A i).val.obj (op V)) :
    HEq ((mulData A 0 i m).app V hV ((oneData A m).app V hV) x) x := by
  rw [oneData_app, mulData_app]
  exact heq_ofChart_chartUnit_mul A i m hV x

/-- The unit section over the inverse image of an affine open is a right unit. -/
theorem mulData_heq_mul_one (i : ℤ) (m : S.affineOpens)
    (V : (relativeProj A).scheme.Opens) (hV : V ≤ cover A m)
    (x : (gluedTwist A i).val.obj (op V)) :
    HEq ((mulData A i 0 m).app V hV x ((oneData A m).app V hV)) x := by
  rw [oneData_app, mulData_app]
  exact heq_ofChart_mul_chartUnit A i m hV x

/-! ### The graded algebra -/

/-- The sheaf of `ℤ`-graded algebras of the glued twists on the relative `Proj` [Stacks, Tag 01NR].
-/
def gluedTwistAlgebra : SchemeGradedAlgebra (relativeProj A).scheme :=
  ModuleBilinearGlue.gluedGradedAlgebra (piece := fun n ↦ gluedTwist A n)
    (iSup_cover A) (mulData A) (mulData_agree A) (oneData A)
    (oneData_agree A) (mulData_heq_assoc A) (mulData_heq_one_mul A)
    (mulData_heq_mul_one A)

/-- The homogeneous part of degree `n` of `gluedTwistAlgebra` is the `n`-th glued twist. -/
def pieceIso (n : ℤ) : (gluedTwistAlgebra A).piece n ≅ gluedTwist A n :=
  Iso.refl _

/-- The product of `gluedTwistAlgebra` is glued from the products over the affine opens. -/
theorem gluedTwistAlgebra_mul (i j : ℤ) :
    (gluedTwistAlgebra A).mul i j
      = ModuleBilinearGlue.gluedMul (iSup_cover A) (mulData A) (mulData_agree A) i j :=
  rfl

/-- The unit section of `gluedTwistAlgebra` is glued from the unit sections over the affine opens.
-/
theorem gluedTwistAlgebra_one :
    (gluedTwistAlgebra A).one
      = ModuleBilinearGlue.gluedOne (iSup_cover A) (oneData A) (oneData_agree A) :=
  rfl

/-! ### The isomorphisms with the twists of `Proj A(U)` -/

/-- The image of an open of `Proj A(m)` lies in the inverse image of `m`. -/
theorem chartImage_le_cover (m : S.affineOpens)
    (W : (AlgebraicGeometry.Proj (A.grading (m.1 : S.Opens))).Opens) :
    (relativeProj A).chart (m.1 : S.Opens) m.2 ''ᵁ W ≤ cover A m :=
  (((relativeProj A).chart (m.1 : S.Opens) m.2).image_mono le_top).trans
    (RelativeProjTwistGlue.chart_image_top (relativeProj A) (m.1 : S.Opens) m.2).le

/-- A section of `𝒪(n)` over an open `W` of `Proj A(m)` gives a section of the glued twist over the
image of `W`. -/
theorem restrictAppIso_chartSectionEquiv_symm (n : ℤ)
    (m : S.affineOpens) (W : (AlgebraicGeometry.Proj (A.grading (m.1 : S.Opens))).Opens)
    (hW : (relativeProj A).chart (m.1 : S.Opens) m.2 ''ᵁ W ≤ cover A m)
    (a : (twistingSheaf (A.grading (m.1 : S.Opens)) n).val.obj (op W)) :
    (Scheme.Modules.restrictAppIso ((relativeProj A).chart (m.1 : S.Opens) m.2)
          (gluedTwist A n) W).hom
        ((SchemeModuleGlue.chartSectionEquiv (modelData A n).toChartGlueData m
          (hom_isOpenImmersion := GluedTwistSectionMap.chartOI A m)
          (RelativeProjTwistGlue.chart_image_top (relativeProj A) (m.1 : S.Opens) m.2).le
          W).symm a)
      = ofChart A n m hW
          ((twistingSheaf (A.grading (m.1 : S.Opens)) n).val.restrictₛₗ
            (eqToHom (((relativeProj A).chart (m.1 : S.Opens) m.2).preimage_image_eq W)).op a) :=
  rfl

/-- The map `gluedMapSection` is the map from sections of `𝒪(n)` on `Proj A(m)` to sections of the
glued twist. -/
theorem gluedMapSection_eq (n : ℤ) (m : S.affineOpens)
    (W : (AlgebraicGeometry.Proj (A.grading (m.1 : S.Opens))).Opens)
    (hW : (relativeProj A).chart (m.1 : S.Opens) m.2 ''ᵁ W ≤ cover A m)
    (a : (twistingSheaf (A.grading (m.1 : S.Opens)) n).val.obj (op W)) :
    GluedTwistSectionMap.gluedMapSection n (m.1 : S.Opens) m.2 W a
      = ofChart A n m hW
          ((twistingSheaf (A.grading (m.1 : S.Opens)) n).val.restrictₛₗ
            (eqToHom (((relativeProj A).chart (m.1 : S.Opens) m.2).preimage_image_eq W)).op a) :=
  (congrArg (fun z ↦ (Scheme.Modules.restrictAppIso
        ((relativeProj A).chart (m.1 : S.Opens) m.2) (gluedTwist A n) W).hom z)
    (GluedTwistSectionMap.gluedChartIso_inv_app n m W a)).trans
    (restrictAppIso_chartSectionEquiv_symm A n m W hW a)

/-- The isomorphisms of the homogeneous parts of `gluedTwistAlgebra` with the twists of `Proj A(m)`
on sections. -/
theorem mapSection_eq (n : ℤ) (m : S.affineOpens)
    (W : (AlgebraicGeometry.Proj (A.grading (m.1 : S.Opens))).Opens)
    (hW : (relativeProj A).chart (m.1 : S.Opens) m.2 ''ᵁ W ≤ cover A m)
    (a : (twistingSheaf (A.grading (m.1 : S.Opens)) n).val.obj (op W)) :
    (GluedTwistChartData.chartData (gluedTwistAlgebra A)
          (pieceIso A)).mapSection (m.1 : S.Opens) m.2 n W a
      = ofChart A n m hW
          ((twistingSheaf (A.grading (m.1 : S.Opens)) n).val.restrictₛₗ
            (eqToHom (((relativeProj A).chart (m.1 : S.Opens) m.2).preimage_image_eq W)).op a) :=
  (GluedTwistSectionMap.chartData_mapSection (gluedTwistAlgebra A) (pieceIso A)
      (m.1 : S.Opens) m.2 n W a).trans
    (gluedMapSection_eq A n m W hW a)

/-! ### The product of `gluedTwistAlgebra` -/

/-- The product in `gluedTwistAlgebra` of the sections defined by two sections on `Proj A(m)` is the
section defined by their product. -/
theorem mul_ofChart (i j : ℤ) (m : S.affineOpens)
    {V₀ : (relativeProj A).scheme.Opens} (hV₀ : V₀ ≤ cover A m)
    (u : (chartModule A i m).obj (op V₀)) (v : (chartModule A j m).obj (op V₀)) :
    ((gluedTwistAlgebra A).mul i j).app (op V₀)
        (ofChart A i m hV₀ u) (ofChart A j m hV₀ v)
      = ofChart A (i + j) m hV₀ (chartProd A i j m u v) := by
  refine Eq.trans (congrArg (fun M ↦ DCAG.BilinearMap.app M (op V₀)
      (ofChart A i m hV₀ u) (ofChart A j m hV₀ v))
    (gluedTwistAlgebra_mul A i j)) ?_
  refine Eq.trans (ModuleBilinearGlue.gluedMul_app (iSup_cover A) (mulData A)
    (mulData_agree A) i j m V₀ hV₀ _ _) ?_
  refine Eq.trans (mulData_app A i j m hV₀ _ _) ?_
  exact congrArg (ofChart A (i + j) m hV₀)
    (congrArg₂ (fun z w ↦ chartProd A i j m (V := V₀) z w)
      (toChart_ofChart A i m hV₀ u) (toChart_ofChart A j m hV₀ v))

/-! ### The twist datum -/

/-- The isomorphisms of the homogeneous parts of `gluedTwistAlgebra` with the twists of `Proj A(U)`
respect products and the unit section. -/
theorem isGradedChartIso :
    IsGradedChartIso (GluedTwistChartData.chartData (gluedTwistAlgebra A)
      (pieceIso A)) := by
  refine ⟨fun U hU i j V a b ↦ ?_, fun U hU V ↦ ?_⟩
  · have hW := chartImage_le_cover A ⟨U, hU⟩ V
    refine Eq.trans (mapSection_eq A (i + j) ⟨U, hU⟩ V hW _) ?_
    refine Eq.trans (congrArg (ofChart A (i + j) ⟨U, hU⟩ hW)
      (TwistDataConstruction.twistProd_naturality (A.grading U) i j
        (eqToHom (((relativeProj A).chart U hU).preimage_image_eq V)).op a b)) ?_
    refine Eq.trans (mul_ofChart A i j ⟨U, hU⟩ hW _ _).symm ?_
    exact congrArg₂ (fun z w ↦ ((gluedTwistAlgebra A).mul i j).app
        (op ((relativeProj A).chart U hU ''ᵁ V)) z w)
      (mapSection_eq A i ⟨U, hU⟩ V hW a).symm (mapSection_eq A j ⟨U, hU⟩ V hW b).symm
  · have hW := chartImage_le_cover A ⟨U, hU⟩ V
    rw [gluedTwistAlgebra_one A]
    refine Eq.trans (mapSection_eq A 0 ⟨U, hU⟩ V hW _) ?_
    refine Eq.trans (congrArg (ofChart A 0 ⟨U, hU⟩ hW)
      (map_absoluteTwistUnit (A.grading U) _)) ?_
    exact ((ModuleBilinearGlue.gluedOne_eval (piece := fun n ↦ gluedTwist A n)
      (iSup_cover A) (oneData A) (oneData_agree A) ⟨U, hU⟩
      ((relativeProj A).chart U hU ''ᵁ V) hW).trans (oneData_app A ⟨U, hU⟩ hW)).symm

/-- The twists `𝒪(n)` on the relative `Proj` of a quasi-coherent graded algebra, with their products
and the maps from the homogeneous parts of the algebra [Stacks, Tag 01NR]. -/
@[stacks 01NR "existence"]
def twistDataOfGradedAlgebra : TwistData A :=
  GluedTwistSectionMap.mkOfGradedAlgebra (gluedTwistAlgebra A) (pieceIso A) (isGradedChartIso A)

end DCAG.AlgebraicGeometry.GluedTwistAlgebra

end
