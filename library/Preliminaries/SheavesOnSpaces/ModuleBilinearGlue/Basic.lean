/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleBilinearGlue/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.SheavesOnSpaces.Glueing.OModuleBilinearGluing

/-!
# Glueing bilinear maps and graded algebras on a scheme

Let `X` be a scheme with an open covering `U i`.

## Main definitions

* `DCAG.AlgebraicGeometry.ModuleBilinearGlue.gluedBilinearMap`: the bilinear map `M × N ⟶ P` given
  by bilinear maps on the `U i` that agree on the intersections.
* `DCAG.AlgebraicGeometry.ModuleBilinearGlue.gluedSections`: the global section given by sections
  on the `U i`.
* `DCAG.AlgebraicGeometry.ModuleBilinearGlue.gluedGradedAlgebra`: the sheaf of graded algebras
  given by sheaves of modules on `X` and multiplications and units on the `U i`.

## References

* [Stacks Project, Tag 00AN](https://stacks.math.columbia.edu/tag/00AN)
* [Stacks Project, Tag 04TN](https://stacks.math.columbia.edu/tag/04TN)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry

namespace DCAG.AlgebraicGeometry.ModuleBilinearGlue

universe v u

variable {X : Scheme.{u}}

variable {M N P : X.Modules} {ι : Type u} {U : ι → X.Opens}

/-- The bilinear map `M × N ⟶ P` given by bilinear maps on the `U i` that agree on the
intersections. -/
def gluedBilinearMap (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, TopCat.Sheaf.LocalBilinearMap M.val N.val P.val (U i))
    (hf : ∀ (i j : ι) (V : X.Opens) (hVi : V ≤ U i) (hVj : V ≤ U j),
      (f i).app V hVi = (f j).app V hVj) :
    SheafOfModules.BilinearMap M N P :=
  TopCat.Sheaf.LocalBilinearMap.gluedBilinearMap hU P.isSheaf f hf

/-- The glued bilinear map is compatible with restriction. -/
theorem resLE_gluedBilinearMap_app (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, TopCat.Sheaf.LocalBilinearMap M.val N.val P.val (U i))
    (hf : ∀ (i j : ι) (V : X.Opens) (hVi : V ≤ U i) (hVj : V ≤ U j),
      (f i).app V hVi = (f j).app V hVj)
    {V W : X.Opens} (hWV : W ≤ V) (s : Γ(M, V)) (t : Γ(N, V)) :
    P.val.resLE hWV ((gluedBilinearMap hU f hf).app (op V) s t)
      = (gluedBilinearMap hU f hf).app (op W) (M.val.resLE hWV s) (N.val.resLE hWV t) :=
  (TopCat.Sheaf.bilinear_app_resLE (gluedBilinearMap hU f hf) hWV s t).symm

/-- The restriction of the glued bilinear map to `U i` is `f i`. -/
theorem gluedBilinearMap_app (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, TopCat.Sheaf.LocalBilinearMap M.val N.val P.val (U i))
    (hf : ∀ (i j : ι) (V : X.Opens) (hVi : V ≤ U i) (hVj : V ≤ U j),
      (f i).app V hVi = (f j).app V hVj)
    (i : ι) (V : X.Opens) (hV : V ≤ U i) (s : Γ(M, V)) (t : Γ(N, V)) :
    (gluedBilinearMap hU f hf).app (op V) s t = (f i).app V hV s t :=
  TopCat.Sheaf.LocalBilinearMap.gluedBilinearMap_app hU P.isSheaf f hf i V hV s t

/-- The global section of `M` given by sections on the `U i` that agree on the intersections. -/
def gluedSections (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, TopCat.Sheaf.LocalSectionData M.val (U i))
    (hf : ∀ (i j : ι) (V : X.Opens) (hVi : V ≤ U i) (hVj : V ≤ U j),
      (f i).app V hVi = (f j).app V hVj) :
    M.sections :=
  TopCat.Sheaf.LocalSectionData.gluedSections hU M.isSheaf f hf

/-- The restriction of the glued section to `U i` is `f i`. -/
theorem gluedSections_eval (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, TopCat.Sheaf.LocalSectionData M.val (U i))
    (hf : ∀ (i j : ι) (V : X.Opens) (hVi : V ≤ U i) (hVj : V ≤ U j),
      (f i).app V hVi = (f j).app V hVj)
    (i : ι) (V : X.Opens) (hV : V ≤ U i) :
    (gluedSections hU f hf).eval (op V) = (f i).app V hV :=
  TopCat.Sheaf.LocalSectionData.gluedSections_eval hU M.isSheaf f hf i V hV

/-- Let `F a` be a family of sheaves of modules and `a = b`. A section of `F a` and a section of `F
b` over `V` are equal if they are on every `V ⊓ U i`. -/
theorem heq_of_cover {Y : Type v} {F : Y → X.Modules} {a b : Y} (hab : a = b)
    {V : X.Opens} (s : Γ(F a, V)) (t : Γ(F b, V)) (hU : ⨆ i, U i = ⊤)
    (h : ∀ i : ι, HEq ((F a).val.resLE (inf_le_left : V ⊓ U i ≤ V) s)
      ((F b).val.resLE (inf_le_left : V ⊓ U i ≤ V) t)) :
    HEq s t := by
  subst hab
  exact heq_of_eq (TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf (F a).isSheaf
    (fun i ↦ V ⊓ U i) (fun _ ↦ inf_le_left) (TopCat.Sheaf.le_iSup_inf hU V)
    fun i ↦ eq_of_heq (h i))

/-- The restriction of the value of the glued section over `V` to `W` is its value over `W`. -/
theorem resLE_gluedSections_eval (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, TopCat.Sheaf.LocalSectionData M.val (U i))
    (hf : ∀ (i j : ι) (V : X.Opens) (hVi : V ≤ U i) (hVj : V ≤ U j),
      (f i).app V hVi = (f j).app V hVj)
    {V W : X.Opens} (hWV : W ≤ V) :
    M.val.resLE hWV ((gluedSections hU f hf).eval (op V))
      = (gluedSections hU f hf).eval (op W) :=
  PresheafOfModules.sections_property (gluedSections hU f hf) (homOfLE hWV).op

section GradedAlgebra

variable {piece : ℤ → X.Modules}
  (hU : ⨆ i, U i = ⊤)
  (mulData : ∀ (i j : ℤ) (k : ι),
    TopCat.Sheaf.LocalBilinearMap (piece i).val (piece j).val (piece (i + j)).val (U k))
  (hmulData : ∀ (i j : ℤ) (k l : ι) (V : X.Opens) (hVk : V ≤ U k) (hVl : V ≤ U l),
    (mulData i j k).app V hVk = (mulData i j l).app V hVl)
  (oneData : ∀ k : ι, TopCat.Sheaf.LocalSectionData (piece 0).val (U k))
  (honeData : ∀ (k l : ι) (V : X.Opens) (hVk : V ≤ U k) (hVl : V ≤ U l),
    (oneData k).app V hVk = (oneData l).app V hVl)

/-- The glued multiplication in the degrees `i` and `j`. -/
def gluedMul (i j : ℤ) :
    SheafOfModules.BilinearMap (piece i) (piece j) (piece (i + j)) :=
  gluedBilinearMap hU (mulData i j) (hmulData i j)

/-- The restriction of the glued multiplication to `U m` is the given one. -/
theorem gluedMul_app (i j : ℤ) (m : ι) (V : X.Opens) (hV : V ≤ U m)
    (x : Γ(piece i, V)) (y : Γ(piece j, V)) :
    (gluedMul hU mulData hmulData i j).app (op V) x y = (mulData i j m).app V hV x y :=
  gluedBilinearMap_app hU (mulData i j) (hmulData i j) m V hV x y

/-- The glued multiplication is compatible with restriction. -/
theorem resLE_gluedMul_app (i j : ℤ) {V W : X.Opens} (hWV : W ≤ V)
    (x : Γ(piece i, V)) (y : Γ(piece j, V)) :
    (piece (i + j)).val.resLE hWV ((gluedMul hU mulData hmulData i j).app (op V) x y)
      = (gluedMul hU mulData hmulData i j).app (op W)
        ((piece i).val.resLE hWV x) ((piece j).val.resLE hWV y) :=
  resLE_gluedBilinearMap_app hU (mulData i j) (hmulData i j) hWV x y

/-- The glued unit. -/
def gluedOne : (piece 0).sections :=
  gluedSections hU oneData honeData

/-- The restriction of the glued unit to `U m` is the given one. -/
theorem gluedOne_eval (m : ι) (V : X.Opens) (hV : V ≤ U m) :
    (gluedOne hU oneData honeData).eval (op V) = (oneData m).app V hV :=
  gluedSections_eval hU oneData honeData m V hV

/-- The restriction of the value of the glued unit over `V` to `W` is its value over `W`. -/
theorem resLE_gluedOne_eval {V W : X.Opens} (hWV : W ≤ V) :
    (piece 0).val.resLE hWV ((gluedOne hU oneData honeData).eval (op V))
      = (gluedOne hU oneData honeData).eval (op W) :=
  resLE_gluedSections_eval hU oneData honeData hWV

/-- The restriction of a product to `W ≤ U m` is the given product of the restrictions. -/
theorem resLE_gluedMul_app_eq (i j : ℤ) (m : ι) {V W : X.Opens} (hWV : W ≤ V)
    (hm : W ≤ U m) (x : Γ(piece i, V)) (y : Γ(piece j, V)) :
    (piece (i + j)).val.resLE hWV ((gluedMul hU mulData hmulData i j).app (op V) x y)
      = (mulData i j m).app W hm ((piece i).val.resLE hWV x) ((piece j).val.resLE hWV y) :=
  (resLE_gluedMul_app hU mulData hmulData i j hWV x y).trans
    (gluedMul_app hU mulData hmulData i j m W hm _ _)

/-- The restriction of the glued unit to `W ≤ U m` is the given unit. -/
theorem resLE_gluedOne_eval_eq (m : ι) {V W : X.Opens} (hWV : W ≤ V) (hm : W ≤ U m) :
    (piece 0).val.resLE hWV ((gluedOne hU oneData honeData).eval (op V))
      = (oneData m).app W hm :=
  (resLE_gluedOne_eval hU oneData honeData hWV).trans
    (gluedOne_eval hU oneData honeData m W hm)

/-- The glued multiplication is associative if those on the `U m` are. -/
lemma gluedMul_assoc
    (hassoc : ∀ (i j k : ℤ) (m : ι) (V : X.Opens) (hV : V ≤ U m) (x : Γ(piece i, V))
        (y : Γ(piece j, V)) (z : Γ(piece k, V)),
      HEq ((mulData (i + j) k m).app V hV ((mulData i j m).app V hV x y) z)
        ((mulData i (j + k) m).app V hV x ((mulData j k m).app V hV y z)))
    (i j k : ℤ) {W : X.Opens} (x : Γ(piece i, W)) (y : Γ(piece j, W)) (z : Γ(piece k, W)) :
    HEq ((gluedMul hU mulData hmulData (i + j) k).app (op W)
        ((gluedMul hU mulData hmulData i j).app (op W) x y) z)
      ((gluedMul hU mulData hmulData i (j + k)).app (op W) x
        ((gluedMul hU mulData hmulData j k).app (op W) y z)) := by
  refine heq_of_cover (F := piece) (a := i + j + k) (b := i + (j + k)) (add_assoc i j k)
    (V := W) _ _ hU fun m ↦ ?_
  have hm : W ⊓ U m ≤ U m := inf_le_right
  have h₀ : W ⊓ U m ≤ W := inf_le_left
  have eL := (resLE_gluedMul_app_eq hU mulData hmulData (i + j) k m h₀ hm
    ((gluedMul hU mulData hmulData i j).app (op W) x y) z).trans
      (congrArg (fun u ↦ (mulData (i + j) k m).app (W ⊓ U m) hm u ((piece k).val.resLE h₀ z))
        (resLE_gluedMul_app_eq hU mulData hmulData i j m h₀ hm x y))
  have eR := (resLE_gluedMul_app_eq hU mulData hmulData i (j + k) m h₀ hm x
    ((gluedMul hU mulData hmulData j k).app (op W) y z)).trans
      (congrArg ((mulData i (j + k) m).app (W ⊓ U m) hm ((piece i).val.resLE h₀ x))
        (resLE_gluedMul_app_eq hU mulData hmulData j k m h₀ hm y z))
  exact (heq_of_eq eL).trans ((hassoc i j k m _ hm _ _ _).trans (heq_of_eq eR.symm))

/-- The glued unit is a left unit if the units on the `U m` are. -/
lemma gluedOne_gluedMul
    (hone_mul : ∀ (i : ℤ) (m : ι) (V : X.Opens) (hV : V ≤ U m) (x : Γ(piece i, V)),
      HEq ((mulData 0 i m).app V hV ((oneData m).app V hV) x) x)
    (i : ℤ) {W : X.Opens} (x : Γ(piece i, W)) :
    HEq ((gluedMul hU mulData hmulData 0 i).app (op W)
      ((gluedOne hU oneData honeData).eval (op W)) x) x := by
  refine heq_of_cover (F := piece) (a := 0 + i) (b := i) (zero_add i)
    (V := W) _ _ hU fun m ↦ ?_
  have hm : W ⊓ U m ≤ U m := inf_le_right
  have h₀ : W ⊓ U m ≤ W := inf_le_left
  have e := (resLE_gluedMul_app_eq hU mulData hmulData 0 i m h₀ hm
    ((gluedOne hU oneData honeData).eval (op W)) x).trans
      (congrArg (fun u ↦ (mulData 0 i m).app (W ⊓ U m) hm u ((piece i).val.resLE h₀ x))
        (resLE_gluedOne_eval_eq hU oneData honeData m h₀ hm))
  exact (heq_of_eq e).trans (hone_mul i m _ hm _)

/-- The glued unit is a right unit if the units on the `U m` are. -/
lemma gluedMul_gluedOne
    (hmul_one : ∀ (i : ℤ) (m : ι) (V : X.Opens) (hV : V ≤ U m) (x : Γ(piece i, V)),
      HEq ((mulData i 0 m).app V hV x ((oneData m).app V hV)) x)
    (i : ℤ) {W : X.Opens} (x : Γ(piece i, W)) :
    HEq ((gluedMul hU mulData hmulData i 0).app (op W) x
      ((gluedOne hU oneData honeData).eval (op W))) x := by
  refine heq_of_cover (F := piece) (a := i + 0) (b := i) (add_zero i)
    (V := W) _ _ hU fun m ↦ ?_
  have hm : W ⊓ U m ≤ U m := inf_le_right
  have h₀ : W ⊓ U m ≤ W := inf_le_left
  have e := (resLE_gluedMul_app_eq hU mulData hmulData i 0 m h₀ hm x
    ((gluedOne hU oneData honeData).eval (op W))).trans
      (congrArg ((mulData i 0 m).app (W ⊓ U m) hm ((piece i).val.resLE h₀ x))
        (resLE_gluedOne_eval_eq hU oneData honeData m h₀ hm))
  exact (heq_of_eq e).trans (hmul_one i m _ hm _)

/-- The sheaf of `ℤ`-graded algebras given by sheaves of modules `piece n` on `X` and
multiplications and units on the `U m` that agree on the intersections, are associative and have the
unit laws. -/
def gluedGradedAlgebra
    (hassoc : ∀ (i j k : ℤ) (m : ι) (V : X.Opens) (hV : V ≤ U m) (x : Γ(piece i, V))
        (y : Γ(piece j, V)) (z : Γ(piece k, V)),
      HEq ((mulData (i + j) k m).app V hV ((mulData i j m).app V hV x y) z)
        ((mulData i (j + k) m).app V hV x ((mulData j k m).app V hV y z)))
    (hone_mul : ∀ (i : ℤ) (m : ι) (V : X.Opens) (hV : V ≤ U m) (x : Γ(piece i, V)),
      HEq ((mulData 0 i m).app V hV ((oneData m).app V hV) x) x)
    (hmul_one : ∀ (i : ℤ) (m : ι) (V : X.Opens) (hV : V ≤ U m) (x : Γ(piece i, V)),
      HEq ((mulData i 0 m).app V hV x ((oneData m).app V hV)) x) :
    SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf where
  piece n := piece n
  mul i j := gluedMul hU mulData hmulData i j
  one := gluedOne hU oneData honeData
  mul_assoc i j k _ x y z := gluedMul_assoc hU mulData hmulData hassoc i j k x y z
  one_mul i _ x := gluedOne_gluedMul hU mulData hmulData oneData honeData hone_mul i x
  mul_one i _ x := gluedMul_gluedOne hU mulData hmulData oneData honeData hmul_one i x

end GradedAlgebra

end DCAG.AlgebraicGeometry.ModuleBilinearGlue
