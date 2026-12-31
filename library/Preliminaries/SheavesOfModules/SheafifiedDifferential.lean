/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Koszul/Sheaf/SheafifiedDifferential.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.TensorAlgebra.ToTensorPowerRange
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExteriorSymmetricConstruction
public import Preliminaries.SheavesOfModules.DegreeNegation
public import Preliminaries.SheavesOfModules.GradedLeibniz
import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedRegularModule

/-!
# The Koszul differential on the exterior algebra of a sheaf of modules

## Main definitions

* `SheafOfModules.exteriorUnit`: the section of the exterior algebra of `F` that a section of the
  presheaf of exterior powers gives.
* `SheafOfModules.koszulD`: the Koszul differential of a linear form `φ` on the exterior algebra of
  `F`, from degree `p` to degree `q` for `q + 1 = p`.

## Main results

* `SheafOfModules.koszulD_comp_koszulD`: the square of the Koszul differential is zero.
* `SheafOfModules.koszulD_exteriorGenerator`: in degree one, the Koszul differential of `φ` sends a
  section `e` of `F` to `φ e`.
* `SheafOfModules.koszulD_mul`: the graded Leibniz rule for the Koszul differential.

## References

* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf Opposite PresheafOfModules DCAG DCAG.GradedAlgebra

universe v u w

/-! ## Sectionwise exterior powers: transports, sums and integer multiples -/

namespace PresheafOfModules

section Sectionwise

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{max w w} (O ⋙ forget₂ _ RingCat))

/-- The value of a section in the exterior algebra does not change along an equality of degrees. -/
theorem exteriorAlgebraPieceVal_gradedCast {m n : ℤ} (h : m = n) (X : Cᵒᵖ)
    (s : (exteriorAlgebraPiece m F).obj X) :
    exteriorAlgebraPieceVal n F X
        (SheafOfModules.gradedCast (fun t ↦ (exteriorAlgebraPiece t F).obj X) h s) =
      exteriorAlgebraPieceVal m F X s := by
  subst h; rfl

/-- The value of a sum of sections is the sum of the values. -/
theorem exteriorAlgebraPieceVal_add (n : ℤ) (X : Cᵒᵖ)
    (s t : (exteriorAlgebraPiece n F).obj X) :
    exteriorAlgebraPieceVal n F X (s + t) =
      exteriorAlgebraPieceVal n F X s + exteriorAlgebraPieceVal n F X t := rfl

/-- The value of an integer multiple of a section is the multiple of the value. -/
theorem exteriorAlgebraPieceVal_zsmul (n : ℤ) (X : Cᵒᵖ) (c : ℤ)
    (s : (exteriorAlgebraPiece n F).obj X) :
    exteriorAlgebraPieceVal n F X (c • s) = c • exteriorAlgebraPieceVal n F X s := rfl

/-- The graded Leibniz rule for the Koszul differential of a presheaf of modules. -/
theorem exteriorKoszulDOf_mul (φ : ExteriorFunctional.{v, u, w, w} F)
    {p q p' q' n : ℤ} (hp : p' + 1 = p) (hq : q' + 1 = q) (hn : n + 1 = p + q)
    (hA : p' + q = n) (hB : p + q' = n) (X : Cᵒᵖ)
    (x : (exteriorAlgebraPiece p F).obj X) (y : (exteriorAlgebraPiece q F).obj X) :
    Hom.app (exteriorKoszulDOf φ hn) X ((exteriorAlgebraMul F p q).app X x y) =
      SheafOfModules.gradedCast (fun t ↦ (exteriorAlgebraPiece t F).obj X) hA
          ((exteriorAlgebraMul F p' q).app X (Hom.app (exteriorKoszulDOf φ hp) X x) y) +
        (Int.negOnePow p : ℤ) •
          SheafOfModules.gradedCast (fun t ↦ (exteriorAlgebraPiece t F).obj X) hB
            ((exteriorAlgebraMul F p q').app X x (Hom.app (exteriorKoszulDOf φ hq) X y)) := by
  refine exteriorAlgebraPieceVal_injective n F X ?_
  rw [exteriorAlgebraPieceVal_exteriorKoszulDOf_mul φ p q hn X x y _
      (exteriorAlgebraPieceVal_mul F p q X x y),
    exteriorAlgebraPieceVal_add F n X _ _, exteriorAlgebraPieceVal_zsmul F n X _ _,
    exteriorAlgebraPieceVal_gradedCast F hA X _, exteriorAlgebraPieceVal_gradedCast F hB X _,
    exteriorAlgebraPieceVal_mul F p' q X _ _, exteriorAlgebraPieceVal_mul F p q' X _ _,
    exteriorAlgebraPieceVal_exteriorKoszulDOf φ hp X x,
    exteriorAlgebraPieceVal_exteriorKoszulDOf φ hq X y]

end Sectionwise

end PresheafOfModules

/-! ## The sheafified Koszul differential -/

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (F : SheafOfModules.{w} (toRingCat J Osharp))
  (φ : PresheafOfModules.ExteriorFunctional.{v, u, w, w} F.val)

/-- The section of the exterior algebra of `F` that a section of the presheaf of exterior powers
gives. -/
noncomputable abbrev exteriorUnit (n : ℤ) (X : Cᵒᵖ)
    (s : (exteriorAlgebraPiece n F.val).obj X) :
    ((sheafifiedExteriorAlgebra J F).piece n).val.obj X :=
  Hom.app (sheafifyUnit (𝟙 (toRingCat J Osharp).obj) (exteriorAlgebraPiece n F.val)) X s

variable {J F}

/-- The map `exteriorUnit` is additive. -/
theorem exteriorUnit_add (n : ℤ) (X : Cᵒᵖ) (s t : (exteriorAlgebraPiece n F.val).obj X) :
    exteriorUnit J F n X (s + t) = exteriorUnit J F n X s + exteriorUnit J F n X t :=
  map_add _ _ _

/-- The map `exteriorUnit` commutes with integer multiples. -/
theorem exteriorUnit_zsmul (n : ℤ) (X : Cᵒᵖ) (c : ℤ)
    (s : (exteriorAlgebraPiece n F.val).obj X) :
    exteriorUnit J F n X (c • s) = c • exteriorUnit J F n X s :=
  map_zsmul _ _ _

variable (J F)

/-- The Koszul differential of a linear form `φ` on the exterior algebra of `F`, from degree `p` to
degree `q` for `q + 1 = p`. -/
noncomputable def koszulD {p q : ℤ} (h : q + 1 = p) :
    (sheafifiedExteriorAlgebra J F).piece p ⟶ (sheafifiedExteriorAlgebra J F).piece q :=
  (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).map
    (PresheafOfModules.exteriorKoszulDOf φ h)

/-- The Koszul differential commutes with `exteriorUnit`. -/
theorem koszulD_exteriorUnit {p q : ℤ} (h : q + 1 = p) (X : Cᵒᵖ)
    (s : (exteriorAlgebraPiece p F.val).obj X) :
    (koszulD J F φ h).val.app X (exteriorUnit J F p X s) =
      exteriorUnit J F q X (Hom.app (PresheafOfModules.exteriorKoszulDOf φ h) X s) :=
  PresheafOfModules.unit_naturality_apply _ X s

/-- The Koszul differential of a section that comes locally from the presheaf of exterior powers. -/
theorem koszulD_restrict {p q : ℤ} (h : q + 1 = p) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (b : ((sheafifiedExteriorAlgebra J F).piece p).val.obj X)
    (s : (exteriorAlgebraPiece p F.val).obj Y)
    (hs : exteriorUnit J F p Y s = ((sheafifiedExteriorAlgebra J F).piece p).val.map f b) :
    ((sheafifiedExteriorAlgebra J F).piece q).val.map f ((koszulD J F φ h).val.app X b) =
      exteriorUnit J F q Y (Hom.app (PresheafOfModules.exteriorKoszulDOf φ h) Y s) := by
  rw [← PresheafOfModules.naturality_apply, ← hs, koszulD_exteriorUnit]

/-- The square of the Koszul differential is zero. -/
theorem koszulD_comp_koszulD {p q r : ℤ} (h : q + 1 = p) (h' : r + 1 = q) :
    koszulD J F φ h ≫ koszulD J F φ h' = 0 := by
  refine sheafification_hom_ext_apply (𝟙 (toRingCat J Osharp).obj) fun X s ↦ ?_
  change (koszulD J F φ h').val.app X ((koszulD J F φ h).val.app X (exteriorUnit J F p X s)) = _
  rw [koszulD_exteriorUnit, koszulD_exteriorUnit, ← PresheafOfModules.comp_app_apply,
    PresheafOfModules.exteriorKoszulDOf_comp_exteriorKoszulDOf]
  exact map_zero _

/-- The inclusion of `F` into its exterior algebra on sections. -/
theorem sheafifiedExteriorGenerator_apply (U : Cᵒᵖ) (e : F.val.obj U) :
    (sheafifiedExteriorGenerator J F).val.app U e =
      exteriorUnit J F 1 U (Hom.app (exteriorAlgebraGen F.val) U e) := by
  refine Eq.trans (congrArg (fun t ↦ ((exteriorAlgebraGradedAlgebra F.val).sheafifyGen
      (𝟙 (toRingCat J Osharp).obj) (exteriorAlgebraGen F.val)).val.app U t)
      (PresheafOfModules.sheafifyCounitIso_inv_apply (𝟙 (toRingCat J Osharp).obj) F U e)) ?_
  exact (exteriorAlgebraGradedAlgebra F.val).sheafifyGen_unit _ _ U e

/-- In degree one, the Koszul differential of `φ` sends a section `e` of `F` to `φ e`. -/
theorem koszulD_exteriorGenerator (U : Cᵒᵖ) (e : F.val.obj U) :
    (sheafifiedExteriorPieceZeroIso J F).hom.val.app U
        ((koszulD J F φ (show (0 : ℤ) + 1 = 1 by norm_num)).val.app U
          ((sheafifiedExteriorGenerator J F).val.app U e)) = φ.dual U e := by
  rw [sheafifiedExteriorGenerator_apply, koszulD_exteriorUnit]
  refine (PresheafOfModules.sheafifyCounitIso_map_comp_apply (𝟙 (toRingCat J Osharp).obj)
    (SheafOfModules.unit (toRingCat J Osharp)) (exteriorAlgebraPieceZeroIso F.val).hom
    U _).trans ?_
  refine (exteriorAlgebraPieceZeroIso_hom_apply F.val U _).trans ?_
  rw [exteriorAlgebraPieceVal_exteriorKoszulDOf φ _ U _, exteriorAlgebraPieceVal_gen,
    Koszul.contraction, CliffordAlgebra.contractLeft_ι]
  exact ExteriorAlgebra.algebraMap_leftInverse
    (R := (Osharp.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U) (F.val.obj U) (φ.dual U e)

/-- The map `exteriorUnit` commutes with the sum of two sections in equal degrees. -/
private theorem exteriorUnit_gradedCast_add_zsmul {m m' n : ℤ} (hA : m = n) (hB : m' = n)
    (X : Cᵒᵖ) (c : ℤ) (a : (exteriorAlgebraPiece m F.val).obj X)
    (b : (exteriorAlgebraPiece m' F.val).obj X) :
    exteriorUnit J F n X (gradedCast (fun t ↦ (exteriorAlgebraPiece t F.val).obj X) hA a +
        c • gradedCast (fun t ↦ (exteriorAlgebraPiece t F.val).obj X) hB b) =
      gradedCast (fun t ↦ ((sheafifiedExteriorAlgebra J F).piece t).val.obj X) hA
          (exteriorUnit J F m X a) +
        c • gradedCast (fun t ↦ ((sheafifiedExteriorAlgebra J F).piece t).val.obj X) hB
          (exteriorUnit J F m' X b) := by
  subst hA hB
  exact (exteriorUnit_add _ X a _).trans (congrArg _ (exteriorUnit_zsmul _ X c b))

/-- The graded Leibniz rule for the Koszul differential. -/
theorem koszulD_mul {p q p' q' n : ℤ} (hp : p' + 1 = p) (hq : q' + 1 = q) (hn : n + 1 = p + q)
    (hA : p' + q = n) (hB : p + q' = n) (U : Cᵒᵖ)
    (x : ((sheafifiedExteriorAlgebra J F).piece p).val.obj U)
    (y : ((sheafifiedExteriorAlgebra J F).piece q).val.obj U) :
    (koszulD J F φ hn).val.app U (((sheafifiedExteriorAlgebra J F).mul p q).app U x y) =
      gradedCast (fun t ↦ ((sheafifiedExteriorAlgebra J F).piece t).val.obj U) hA
          (((sheafifiedExteriorAlgebra J F).mul p' q).app U
            ((koszulD J F φ hp).val.app U x) y) +
        (Int.negOnePow p : ℤ) •
          gradedCast (fun t ↦ ((sheafifiedExteriorAlgebra J F).piece t).val.obj U) hB
            (((sheafifiedExteriorAlgebra J F).mul p q').app U x
              ((koszulD J F φ hq).val.app U y)) := by
  refine DCAG.eq_of_isSeparated ((sheafifiedExteriorAlgebra J F).piece n)
    (J.intersection_covering (DCAG.liftSieve_mem _ (exteriorAlgebraPiece p F.val) x)
      (DCAG.liftSieve_mem _ (exteriorAlgebraPiece q F.val) y)) ?_
  rintro Y f ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩
  have hx : exteriorUnit J F p (op Y) x₀ =
    ((sheafifiedExteriorAlgebra J F).piece p).val.map f.op x := hx₀
  have hy : exteriorUnit J F q (op Y) y₀ =
    ((sheafifiedExteriorAlgebra J F).piece q).val.map f.op y := hy₀
  have hxy := ((exteriorAlgebraGradedAlgebra F.val).sheafify_mul_restrict
    (𝟙 (toRingCat J Osharp).obj) p q f.op x y x₀ y₀ hx hy).symm
  have hdx := (koszulD_restrict J F φ hp f.op x x₀ hx).symm
  have hdy := (koszulD_restrict J F φ hq f.op y y₀ hy).symm
  have hR1 := (exteriorAlgebraGradedAlgebra F.val).sheafify_mul_restrict
    (𝟙 (toRingCat J Osharp).obj) p' q f.op _ y _ y₀ hdx hy
  have hR2 := (exteriorAlgebraGradedAlgebra F.val).sheafify_mul_restrict
    (𝟙 (toRingCat J Osharp).obj) p q' f.op x _ x₀ _ hx hdy
  refine (koszulD_restrict J F φ hn f.op _ _ hxy).trans ((congrArg (exteriorUnit J F n (op Y))
    (PresheafOfModules.exteriorKoszulDOf_mul F.val φ hp hq hn hA hB (op Y) x₀ y₀)).trans
      ((exteriorUnit_gradedCast_add_zsmul J F hA hB (op Y) _ _ _).trans (Eq.trans ?_
        (restriction_gradedCast_add_zsmul (fun t ↦ (sheafifiedExteriorAlgebra J F).piece t)
          hA hB f.op _ _ _).symm)))
  exact congrArg₂ (fun a b ↦
    gradedCast (fun t ↦ ((sheafifiedExteriorAlgebra J F).piece t).val.obj (op Y)) hA a +
      (Int.negOnePow p : ℤ) •
        gradedCast (fun t ↦ ((sheafifiedExteriorAlgebra J F).piece t).val.obj (op Y)) hB b)
    hR1.symm hR2.symm


end SheafOfModules

end
