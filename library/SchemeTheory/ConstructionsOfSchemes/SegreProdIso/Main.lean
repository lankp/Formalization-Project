/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SegreProdIso/Main.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.SegreChartProduct.Prod
public import SchemeTheory.ConstructionsOfSchemes.SegreProdIso.ChartPullback

/-!
# The Segre embedding

The Segre projection from `Proj` of the Segre product to the product of the two projective spaces is
an isomorphism, and the Segre embedding exists over every scheme ([Stacks, Tag 01WD]).

## Main results

* `DCAG.AlgebraicGeometry.SegreProdIso.isIso_segreProd_restrict`: The Segre projection restricts to
  an isomorphism over `D₊(x_i) × D₊(y_j)`.
* `DCAG.AlgebraicGeometry.SegreProdIso.isIso_segreProd`: The Segre projection to the product is an
  isomorphism.
* `DCAG.AlgebraicGeometry.SegreProdIso.exists_segreEmbedding`: For every scheme `S` there is a
  closed immersion of `ℙⁿ_S ×_S ℙᵐ_S` into `ℙ^{nm+n+m}_S` over `S` ([Stacks, Tag 01WD]).

## References

* [Stacks Project, Tag 01WD](https://stacks.math.columbia.edu/tag/01WD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.RingTheory.SegreProduct DCAG.RingTheory.SegreProjection
open DCAG.AlgebraicGeometry.SegreCharts DCAG.AlgebraicGeometry.SegreProjection
open DCAG.AlgebraicGeometry.SegreChartProduct DCAG.AlgebraicGeometry.SegreGlue

namespace DCAG.AlgebraicGeometry.SegreProdIso

universe u

section Main

attribute [local instance] MvPolynomial.gradedAlgebra
  DCAG.RingTheory.SegreProduct.gradingGradedAlgebra

variable (n m : ℕ) (p : Fin (n + 1) × Fin (m + 1))

/-! ### The base of the cospan -/

/-- The whole of the terminal scheme, as an open subscheme of it, is terminal. -/
def isTerminalTopOpensTerminal :
    IsTerminal ((⊤ : (⊤_ Scheme.{u}).Opens).toScheme) :=
  IsTerminal.ofIso terminalIsTerminal (Scheme.topIso (⊤_ Scheme.{u})).symm

/-- A standard open of the first factor lies over the whole of the terminal scheme. -/
theorem le_preimage_top_left :
    AlgebraicGeometry.Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))
        (MvPolynomial.X p.1) ≤
      terminal.from (projectiveSpaceAtUniverse.{u} n) ⁻¹ᵁ ⊤ :=
  le_top.trans_eq (Scheme.Hom.preimage_top _).symm

/-- A standard open of the second factor lies over the whole of the terminal scheme. -/
theorem le_preimage_top_right :
    AlgebraicGeometry.Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) (ULift.{u} ℤ))
        (MvPolynomial.X p.2) ≤
      terminal.from (projectiveSpaceAtUniverse.{u} m) ⁻¹ᵁ ⊤ :=
  le_top.trans_eq (Scheme.Hom.preimage_top _).symm

/-- The left leg of the cospan: the structure morphism of the first factor, restricted to a
standard open. -/
def baseLeft :
    (AlgebraicGeometry.Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))
        (MvPolynomial.X p.1)).toScheme ⟶ (⊤ : (⊤_ Scheme.{u}).Opens).toScheme :=
  (terminal.from (projectiveSpaceAtUniverse.{u} n)).resLE ⊤
    (AlgebraicGeometry.Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) (MvPolynomial.X p.1))
    (le_preimage_top_left.{u} n m p)

/-- The right leg of the cospan. -/
def baseRight :
    (AlgebraicGeometry.Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) (ULift.{u} ℤ))
        (MvPolynomial.X p.2)).toScheme ⟶ (⊤ : (⊤_ Scheme.{u}).Opens).toScheme :=
  (terminal.from (projectiveSpaceAtUniverse.{u} m)).resLE ⊤
    (AlgebraicGeometry.Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) (ULift.{u} ℤ)) (MvPolynomial.X p.2))
    (le_preimage_top_right.{u} n m p)

/-! ### The product open of the target is the fibre product -/

/-- The open `D₊(x_i) × D₊(y_j)` is the intersection of the inverse images of `D₊(x_i)` and
`D₊(y_j)`. -/
theorem segreProdTargetOpen_eq_inf :
    segreProdTargetOpen.{u} n m p =
      (pullback.fst (terminal.from (projectiveSpaceAtUniverse.{u} n))
            (terminal.from (projectiveSpaceAtUniverse.{u} m)) ⁻¹ᵁ
          AlgebraicGeometry.Proj.basicOpen
            (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))
            (MvPolynomial.X p.1)) ⊓
        (pullback.snd (terminal.from (projectiveSpaceAtUniverse.{u} n))
            (terminal.from (projectiveSpaceAtUniverse.{u} m)) ⁻¹ᵁ
          AlgebraicGeometry.Proj.basicOpen
            (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) (ULift.{u} ℤ))
            (MvPolynomial.X p.2)) :=
  rfl

/-- The product open `D₊(x_i) × D₊(y_j)` of the target lies over `D₊(x_i)`. -/
theorem targetOpen_le_preimage_left :
    segreProdTargetOpen.{u} n m p ≤
      pullback.fst (terminal.from (projectiveSpaceAtUniverse.{u} n))
          (terminal.from (projectiveSpaceAtUniverse.{u} m)) ⁻¹ᵁ
        AlgebraicGeometry.Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))
          (MvPolynomial.X p.1) :=
  (segreProdTargetOpen_eq_inf.{u} n m p).trans_le inf_le_left

/-- The product open `D₊(x_i) × D₊(y_j)` of the target lies over `D₊(y_j)`. -/
theorem targetOpen_le_preimage_right :
    segreProdTargetOpen.{u} n m p ≤
      pullback.snd (terminal.from (projectiveSpaceAtUniverse.{u} n))
          (terminal.from (projectiveSpaceAtUniverse.{u} m)) ⁻¹ᵁ
        AlgebraicGeometry.Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) (ULift.{u} ℤ))
          (MvPolynomial.X p.2) :=
  (segreProdTargetOpen_eq_inf.{u} n m p).trans_le inf_le_right

/-- The first projection of the product open `D₊(x_i) × D₊(y_j)` of the target. -/
def targetProjLeft :
    (segreProdTargetOpen.{u} n m p).toScheme ⟶
      (AlgebraicGeometry.Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))
        (MvPolynomial.X p.1)).toScheme :=
  (pullback.fst (terminal.from (projectiveSpaceAtUniverse.{u} n))
      (terminal.from (projectiveSpaceAtUniverse.{u} m))).resLE
    (AlgebraicGeometry.Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) (MvPolynomial.X p.1))
    (segreProdTargetOpen.{u} n m p) (targetOpen_le_preimage_left.{u} n m p)

/-- The second projection of the product open `D₊(x_i) × D₊(y_j)` of the target. -/
def targetProjRight :
    (segreProdTargetOpen.{u} n m p).toScheme ⟶
      (AlgebraicGeometry.Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) (ULift.{u} ℤ))
        (MvPolynomial.X p.2)).toScheme :=
  (pullback.snd (terminal.from (projectiveSpaceAtUniverse.{u} n))
      (terminal.from (projectiveSpaceAtUniverse.{u} m))).resLE
    (AlgebraicGeometry.Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) (ULift.{u} ℤ)) (MvPolynomial.X p.2))
    (segreProdTargetOpen.{u} n m p) (targetOpen_le_preimage_right.{u} n m p)

/-- The first projection of the product open is the first projection of the target. -/
theorem targetProjLeft_ι :
    targetProjLeft.{u} n m p ≫
        (AlgebraicGeometry.Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))
          (MvPolynomial.X p.1)).ι =
      (segreProdTargetOpen.{u} n m p).ι ≫
        pullback.fst (terminal.from (projectiveSpaceAtUniverse.{u} n))
          (terminal.from (projectiveSpaceAtUniverse.{u} m)) :=
  Scheme.Hom.resLE_comp_ι _ _

/-- The second projection of the product open is the second projection of the target. -/
theorem targetProjRight_ι :
    targetProjRight.{u} n m p ≫
        (AlgebraicGeometry.Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) (ULift.{u} ℤ))
          (MvPolynomial.X p.2)).ι =
      (segreProdTargetOpen.{u} n m p).ι ≫
        pullback.snd (terminal.from (projectiveSpaceAtUniverse.{u} n))
          (terminal.from (projectiveSpaceAtUniverse.{u} m)) :=
  Scheme.Hom.resLE_comp_ι _ _

/-- The product open of the target is the product of the two standard opens. -/
theorem isPullback_targetProj :
    IsPullback (targetProjLeft.{u} n m p) (targetProjRight.{u} n m p)
      (baseLeft.{u} n m p) (baseRight.{u} n m p) :=
  Scheme.Hom.isPullback_resLE
    (IsPullback.of_hasPullback (terminal.from (projectiveSpaceAtUniverse.{u} n))
      (terminal.from (projectiveSpaceAtUniverse.{u} m)))
    (le_preimage_top_right.{u} n m p) (le_preimage_top_left.{u} n m p)
    (segreProdTargetOpen_eq_inf.{u} n m p)

/-! ### The inverse image of the product open is the fibre product -/

/-- The first glued Segre projection on the inverse image of the product open, which is the
standard chart `D₊(x_i y_j)`. -/
def preimageProjLeft :
    (segreProd.{u} n m ⁻¹ᵁ segreProdTargetOpen.{u} n m p).toScheme ⟶
      (AlgebraicGeometry.Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))
        (MvPolynomial.X p.1)).toScheme :=
  (Scheme.isoOfEq _ (segreProd_preimage_segreProdTargetOpen.{u} n m p)).hom ≫
    chartProjLeft.{u} n m p

/-- The second glued Segre projection on the inverse image of the product open. -/
def preimageProjRight :
    (segreProd.{u} n m ⁻¹ᵁ segreProdTargetOpen.{u} n m p).toScheme ⟶
      (AlgebraicGeometry.Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) (ULift.{u} ℤ))
        (MvPolynomial.X p.2)).toScheme :=
  (Scheme.isoOfEq _ (segreProd_preimage_segreProdTargetOpen.{u} n m p)).hom ≫
    chartProjRight.{u} n m p

/-- The first projection on the inverse image of the product open is the glued Segre
projection. -/
theorem preimageProjLeft_ι :
    preimageProjLeft.{u} n m p ≫
        (AlgebraicGeometry.Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))
          (MvPolynomial.X p.1)).ι =
      (segreProd.{u} n m ⁻¹ᵁ segreProdTargetOpen.{u} n m p).ι ≫
        projLeftGlued (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) :=
  (Category.assoc _ _ _).trans
    ((congrArg (fun k ↦ (Scheme.isoOfEq _
            (segreProd_preimage_segreProdTargetOpen.{u} n m p)).hom ≫ k)
          (chartProjLeft_ι.{u} n m p)).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (fun k ↦ k ≫ projLeftGlued (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)))
          (Scheme.isoOfEq_hom_ι _
            (segreProd_preimage_segreProdTargetOpen.{u} n m p)))))

/-- The second projection on the inverse image of the product open is the glued Segre
projection. -/
theorem preimageProjRight_ι :
    preimageProjRight.{u} n m p ≫
        (AlgebraicGeometry.Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) (ULift.{u} ℤ))
          (MvPolynomial.X p.2)).ι =
      (segreProd.{u} n m ⁻¹ᵁ segreProdTargetOpen.{u} n m p).ι ≫
        projRightGlued (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) :=
  (Category.assoc _ _ _).trans
    ((congrArg (fun k ↦ (Scheme.isoOfEq _
            (segreProd_preimage_segreProdTargetOpen.{u} n m p)).hom ≫ k)
          (chartProjRight_ι.{u} n m p)).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (fun k ↦ k ≫ projRightGlued (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)))
          (Scheme.isoOfEq_hom_ι _
            (segreProd_preimage_segreProdTargetOpen.{u} n m p)))))

/-- The inverse image of the product open is the product of the two standard opens, by
`DCAG.AlgebraicGeometry.SegreProdIso.isPullback_chartProj` transported along
`DCAG.AlgebraicGeometry.SegreChartProduct.segreProd_preimage_segreProdTargetOpen`. -/
theorem isPullback_preimageProj :
    IsPullback (preimageProjLeft.{u} n m p) (preimageProjRight.{u} n m p)
      (baseLeft.{u} n m p) (baseRight.{u} n m p) :=
  (isPullback_chartProj.{u} n m p).of_iso
    (Scheme.isoOfEq _ (segreProd_preimage_segreProdTargetOpen.{u} n m p)).symm
    (Iso.refl _) (Iso.refl _) (Scheme.topIso (⊤_ Scheme.{u})).symm
    ((Category.comp_id _).trans (Iso.inv_hom_id_assoc _ _).symm)
    ((Category.comp_id _).trans (Iso.inv_hom_id_assoc _ _).symm)
    (isTerminalTopOpensTerminal.hom_ext _ _) (isTerminalTopOpensTerminal.hom_ext _ _)

/-! ### The restricted Segre projection is an isomorphism -/

/-- The canonical comparison of the two fibre-product descriptions: the inverse image of the
product open and the product open itself. -/
def chartIsoTargetOpen :
    (segreProd.{u} n m ⁻¹ᵁ segreProdTargetOpen.{u} n m p).toScheme ≅
      (segreProdTargetOpen.{u} n m p).toScheme :=
  IsPullback.isoIsPullback _ _ (isPullback_preimageProj.{u} n m p)
    (isPullback_targetProj.{u} n m p)

/-- The comparison isomorphism `chartIsoTargetOpen` followed by the first projection of the
product open is the first glued Segre projection. -/
theorem chartIsoTargetOpen_hom_targetProjLeft :
    (chartIsoTargetOpen.{u} n m p).hom ≫ targetProjLeft.{u} n m p =
      preimageProjLeft.{u} n m p :=
  IsPullback.isoIsPullback_hom_fst _ _ (isPullback_preimageProj.{u} n m p)
    (isPullback_targetProj.{u} n m p)

/-- The comparison isomorphism `chartIsoTargetOpen` followed by the second projection of the
product open is the second glued Segre projection. -/
theorem chartIsoTargetOpen_hom_targetProjRight :
    (chartIsoTargetOpen.{u} n m p).hom ≫ targetProjRight.{u} n m p =
      preimageProjRight.{u} n m p :=
  IsPullback.isoIsPullback_hom_snd _ _ (isPullback_preimageProj.{u} n m p)
    (isPullback_targetProj.{u} n m p)

/-- The comparison isomorphism is the Segre projection on the inverse image of the product
open. -/
theorem chartIsoTargetOpen_hom_ι :
    (chartIsoTargetOpen.{u} n m p).hom ≫ (segreProdTargetOpen.{u} n m p).ι =
      (segreProd.{u} n m ⁻¹ᵁ segreProdTargetOpen.{u} n m p).ι ≫ segreProd.{u} n m := by
  refine pullback.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans <|
      (congrArg ((chartIsoTargetOpen.{u} n m p).hom ≫ ·) (targetProjLeft_ι.{u} n m p).symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) (chartIsoTargetOpen_hom_targetProjLeft.{u} n m p)).trans <|
      (preimageProjLeft_ι.{u} n m p).trans <|
      (congrArg (_ ≫ ·) (segreProd_fst.{u} n m).symm).trans (Category.assoc _ _ _).symm
  · exact (Category.assoc _ _ _).trans <|
      (congrArg ((chartIsoTargetOpen.{u} n m p).hom ≫ ·)
        (targetProjRight_ι.{u} n m p).symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) (chartIsoTargetOpen_hom_targetProjRight.{u} n m p)).trans <|
      (preimageProjRight_ι.{u} n m p).trans <|
      (congrArg (_ ≫ ·) (segreProd_snd.{u} n m).symm).trans (Category.assoc _ _ _).symm

/-- The Segre projection restricts to an isomorphism over `D₊(x_i) × D₊(y_j)`. -/
theorem isIso_segreProd_restrict :
    IsIso (segreProd.{u} n m ∣_ segreProdTargetOpen.{u} n m p) := by
  have heq : segreProd.{u} n m ∣_ segreProdTargetOpen.{u} n m p =
      (chartIsoTargetOpen.{u} n m p).hom := by
    rw [← cancel_mono (segreProdTargetOpen.{u} n m p).ι, morphismRestrict_ι,
      chartIsoTargetOpen_hom_ι]
  rw [heq]
  infer_instance

/-! ### The Segre embedding -/

/-- The Segre projection to the product is an isomorphism. -/
theorem isIso_segreProd : IsIso (segreProd.{u} n m) :=
  isIso_segreProd_of_restrict n m (isIso_segreProd_restrict.{u} n m)

/-- For every scheme `S` there is a closed immersion of `ℙⁿ_S ×_S ℙᵐ_S` into `ℙ^{nm+n+m}_S` over `S`
([Stacks, Tag 01WD]). -/
@[stacks 01WD, ega "II 4.3.3"]
theorem exists_segreEmbedding (S : Scheme.{u}) :
    ∃ f : pullback ((projectiveSpaceOver n S) ↘ S) ((projectiveSpaceOver m S) ↘ S) ⟶
        projectiveSpaceOver (n * m + n + m) S,
      IsClosedImmersion f ∧
        f ≫ ((projectiveSpaceOver (n * m + n + m) S) ↘ S) =
          pullback.fst ((projectiveSpaceOver n S) ↘ S) ((projectiveSpaceOver m S) ↘ S) ≫
            ((projectiveSpaceOver n S) ↘ S) :=
  exists_segreEmbedding_of_isIso_segreProd n m S (isIso_segreProd.{u} n m)

end Main

end DCAG.AlgebraicGeometry.SegreProdIso
