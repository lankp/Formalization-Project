/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PsiCompat/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import SchemeTheory.ConstructionsOfSchemes.TwistDataFromChart.Basic
public import SchemeTheory.MoreOnMorphisms.Morphisms.PseudoCoherent

/-!
# The maps from the graded algebra to the twists preserve units and products

Let `A` be a quasi-coherent graded algebra over a scheme `S` and `B` a graded algebra on its
relative `Proj` whose restrictions to the `Proj A(U)`, for `U` affine, are the twisting sheaves.
Maps `ψ` from the homogeneous parts of `A` to those of `B` which carry a homogeneous section to the
corresponding section of the twists over each affine open preserve units and products, so they
define a twist datum.

## Main definitions

* `PsiChart`: over every affine open `U` of the base, the isomorphism of `B` with the twisting
  sheaves on `Proj A(U)` carries the global section defined by a homogeneous section `a` to `ψ(a)`.
* `mk`: the twist datum of a graded algebra `B` with isomorphisms `D` to the twisting sheaves on
  each `Proj A(U)`, compatible with products, and maps `psi` from the homogeneous parts of `A`
  compatible with `D`.

## Main results

* `psi_one`: the map `ψ` preserves the unit over every open of the base.
* `psi_mul_eq`: the maps `ψ` preserve products over every open of the base.
* `psi_mul`: the maps `ψ` preserve products over every open of the base, as a heterogeneous equality
  of sections of the parts of degree `n + m`.
* `psi_one_affine`: the map `ψ` preserves the unit over an affine open of the base.
* `psi_mul_affine`: the maps `ψ` preserve products over an affine open of the base.

## References

* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01MP](https://stacks.math.columbia.edu/tag/01MP)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists
open DCAG.AlgebraicGeometry.TwistDataFromChart

namespace DCAG.AlgebraicGeometry.ProjTwistCompatibility

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {S : Scheme.{u}} {A : SheafGradedAlgebra S}
  {algebra : SchemeGradedAlgebra (relativeProj A).scheme}

/-! ### Transport along an equality of opens -/

/-- Sections over equal opens are heterogeneously equal if one is the transport of the other. -/
theorem heq_of_eq_eqRec_symm {n : ℤ} {W₁ W₂ : (relativeProj A).scheme.Opens}
    (e : W₁ = W₂) {x : (algebra.piece n).val.obj (op W₁)}
    {y : (algebra.piece n).val.obj (op W₂)} (h : x = e.symm ▸ y) : HEq x y := by
  cases e
  exact heq_of_eq h

/-- The product of two transported sections is the transport of their product. -/
theorem mul_app_eqRec {i j : ℤ} {W₁ W₂ : (relativeProj A).scheme.Opens} (e : W₁ = W₂)
    (x : (algebra.piece i).val.obj (op W₂)) (y : (algebra.piece j).val.obj (op W₂)) :
    (algebra.mul i j).app (op W₁)
        (e.symm ▸ x : (algebra.piece i).val.obj (op W₁))
        (e.symm ▸ y : (algebra.piece j).val.obj (op W₁)) =
      (e.symm ▸ (algebra.mul i j).app (op W₂) x y :
        (algebra.piece (i + j)).val.obj (op W₁)) := by
  cases e
  rfl

/-- Transport along an equality of opens is injective. -/
theorem eqRec_symm_inj {i : ℤ} {W₁ W₂ : (relativeProj A).scheme.Opens} (e : W₁ = W₂)
    {x y : (algebra.piece i).val.obj (op W₂)}
    (h : (e.symm ▸ x : (algebra.piece i).val.obj (op W₁)) =
      (e.symm ▸ y : (algebra.piece i).val.obj (op W₁))) : x = y := by
  cases e
  exact h

/-! ### The maps on homogeneous sections -/

variable (D : ChartData A algebra)

/-- Over every affine open `U` of the base, the isomorphism of `B` with the twisting sheaves on
`Proj A(U)` carries the global section defined by a homogeneous section `a` to `ψ(a)`. -/
def PsiChart
    (psi : ∀ n : ℕ, A.piece (n : ℤ) ⟶
      (Scheme.Modules.pushforward (relativeProj A).toBase).obj (algebra.piece (n : ℤ))) : Prop :=
  ∀ (U : S.Opens) (hU : IsAffineOpen U) (n : ℕ) (a : A.sectionPieces U n),
    letI := D.chart_isOpenImmersion U hU
    D.mapSection U hU (n : ℤ) ⊤
      (degreeSection (A.grading U) n
        ⟨DirectSum.of (A.sectionPieces U) n a, A.of_mem_grading U a⟩) =
      (D.chart_range U hU).symm ▸ ((psi n).val.app (op U) a)

variable {D}
  {psi : ∀ n : ℕ, A.piece (n : ℤ) ⟶
    (Scheme.Modules.pushforward (relativeProj A).toBase).obj (algebra.piece (n : ℤ))}

/-- The inverse image of `U` is covered by the inverse images of the affine opens contained in `U`.
-/
private theorem preimage_le_iSup_affineOpens (U : S.Opens) :
    (relativeProj A).toBase ⁻¹ᵁ U ≤ ⨆ i : {V : S.affineOpens // V.1 ≤ U},
      (relativeProj A).toBase ⁻¹ᵁ (i.1.1 : S.Opens) :=
  le_of_eq <| (congrArg ((relativeProj A).toBase ⁻¹ᵁ ·)
    (iSup_affineOpens_subtype_eq U).symm).trans (Scheme.Hom.preimage_iSup _ _)

/-! ### The unit -/

/-- The map `ψ` preserves the unit over an affine open of the base. -/
theorem psi_one_affine (hD : IsGradedChartIso D) (hpsi : PsiChart D psi) (U : S.Opens)
    (hU : IsAffineOpen U) :
    (psi 0).val.app (op U) (A.one U) =
      algebra.one.eval (op ((relativeProj A).toBase ⁻¹ᵁ U)) := by
  let := D.chart_isOpenImmersion U hU
  have h1 : HEq (D.mapSection U hU ((0 : ℕ) : ℤ) ⊤
      (degreeSection (A.grading U) 0
        ⟨DirectSum.of (A.sectionPieces U) 0 (A.one U), A.of_mem_grading U (A.one U)⟩))
      ((psi 0).val.app (op U) (A.one U)) :=
    heq_of_eq_eqRec_symm (D.chart_range U hU) (hpsi U hU 0 (A.one U))
  have h2 : D.mapSection U hU ((0 : ℕ) : ℤ) ⊤
      (degreeSection (A.grading U) 0
        ⟨DirectSum.of (A.sectionPieces U) 0 (A.one U), A.of_mem_grading U (A.one U)⟩) =
      algebra.one.eval (op ((relativeProj A).chart U hU ''ᵁ ⊤)) := by
    refine Eq.trans ?_ (hD.2 U hU ⊤)
    exact congrArg (D.mapSection U hU ((0 : ℕ) : ℤ) ⊤)
      (absoluteTwistUnit_top (A.grading U)).symm
  have h3 : HEq (algebra.one.eval (op ((relativeProj A).chart U hU ''ᵁ ⊤)))
      (algebra.one.eval (op ((relativeProj A).toBase ⁻¹ᵁ U))) :=
    congr_arg_heq (fun W ↦ algebra.one.eval (op W)) (D.chart_range U hU)
  exact eq_of_heq (h1.symm.trans ((heq_of_eq h2).trans h3))

/-- The map `ψ` preserves the unit over every open of the base. -/
theorem psi_one (hD : IsGradedChartIso D) (hpsi : PsiChart D psi) (U : S.Opens) :
    (psi 0).val.app (op U) (A.one U) =
      algebra.one.eval (op ((relativeProj A).toBase ⁻¹ᵁ U)) := by
  refine TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf (algebra.piece ((0 : ℕ) : ℤ)).isSheaf
    (fun i : {V : S.affineOpens // V.1 ≤ U} ↦ (relativeProj A).toBase ⁻¹ᵁ (i.1.1 : S.Opens))
    (fun i ↦ Scheme.Hom.preimage_mono _ i.2) ?_ fun i ↦ ?_
  · exact preimage_le_iSup_affineOpens U
  · refine Eq.trans ?_ (PresheafOfModules.sections_property algebra.one
      (homOfLE (Scheme.Hom.preimage_mono (relativeProj A).toBase i.2)).op).symm
    refine Eq.trans ?_ (psi_one_affine hD hpsi (i.1.1 : S.Opens) i.1.2)
    refine Eq.trans ?_ (congrArg ((psi 0).val.app (op (i.1.1 : S.Opens))) (A.one_res i.2))
    exact (PresheafOfModules.app_resLE (psi 0).val i.2 (A.one U)).symm

/-! ### The product -/

/-- The maps `ψ` preserve products over an affine open of the base. -/
theorem psi_mul_affine (hD : IsGradedChartIso D) (hpsi : PsiChart D psi) (U : S.Opens)
    (hU : IsAffineOpen U) (n m : ℕ) (a : A.sectionPieces U n) (b : A.sectionPieces U m) :
    (psi (n + m)).val.app (op U)
        ((Int.natCast_add n m).symm ▸ (A.mul (n : ℤ) (m : ℤ)).app U a b) =
      (algebra.mul (n : ℤ) (m : ℤ)).app (op ((relativeProj A).toBase ⁻¹ᵁ U))
        ((psi n).val.app (op U) a) ((psi m).val.app (op U) b) := by
  let := D.chart_isOpenImmersion U hU
  refine eqRec_symm_inj (D.chart_range U hU) ?_
  refine Eq.trans (hpsi U hU (n + m) ((A.mul (n : ℤ) (m : ℤ)).app U a b)).symm ?_
  refine Eq.trans ?_ (mul_app_eqRec (D.chart_range U hU)
    ((psi n).val.app (op U) a :
      (algebra.piece (n : ℤ)).val.obj (op ((relativeProj A).toBase ⁻¹ᵁ U)))
    ((psi m).val.app (op U) b :
      (algebra.piece (m : ℤ)).val.obj (op ((relativeProj A).toBase ⁻¹ᵁ U))))
  refine Eq.trans ?_ (TwistRigidity.mul_app_congr algebra (n : ℤ) (m : ℤ)
    (op ((relativeProj A).chart U hU ''ᵁ ⊤)) (hpsi U hU n a) (hpsi U hU m b))
  refine Eq.trans ?_ (hD.1 U hU (n : ℤ) (m : ℤ) ⊤ _ _)
  refine congrArg (D.mapSection U hU ((n : ℤ) + (m : ℤ)) ⊤) ?_
  refine Eq.trans ?_ (absoluteTwistProduct_degreeSection (A.grading U) n m _ _).symm
  exact congrArg (degreeSection (A.grading U) (n + m))
    (Subtype.ext (DirectSum.of_mul_of a b).symm)

/-- The maps `ψ` preserve products over every open of the base. -/
theorem psi_mul_eq (hD : IsGradedChartIso D) (hpsi : PsiChart D psi) (U : S.Opens)
    (n m : ℕ) (a : A.sectionPieces U n) (b : A.sectionPieces U m) :
    (psi (n + m)).val.app (op U)
        ((Int.natCast_add n m).symm ▸ (A.mul (n : ℤ) (m : ℤ)).app U a b) =
      (algebra.mul (n : ℤ) (m : ℤ)).app (op ((relativeProj A).toBase ⁻¹ᵁ U))
        ((psi n).val.app (op U) a) ((psi m).val.app (op U) b) := by
  refine TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf
    (algebra.piece ((n : ℤ) + (m : ℤ))).isSheaf
    (fun i : {V : S.affineOpens // V.1 ≤ U} ↦ (relativeProj A).toBase ⁻¹ᵁ (i.1.1 : S.Opens))
    (fun i ↦ Scheme.Hom.preimage_mono _ i.2) ?_ fun i ↦ ?_
  · exact preimage_le_iSup_affineOpens U
  · refine Eq.trans (PresheafOfModules.app_resLE (psi (n + m)).val i.2 _).symm ?_
    refine Eq.trans (congrArg ((psi (n + m)).val.app (op (i.1.1 : S.Opens)))
      ((A.mul (n : ℤ) (m : ℤ)).naturality i.2 a b)) ?_
    refine Eq.trans (psi_mul_affine hD hpsi (i.1.1 : S.Opens) i.1.2 n m _ _) ?_
    refine Eq.trans (TwistRigidity.mul_app_congr algebra (n : ℤ) (m : ℤ)
      (op ((relativeProj A).toBase ⁻¹ᵁ (i.1.1 : S.Opens)))
      (PresheafOfModules.app_resLE (psi n).val i.2 a)
      (PresheafOfModules.app_resLE (psi m).val i.2 b)) ?_
    exact ((algebra.mul (n : ℤ) (m : ℤ)).naturality
      (homOfLE (Scheme.Hom.preimage_mono (relativeProj A).toBase i.2)).op _ _).symm

/-- The maps `ψ` preserve products over every open of the base, as a heterogeneous equality of
sections of the parts of degree `n + m`. -/
theorem psi_mul (hD : IsGradedChartIso D) (hpsi : PsiChart D psi) (U : S.Opens)
    (n m : ℕ) (a : A.sectionPieces U n) (b : A.sectionPieces U m) :
    HEq
      ((psi (n + m)).val.app (op U)
        ((Int.natCast_add n m).symm ▸ (A.mul (n : ℤ) (m : ℤ)).app U a b))
      ((algebra.mul (n : ℤ) (m : ℤ)).app (op ((relativeProj A).toBase ⁻¹ᵁ U))
        ((psi n).val.app (op U) a) ((psi m).val.app (op U) b)) :=
  heq_of_eq (psi_mul_eq hD hpsi U n m a b)

/-! ### The twist datum -/

/-- The twist datum of a graded algebra `B` with isomorphisms `D` to the twisting sheaves on each
`Proj A(U)`, compatible with products, and maps `psi` from the homogeneous parts of `A` compatible
with `D`. -/
def mk (B : SchemeGradedAlgebra (relativeProj A).scheme) (D : ChartData A B)
    (hD : IsGradedChartIso D)
    (psi : ∀ n : ℕ, A.piece (n : ℤ) ⟶
      (Scheme.Modules.pushforward (relativeProj A).toBase).obj (B.piece (n : ℤ)))
    (hpsi : PsiChart D psi) : TwistData A :=
  TwistDataFromChart.mk B D hD psi (fun U ↦ psi_one hD hpsi U)
    (fun U n m a b ↦ psi_mul hD hpsi U n m a b) hpsi

end DCAG.AlgebraicGeometry.ProjTwistCompatibility

end
