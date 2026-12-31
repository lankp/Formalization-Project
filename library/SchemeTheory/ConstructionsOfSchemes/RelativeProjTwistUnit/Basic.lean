/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjTwistUnit/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.PullbackGradedAlgebra
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.ZeroTwist
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistQcoh.Basic
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
import SchemeTheory.ConstructionsOfSchemes.ProjTwistTheta.DegreeSection
import SchemeTheory.ConstructionsOfSchemes.RelativeTwistRigidity.Basic
import SchemeTheory.ConstructionsOfSchemes.ThetaMultiplicative.Basic

/-!
# The twist of degree zero on a relative `Proj` is the structure sheaf

Let `S` be a scheme, `A` a quasi-coherent graded `𝒪_S`-algebra in nonnegative degrees, and `D` the
algebra of twists on the relative `Proj` of `A` with its identifications with the twists on the
charts (`DCAG.AlgebraicGeometry.RelativeProjTwists.TwistData`). The unit `𝒪 ⟶ 𝒪(0)` of this algebra
is an isomorphism: on a chart it is the unit of the algebra of twists on an absolute `Proj`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjTwistUnit.pieceZeroIsoUnit`: the isomorphism `𝒪(0) ≅ 𝒪`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjTwistUnit.isIso_oneHom`: the unit of the algebra of twists is
  an isomorphism.
* `DCAG.AlgebraicGeometry.RelativeProjTwistUnit.pieceZeroIsoUnit_one`: the isomorphism `𝒪(0) ≅ 𝒪`
  sends the unit section to `1`.

## References

* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01MP](https://stacks.math.columbia.edu/tag/01MP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists

namespace DCAG.AlgebraicGeometry.RelativeProjTwistUnit

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

section Absolute

variable {R : Type u} {σ : Type u} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- On an absolute `Proj`, the unit section of `𝒪(0)` is the image of `1` under the comparison
`𝒪 ⟶ 𝒪(0)`. -/
theorem absoluteTwistUnit_eq_unitSection (W : (AlgebraicGeometry.Proj 𝒜).Opens) :
    absoluteTwistUnit 𝒜 W = ProjTwistCompare.unitSection 𝒜 W 1 :=
  Subtype.ext (funext fun x ↦ (ThetaMultiplicative.absoluteTwistUnit_apply 𝒜 W x).trans
    HomogeneousLocalization.val_one.symm)

end Absolute

section Relative

variable {S : Scheme.{u}} {A : SheafGradedAlgebra S}

/-- The components over an open of the two directions of an isomorphism of sheaves of modules are
inverse to each other. -/
private theorem hom_app_inv_app {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat} {X Y : SheafOfModules R} (e : X ≅ Y) (V : Cᵒᵖ) (y : Y.val.obj V) :
    e.hom.val.app V (e.inv.val.app V y) = y :=
  congrFun (congrArg (fun g ↦ ⇑(ConcreteCategory.hom ((SheafOfModules.Hom.val g).app V)))
    e.inv_hom_id) y

/-- On the chart over an affine open `U` of the base, the unit of the algebra of twists is the unit
`𝒪 ⟶ 𝒪(0)` of the algebra of twists on `Proj Γ(A, U)`. -/
theorem chart_oneHom_eq_twistUnitMap (D : TwistData A) (U : S.Opens) (hU : IsAffineOpen U) :
    letI := D.chartData.chart_isOpenImmersion U hU
    (Scheme.Modules.restrictUnitIso ((relativeProj A).chart U hU)).inv ≫
      (Scheme.Modules.restrictFunctor ((relativeProj A).chart U hU)).map
        (SheafOfModules.GradedAlgebra.oneHom D.algebra) ≫
          (D.chartData.chartIso U hU 0).hom =
      ProjTwistCompare.twistUnitMap (A.grading U) := by
  let := D.chartData.chart_isOpenImmersion U hU
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V ↦ ModuleCat.hom_ext
    (LinearMap.ext_ring ?_))
  change (D.chartData.chartIso U hU 0).hom.val.app V
      (((Scheme.Modules.restrictFunctor ((relativeProj A).chart U hU)).map
        (SheafOfModules.GradedAlgebra.oneHom D.algebra)).val.app V
          ((Scheme.Modules.restrictUnitIso ((relativeProj A).chart U hU)).inv.val.app V
            (1 : Γ(AlgebraicGeometry.Proj (A.grading U), V.unop)))) =
    ProjTwistCompare.unitSection (A.grading U) V.unop 1
  have h1 : ((Scheme.Modules.restrictUnitIso ((relativeProj A).chart U hU)).inv.val.app V)
      (1 : Γ(AlgebraicGeometry.Proj (A.grading U), V.unop)) =
      (1 : Γ((relativeProj A).scheme, ((relativeProj A).chart U hU) ''ᵁ V.unop)) :=
    map_one (ConcreteCategory.hom (((relativeProj A).chart U hU).appIso V.unop).inv)
  rw [h1]
  have h2 : (((Scheme.Modules.restrictFunctor ((relativeProj A).chart U hU)).map
      (SheafOfModules.GradedAlgebra.oneHom D.algebra)).val.app V)
      (1 : Γ((relativeProj A).scheme, ((relativeProj A).chart U hU) ''ᵁ V.unop)) =
      D.algebra.one.eval (op (((relativeProj A).chart U hU) ''ᵁ V.unop)) :=
    (SheafOfModules.GradedAlgebra.oneHom_val_app D.algebra
      (op (((relativeProj A).chart U hU) ''ᵁ V.unop)) 1).trans (one_smul _ _)
  rw [h2, ← D.chartIso_one U hU V.unop]
  refine Eq.trans ?_ (absoluteTwistUnit_eq_unitSection (A.grading U) V.unop)
  exact hom_app_inv_app _ _ _

/-- The unit of the algebra of twists is an isomorphism on every chart. -/
theorem isIso_restrict_chart_oneHom (D : TwistData A) (U : S.Opens) (hU : IsAffineOpen U) :
    letI := D.chartData.chart_isOpenImmersion U hU
    IsIso ((Scheme.Modules.restrictFunctor ((relativeProj A).chart U hU)).map
      (SheafOfModules.GradedAlgebra.oneHom D.algebra)) := by
  let := D.chartData.chart_isOpenImmersion U hU
  have hiso := ProjEulerSequence.isIso_twistUnitMap (A.grading U)
  rw [← chart_oneHom_eq_twistUnitMap D U hU] at hiso
  have := (D.chartData.chartIso U hU 0).isIso_hom
  have := (Scheme.Modules.restrictUnitIso ((relativeProj A).chart U hU)).isIso_inv
  exact (isIso_comp_right_iff _ (D.chartData.chartIso U hU 0).hom).1
    ((isIso_comp_left_iff
      (Scheme.Modules.restrictUnitIso ((relativeProj A).chart U hU)).inv _).1 hiso)

/-- The unit of the algebra of twists is an isomorphism over every affine open of the base. -/
theorem isIso_restrict_preimage_oneHom (D : TwistData A) (U : S.Opens) (hU : IsAffineOpen U) :
    IsIso ((Scheme.Modules.restrictFunctor
      ((relativeProj A).toBase ⁻¹ᵁ U).ι).map
        (SheafOfModules.GradedAlgebra.oneHom D.algebra)) := by
  let := D.chartData.chart_isOpenImmersion U hU
  have e : Scheme.Modules.restrictFunctor (((relativeProj A).toBase ⁻¹ᵁ U).ι) ≅
      Scheme.Modules.restrictFunctor ((relativeProj A).chart U hU) ⋙
        Scheme.Modules.restrictFunctor
          (RelativeProjTwistQcoh.chartIsoPreimage (A := A) U hU).hom :=
    (Scheme.Modules.restrictFunctorCongr
      (RelativeProjTwistQcoh.chartIsoPreimage_hom_comp U hU)).symm ≪≫
        Scheme.Modules.restrictFunctorComp _ _
  have := isIso_restrict_chart_oneHom D U hU
  refine (NatIso.isIso_map_iff e (SheafOfModules.GradedAlgebra.oneHom D.algebra)).mpr ?_
  exact Functor.map_isIso (Scheme.Modules.restrictFunctor
    (RelativeProjTwistQcoh.chartIsoPreimage (A := A) U hU).hom) _

/-- The unit `𝒪 ⟶ 𝒪(0)` of the algebra of twists on a relative `Proj` is an isomorphism. -/
theorem isIso_oneHom (D : TwistData A) :
    IsIso (SheafOfModules.GradedAlgebra.oneHom D.algebra) :=
  AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_restrict _
    (fun U : S.affineOpens ↦ (relativeProj A).toBase ⁻¹ᵁ (U.1 : S.Opens))
    (RelativeProjTwistGlue.iSup_toBase_preimage_eq_top (relativeProj A))
    (fun i ↦ isIso_restrict_preimage_oneHom D i.1 i.2)

/-- The isomorphism of the twist of degree zero with the structure sheaf, inverse to the unit of the
algebra of twists. -/
def pieceZeroIsoUnit (D : TwistData A) :
    D.algebra.piece 0 ≅ SheafOfModules.unit
      (DCAG.CategoryTheory.RingedSite.ofScheme (relativeProj A).scheme).ringSheaf :=
  let := isIso_oneHom D
  (asIso (SheafOfModules.GradedAlgebra.oneHom D.algebra)).symm

/-- The isomorphism `pieceZeroIsoUnit` sends the unit section to `1`. -/
theorem pieceZeroIsoUnit_one (D : TwistData A)
    (V : (relativeProj A).scheme.Opensᵒᵖ) :
    (pieceZeroIsoUnit D).hom.val.app V (D.algebra.one.eval V) =
      (1 : Γ((relativeProj A).scheme, V.unop)) := by
  have h : (pieceZeroIsoUnit D).inv.val.app V (1 : Γ((relativeProj A).scheme, V.unop)) =
      D.algebra.one.eval V :=
    (SheafOfModules.GradedAlgebra.oneHom_val_app D.algebra V 1).trans (one_smul _ _)
  rw [← h]
  exact hom_app_inv_app _ _ _

end Relative

end DCAG.AlgebraicGeometry.RelativeProjTwistUnit

end
