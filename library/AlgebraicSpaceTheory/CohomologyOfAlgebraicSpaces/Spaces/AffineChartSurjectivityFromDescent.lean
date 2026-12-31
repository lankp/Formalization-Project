/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineChartSurjectivityFromDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteTypeChartSections

/-!
# Surjectivity on sections over affine charts by faithfully flat descent

An epimorphism of quasi-coherent modules on an algebraic space is surjective on the sections over
each affine étale chart.  A section of the target lifts on a finite affine covering family of the
chart, and membership in the image of a linear map descends along a faithfully flat ring map.

## Main results

* `jointlyDetectsRange_of_isCartesianOnAffineCharts`: a finite jointly faithfully flat family of
  affine charts detects the image of a morphism of modules that are cartesian on affine charts.
* `surjective_val_app_of_epi_of_isCartesianOnAffineCharts`: the surjectivity for such modules.
* `surjective_val_app_of_epi_of_isQuasicoherentOnSite`: the surjectivity for quasi-coherent modules.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03DW, 03DX
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-! ### Joint detection of images along a finite faithfully flat family of charts -/

/-- A finite jointly faithfully flat family of affine étale charts detects the image of a morphism
whose source and target are cartesian on affine charts. -/
theorem jointlyDetectsRange_of_isCartesianOnAffineCharts {P Q : Modules.{u, u} B S hS F hF}
    (q : P ⟶ Q) (hP : IsCartesianOnAffineCharts P) (hQ : IsCartesianOnAffineCharts Q)
    {W : SmallEtale B S hS F}
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W))
    {n : ℕ} {z : Fin n → SmallEtale B S hS F} (φ : ∀ i, z i ⟶ W)
    (hz : ∀ i, IsAffine
      ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (z i)))
    (hff : (RingHom.pi fun i ↦ chartRestrict (hF := hF) (φ i)).FaithfullyFlat) :
    SheafOfModules.JointlyDetectsRange.{0} q φ := by
  intro y hy
  let algI : ∀ i, Algebra (chartRing B S hS F hF W) (chartRing B S hS F hF (z i)) :=
    fun i ↦ chartAlgebra (hF := hF) (φ i)
  let modP : ∀ i, Module (chartRing B S hS F hF W) (P.val.obj (op (z i))) :=
    fun i ↦ chartSectionsModule P (φ i)
  let modQ : ∀ i, Module (chartRing B S hS F hF W) (Q.val.obj (op (z i))) :=
    fun i ↦ chartSectionsModule Q (φ i)
  have towP : ∀ i, IsScalarTower (chartRing B S hS F hF W) (chartRing B S hS F hF (z i))
      (P.val.obj (op (z i))) := fun i ↦ chartSections_isScalarTower P (φ i)
  have towQ : ∀ i, IsScalarTower (chartRing B S hS F hF W) (chartRing B S hS F hF (z i))
      (Q.val.obj (op (z i))) := fun i ↦ chartSections_isScalarTower Q (φ i)
  have hFF : Module.FaithfullyFlat (chartRing B S hS F hF W)
      (∀ i, chartRing B S hS F hF (z i)) := hff
  exact Module.BaseChange.mem_range_of_forall_mem_range_of_liftBaseChange
    (chartRing B S hS F hF W) (fun i ↦ chartRing B S hS F hF (z i))
    (PT := P.val.obj (op W)) (NT := Q.val.obj (op W))
    (PW := fun i ↦ P.val.obj (op (z i))) (NW := fun i ↦ Q.val.obj (op (z i)))
    (q.val.app (op W)).hom (fun i ↦ (q.val.app (op (z i))).hom)
    (fun i ↦ chartRestrictLinear P (φ i)) (fun i ↦ chartRestrictLinear Q (φ i))
    (fun i x ↦ (PresheafOfModules.naturality_apply q.val (φ i).op x).symm)
    (fun i ↦ (hP W (z i) hW (hz i) (φ i)).2)
    (fun i ↦ (hQ W (z i) hW (hz i) (φ i)).1)
    fun i ↦ hy i

/-! ### Surjectivity on the sections over an affine chart -/

/-- An epimorphism of `𝒪_F`-modules whose source and target are cartesian on affine charts is
surjective on the sections over every affine étale chart. -/
theorem surjective_val_app_of_epi_of_isCartesianOnAffineCharts
    {P Q : Modules.{u, u} B S hS F hF} (q : P ⟶ Q) (hq : Epi q)
    (hP : IsCartesianOnAffineCharts P) (hQ : IsCartesianOnAffineCharts Q)
    (W : SmallEtale B S hS F)
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W)) :
    Function.Surjective (q.val.app (op W)) := by
  refine SheafOfModules.surjective_val_app_of_epi_of_jointlyDetectsRange.{0} q fun Sv hSv ↦ ?_
  obtain ⟨n, z, φ, hzaff, hzT, hff⟩ :=
    exists_finite_affine_faithfullyFlat_pi_le B S hS F hF hW hSv
  exact ⟨Fin n, z, φ, hzT,
    jointlyDetectsRange_of_isCartesianOnAffineCharts q hP hQ hW φ hzaff hff⟩

/-- An epimorphism of quasi-coherent `𝒪_F`-modules is surjective on the sections over every affine
étale chart. -/
theorem surjective_val_app_of_epi_of_isQuasicoherentOnSite
    {P Q : Modules.{u, u} B S hS F hF} (q : P ⟶ Q) (hq : Epi q)
    (hP : P.IsQuasicoherentOnSite) (hQ : Q.IsQuasicoherentOnSite)
    (W : SmallEtale B S hS F)
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W)) :
    Function.Surjective (q.val.app (op W)) :=
  surjective_val_app_of_epi_of_isCartesianOnAffineCharts q hq
    (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF P hP)
    (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF Q hQ) W hW

end AlgebraicGeometry.Space

end
