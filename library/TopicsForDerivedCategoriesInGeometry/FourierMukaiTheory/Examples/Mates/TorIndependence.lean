/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.EssentiallyDense
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.TorCharts
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.TorConverse
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.EssentiallyDenseAffine
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.EssentiallyDenseCharts

/-!
# Tor independence and base change: identity squares and flat morphisms

A fibered square of quasi-compact and quasi-separated algebraic spaces is Tor independent if and
only if its base change morphism
`θ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` is an isomorphism ([GL26, Lemma 7.20]).  The hypotheses hold for the
identity square: its charts exist over an affine
object, and its base change morphism is an isomorphism.  The condition on the rings of affine
schemes holds when one of the two morphisms is flat.

## Main results

* `DCAG.Examples.algebra_torIndependent_of_flat`: non-vacuity of the ring hypothesis of
  `torIndependent_of_affine`.
* `DCAG.Examples.isEtale_isSeparated_id`: non-vacuity: the identity of an algebraic space
  is étale and separated.
* `DCAG.Examples.torIndep_of_isIso_theta_nonVacuity`: a square whose base change morphism is an
  isomorphism.
* `DCAG.Examples.nonVacuity_torIndependent_of_thetaIsoAtStructure`: the same for affine schemes.
* `DCAG.Examples.chartData_id`: non-vacuity of `ChartData`: the identity square on the
  space `T = h_{T₀}` represented by an affine object `T₀` carries chart data (all charts
  identities).
* `DCAG.Examples.chartData_id_affine`: `chartData_id` at an affine object, with
  quasi-compactness and quasi-separatedness from `AlgebraicSpace.nonVacuity_affine_univ`.

## References

* [GL26] Lemma 7.20.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 0FXV.
-/

public section

universe u

namespace DCAG.Examples

open _root_.CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.Mates

/-- **Non-vacuity** of the ring hypothesis of `torIndependent_of_affine`: it holds whenever `f` is
flat (AxiomMath's `torIndependent_of_flat_left` and Stacks 0FXV, (1) ⟹ (2), at the affine opens
`⊤`). -/
theorem algebra_torIndependent_of_flat {W U V : Scheme.{u}} [IsAffine W] [IsAffine U] [IsAffine V]
    (f : U ⟶ W) (g : V ⟶ W) [Flat f] :
    letI : Algebra Γ(W, ⊤) Γ(U, ⊤) := (f.appLE ⊤ ⊤ le_top).hom.toAlgebra
    letI : Algebra Γ(W, ⊤) Γ(V, ⊤) := (g.appLE ⊤ ⊤ le_top).hom.toAlgebra
    Algebra.TorIndependent Γ(W, ⊤) Γ(U, ⊤) Γ(V, ⊤) := by
  have h := ((AlgebraicGeometry.torIndependent_tfae f g).out 1 2).1
    (AlgebraicGeometry.torIndependent_of_flat_left f g)
  exact h ⊤ (isAffineOpen_top U) ⊤ (isAffineOpen_top V) ⊤ (isAffineOpen_top W) le_top le_top

section EssentiallyDense

open DCAG.CategoricalPreliminaries
open DCAG.AlgebraicSpace DCAG.BaseChange

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Non-vacuity: the identity of an algebraic space is étale and separated. -/
theorem isEtale_isSeparated_id (X : AlgebraicSpaces B S hS) :
    IsEtale B S hS (𝟙 X : X ⟶ X).hom ∧ IsSeparated B S hS (𝟙 X : X ⟶ X).hom :=
  ⟨isEtale_of_isIso B S hS (𝟙 X.1), isSeparated_of_isIso B S hS (𝟙 X.1)⟩

end EssentiallyDense

section EssentiallyDenseCharts

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of Lemma 7.20, (1) ⟹ (3)**: its hypotheses hold for the identity square on
any object of `Sp` (`θ` is invertible there by Lemma 7.19,
`isIso_theta_of_isEtale_id`). -/
theorem torIndep_of_isIso_theta_nonVacuity (X : Sp B S hS) :
    TorIndep (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom :=
  torIndep_of_isIso_theta (isPullback_id X)
      (isIso_theta_of_isEtale_id X)

end EssentiallyDenseCharts

section EssentiallyDenseAffine

attribute [local instance 10000] HasDerivedCategory.standard

open CochainComplex.DerivedExtensionScalars

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of the affine case of Lemma 7.20, (1) ⟹ (3)**: for every affine object `T₀` of
the site, the identity square on `h_{T₀}` satisfies all hypotheses of
`Mates.torIndependent_of_thetaIsoAtStructure` (`h_{T₀}` is quasi-compact and quasi-separated, the
square is fibered, and `θ` is invertible there by Lemma 7.20, (3) ⟹ (1), the identity being flat).
-/
theorem nonVacuity_torIndependent_of_thetaIsoAtStructure
    (T₀ : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)] :
    ∃ (hT : IsQcqs (Space.representedSpace T₀))
      (sq : IsPullback ((𝟙 _ : (⟨Space.representedSpace T₀, hT⟩ : Sp B S hS) ⟶
          ⟨Space.representedSpace T₀, hT⟩)).hom
        ((𝟙 _ : (⟨Space.representedSpace T₀, hT⟩ : Sp B S hS) ⟶ ⟨Space.representedSpace
            T₀, hT⟩)).hom
        (ObjectProperty.homMk (yoneda.map (𝟙 T₀)) :
          Space.representedSpace T₀ ⟶ Space.representedSpace T₀)
        (ObjectProperty.homMk (yoneda.map (𝟙 T₀)) :
          Space.representedSpace T₀ ⟶ Space.representedSpace T₀)),
      IsIso ((dqcPullPushData.theta
        (p := (ObjectProperty.homMk (ObjectProperty.homMk (yoneda.map (𝟙 T₀))) :
          (⟨Space.representedSpace T₀, hT⟩ : Sp B S hS) ⟶ ⟨Space.representedSpace T₀,
              hT⟩))
        (q := (ObjectProperty.homMk (ObjectProperty.homMk (yoneda.map (𝟙 T₀))) :
          (⟨Space.representedSpace T₀, hT⟩ : Sp B S hS) ⟶ ⟨Space.representedSpace T₀,
              hT⟩))
        (commSq_of_isPullback sq)).app (structureQc _)) := by
  obtain ⟨hqc, hqs, -, -⟩ := AlgebraicSpace.nonVacuity_affine_univ
    T₀ inferInstance
  let T : Sp B S hS := ⟨Space.representedSpace T₀, ⟨hqc, hqs⟩⟩
  let i : Space.representedSpace T₀ ⟶ Space.representedSpace T₀ :=
    ObjectProperty.homMk (yoneda.map (𝟙 T₀))
  have hi : i = 𝟙 _ := ObjectProperty.hom_ext _ (yoneda.map_id T₀)
  have sq : IsPullback (𝟙 T : T ⟶ T).hom (𝟙 T : T ⟶ T).hom i i := by
    rw [hi]
    exact IsPullback.id_vert _
  have hTor : TorIndep i i := by
    rw [hi]
    exact torIndep_iff.2 (torIndependent_of_isFlat_left _ _
      (isFlat_of_isEtale B S hS (isEtale_of_isIso B S hS (𝟙 (Space.representedSpace T₀).1))))
  have hθ := isIso_theta_of_torIndep (p := (ObjectProperty.homMk i : T ⟶ T))
    (q := (ObjectProperty.homMk i : T ⟶ T)) (p' := 𝟙 _) (q' := 𝟙 _) sq hTor
  exact ⟨⟨hqc, hqs⟩, sq, NatIso.isIso_app_of_isIso _ _⟩

end EssentiallyDenseAffine

section TorConverse

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of `ChartData`**: the identity square on the space `T = h_{T₀}` represented by an
affine object `T₀` carries chart data (all charts identities).  With
`AlgebraicSpace.nonVacuity_affine_univ`, `T` is quasi-compact and quasi-separated
(`chartData_id_affine`). -/
theorem chartData_id (T₀ : BigFppfOver B S hS)
    (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀))
    (hT : IsQcqs (Space.representedSpace T₀)) :
    Nonempty (ChartData (isPullback_id ⟨Space.representedSpace T₀, hT⟩)) := by
  let T : Sp B S hS := ⟨Space.representedSpace T₀, hT⟩
  have het : IsEtale B S hS (𝟙 T : T ⟶ T).hom.hom := isEtale_of_isIso B S hS (𝟙 T.obj.1)
  have hsurj : IsSurjective B S hS (𝟙 T : T ⟶ T).hom.hom := AlgebraicSpace.isSurjective_id T.obj
  have hid : (𝟙 T : T ⟶ T).hom.hom = yoneda.map (𝟙 T₀) := (yoneda.map_id T₀).symm
  have hpb : IsPullback (𝟙 T : T ⟶ T).hom (𝟙 T : T ⟶ T).hom (𝟙 T : T ⟶ T).hom
      (𝟙 T : T ⟶ T).hom := isPullback_id T
  exact ⟨
    { W₀ := T₀, affW := hT₀, hW := hT, c := 𝟙 T, c_etale := het, c_surj := hsurj,
      PX := T, s := 𝟙 T, pW := 𝟙 T, sqX := hpb, s_etale := het,
      s_sep := isSeparated_of_isIso B S hS _,
      PY := T, t := 𝟙 T, qW := 𝟙 T, sqY := hpb, t_etale := het,
      XW := T, g₁ := 𝟙 T, g₂ := 𝟙 T, f₀ := 𝟙 T, sq₁ := hpb, sqW := hpb, cube := rfl,
      U₀ := T₀, affU := hT₀, hU := hT, uw := 𝟙 T₀, u := 𝟙 T, u_etale := het, u_surj := hsurj,
      us_etale := by rw [Category.comp_id]; exact het,
      hu := by rw [Category.comp_id]; exact hid,
      V₀ := T₀, affV := hT₀, hV := hT, vw := 𝟙 T₀, v := 𝟙 T, v_etale := het, v_surj := hsurj,
      vt_etale := by rw [Category.comp_id]; exact het,
      hv := by rw [Category.comp_id]; exact hid,
      XV := T, gV := 𝟙 T, pV := 𝟙 T, sqV := hpb,
      U' := T, q₀ := 𝟙 T, pU := 𝟙 T,
      sqT := by rw [Category.comp_id]; exact hpb,
      sqD := by simp only [Category.comp_id]; exact hpb }⟩

/-- `chartData_id` at an affine object, with quasi-compactness and quasi-separatedness from
`AlgebraicSpace.nonVacuity_affine_univ`. -/
theorem chartData_id_affine
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ hT : IsQcqs (Space.representedSpace T₀),
      Nonempty (ChartData (isPullback_id ⟨Space.representedSpace T₀, hT⟩)) :=
  have h := AlgebraicSpace.nonVacuity_affine_univ T₀ hT₀
  ⟨⟨h.1, h.2.1⟩, chartData_id T₀ hT₀ _⟩

end TorConverse

end DCAG.Examples
