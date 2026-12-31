/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineBaseTerminalChartIsomorphismDetection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartwiseIsomorphismDetection
public import Mathlib.RingTheory.Etale.Finite

/-!
# Isomorphisms of quasi-coherent modules on a terminal affine chart

Let the small étale site of an algebraic space `Y` have a terminal object `V₀` which is affine. A
morphism of quasi-coherent modules on `Y` is an isomorphism if it is bijective on the sections over
`V₀`.

## Main results

* `AlgebraicGeometry.Space.bijective_val_app_of_bijective_val_app_isTerminal`: then it is bijective
  on the sections over every affine chart.
* `AlgebraicGeometry.Space.isIso_of_bijective_val_app_isTerminal`: then it is an isomorphism.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of quasi-coherent modules which is bijective on the sections over a terminal affine
chart is bijective on the sections over every affine chart. -/
theorem bijective_val_app_of_bijective_val_app_isTerminal (Y : AlgebraicSpaces B S hS)
    {M N : Modules.{u, u} B S hS Y.1 Y.2} (hM : M.IsQuasicoherentOnSite)
    (hN : N.IsQuasicoherentOnSite) (φ : M ⟶ N) {V₀ : SmallEtale B S hS Y.1}
    (hV₀ : IsTerminal V₀) (hV₀aff : IsAffineChart B S hS Y.1 V₀)
    (V : SmallEtale B S hS Y.1) (hV : IsAffineChart B S hS Y.1 V)
    (h : Function.Bijective (φ.val.app (op V₀)).hom) :
    Function.Bijective (φ.val.app (op V)).hom := by
  set f : V ⟶ V₀ := hV₀.from V
  let _ := chartAlgebra (hF := Y.2) f
  have hMbc : Function.Bijective (sectionsBaseChange M f) :=
    bijective_sectionsBaseChange_of_isQuasicoherentOnSite B S hS Y.1 Y.2 M hM hV₀aff hV f
  have hNbc : Function.Bijective (sectionsBaseChange N f) :=
    bijective_sectionsBaseChange_of_isQuasicoherentOnSite B S hS Y.1 Y.2 N hN hV₀aff hV f
  have ht : Function.Bijective
      (LinearMap.lTensor (chartRing B S hS Y.1 Y.2 V) (φ.val.app (op V₀)).hom) :=
    bijective_lTensor_of_bijective _ _ h
  have hcomp : Function.Bijective
      (fun z ↦ (φ.val.app (op V)).hom (sectionsBaseChange M f z)) := by
    have hfun : (fun z ↦ (φ.val.app (op V)).hom (sectionsBaseChange M f z)) =
        fun z ↦ sectionsBaseChange N f
          (LinearMap.lTensor (chartRing B S hS Y.1 Y.2 V) (φ.val.app (op V₀)).hom z) :=
      funext (app_sectionsBaseChange φ f)
    rw [hfun]
    exact hNbc.comp ht
  exact ⟨hcomp.1.of_comp_right hMbc.2, hcomp.2.of_comp⟩

/-- A morphism of quasi-coherent modules which is bijective on the sections over a terminal affine
chart is an isomorphism. -/
theorem isIso_of_bijective_val_app_isTerminal (Y : AlgebraicSpaces B S hS)
    {M N : Modules.{u, u} B S hS Y.1 Y.2} (hM : M.IsQuasicoherentOnSite)
    (hN : N.IsQuasicoherentOnSite) (φ : M ⟶ N) {V₀ : SmallEtale B S hS Y.1}
    (hV₀ : IsTerminal V₀) (hV₀aff : IsAffineChart B S hS Y.1 V₀)
    (h : Function.Bijective (φ.val.app (op V₀)).hom) :
    IsIso φ :=
  isIso_of_forall_bijective_val_app_affine_chart B S hS Y φ fun V hV ↦
    bijective_val_app_of_bijective_val_app_isTerminal B S hS Y hM hN φ hV₀ hV₀aff V hV h

end AlgebraicGeometry.Space
