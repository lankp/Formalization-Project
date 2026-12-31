/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartDiagramIsoDetection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartDiagramCofinal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.ModulesOnSites.LocallyBijective

/-!
# Isomorphisms of modules on the affine charts over a morphism

## Main results

* `AlgebraicGeometry.Space.isIso_of_bijective_affineChartDiagram`: for a morphism `g : X ⟶ Y`, a
  morphism of `𝒪_X`-modules is an isomorphism if it is bijective over every affine chart of `X` that
  maps to an affine chart of `Y`.
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- Let `g : X ⟶ Y` be a morphism of algebraic spaces. A morphism of `𝒪_X`-modules is an isomorphism
if it is bijective over every affine étale chart of `X` that maps to an affine étale chart of `Y`
over `g`. -/
theorem isIso_of_bijective_affineChartDiagram (g : X ⟶ Y)
    {M N : Modules.{u, u} B S hS X.1 X.2} (φ : M ⟶ N)
    (h : ∀ d : ChartDiagram B S hS X.1 Y.1 g.hom,
      IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj d.U) →
      IsAffine ((SmallEtale.toOver B S hS Y.1 ⋙ BigFppfOver.toScheme B S hS).obj d.V) →
        Function.Bijective (φ.val.app (op d.U)).hom) :
    IsIso φ := by
  have hcov := generate_affineChartDiagram_mem_topology B S hS g (fun _ ↦ True)
    (fun _ _ ↦ trivial)
  have hinj : PresheafOfModules.IsLocallyInjective (smallEtaleRingedSite B S hS X.1 X.2).J
      φ.val := by
    constructor
    intro U x y hxy
    refine (SmallEtale.topology B S hS X.1).superset_covering ?_ (hcov U.unop)
    rintro W b ⟨Z, l, a, ⟨hZ, d, rfl, hV, -⟩, rfl⟩
    refine (Presheaf.equalizerSieve x y).downward_closed ?_ l
    refine (h d hZ hV).1 ?_
    have hx := NatTrans.naturality_apply
      ((PresheafOfModules.toPresheaf _).map φ.val) a.op x
    have hy := NatTrans.naturality_apply
      ((PresheafOfModules.toPresheaf _).map φ.val) a.op y
    exact hx.trans ((congrArg (((PresheafOfModules.toPresheaf _).obj N.val).map a.op) hxy).trans
      hy.symm)
  have hsurj : PresheafOfModules.IsLocallySurjective (smallEtaleRingedSite B S hS X.1 X.2).J
      φ.val := by
    constructor
    intro U s
    refine (SmallEtale.topology B S hS X.1).superset_covering ?_ (hcov U)
    rintro W b ⟨Z, l, a, ⟨hZ, d, rfl, hV, -⟩, rfl⟩
    refine (Presheaf.imageSieve _ s).downward_closed ?_ l
    exact (h d hZ hV).2 _
  exact DCAG.SheafOfModules.isIso_of_isLocallyBijective φ

end AlgebraicGeometry.Space
