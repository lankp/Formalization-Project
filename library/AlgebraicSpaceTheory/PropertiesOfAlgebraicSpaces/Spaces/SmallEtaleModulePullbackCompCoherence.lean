/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePullbackCompCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardCompIsoSheafTransfer
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeChartUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageIsoComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompUnit
public import Preliminaries.Categories.Adjunction.ConjugateCompTransfer
public import Preliminaries.Categories.Adjunction.UnitSectionProjection

/-!
# Restriction of sections of a module along a composite

## Main results

* `AlgebraicGeometry.Space.compCoherence_val_map_comp_apply`: the restriction of a section of a
  module along a composite of charts is the composite of the restrictions.
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The restriction of a section of a module along `φ` and then along `ψ` is the restriction along
`ψ ≫ φ`. -/
theorem compCoherence_val_map_comp_apply {W : AlgebraicSpaces B S hS}
    (M : Modules.{u, u} B S hS W.1 W.2) {V₁ V₂ V₃ : SmallEtale B S hS W.1} (φ : V₂ ⟶ V₃)
    (ψ : V₁ ⟶ V₂) (x : M.val.obj (op V₃)) :
    M.val.map ψ.op (M.val.map φ.op x) = M.val.map (ψ ≫ φ).op x :=
  (CategoryTheory.congr_fun (M.val.presheaf.map_comp φ.op ψ.op) x).symm

end AlgebraicGeometry.Space
