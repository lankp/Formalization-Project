/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePullbackCompCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardCompIsoSheafTransfer
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondenceComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeChartUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompUnit

/-!
# The coherence of Stacks 03LU against Stacks 03LW, at a representable pair

Let `h : D ⟶ A` and `g : A ⟶ C` be étale *representable* morphisms of algebraic spaces.  This
file discharges the hypothesis of
`AlgebraicGeometry.Space.modulePullbackCompIso_hom_comp_etaleRestriction`: the two adjunctions
between étale restriction of modules along `h ≫ g` and the direct image along `h ≫ g` — the one
assembled from the two factors through the comparison of direct images of Stacks 03LU and the
transport of the adjunction of Stacks 03LU along the identification of Stacks 03LW — have the
same unit.

## Implementation notes

Every chart projection here is `AlgebraicGeometry.Space.chartModProj`, the projection whose
domain is the sections of the direct image **of modules**, and never the set-level
`AlgebraicGeometry.Space.chartSetProj` applied to the underlying sheaf of sets of a concrete
module.  The two are the same function, and the bridge
`AlgebraicGeometry.Space.chartModProj_eq_chartSetProj` is proved at a *variable* module; applied
at the concrete two-layer étale restrictions occurring below, the same reconciliation exhausts
the heartbeat budget.  Each step is its own declaration for the same reason.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open DCAG.Sheaves.RingedToposModules

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Reading restrictions of sections -/

/-- Restricting sections along `ψ` and then along `φ` is restricting along `ψ ≫ φ`; this is
functoriality of the underlying presheaf of abelian groups. -/
theorem compCoherence_val_map_comp_apply {W : AlgebraicSpaces B S hS}
    (M : Modules.{u, u} B S hS W.1 W.2) {V₁ V₂ V₃ : SmallEtale B S hS W.1} (φ : V₂ ⟶ V₃)
    (ψ : V₁ ⟶ V₂) (x : M.val.obj (op V₃)) :
    M.val.map ψ.op (M.val.map φ.op x) = M.val.map (ψ ≫ φ).op x :=
  (CategoryTheory.congr_fun (M.val.presheaf.map_comp φ.op ψ.op) x).symm

end AlgebraicGeometry.Space

end
