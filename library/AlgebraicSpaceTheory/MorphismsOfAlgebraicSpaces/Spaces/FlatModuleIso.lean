/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatModuleIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionFunctorial
public import SchemeTheory.MoreOnMorphisms.FlatLocus

/-!
# Flatness over the target and isomorphisms of modules

Flatness of a module on an algebraic space over the target of a morphism depends only on the
isomorphism class of the module.

## References

* [Stacks Project, Tag 05VV](https://stacks.math.columbia.edu/tag/05VV)
* [Stacks Project, Tag 08KT](https://stacks.math.columbia.edu/tag/08KT)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)

/-- Of two isomorphic `𝒪_X`-modules, one is flat over the target chart on a square of étale charts
if and only if the other is. -/
theorem isFlatOverOnChartDiagram_iff_of_iso {f : X ⟶ Y}
    {F G : Modules.{u, u} B S hS X hX} (e : F ≅ G) (d : ChartDiagram B S hS X Y f) :
    IsFlatOverOnChartDiagram B S hS hX F d ↔ IsFlatOverOnChartDiagram B S hS hX G d :=
  forall_congr' fun x ↦
    flatOverAt_iff_of_iso ((BigFppfOver.toScheme B S hS).map d.g)
      (restrictToChartIso B S hS hX e d.U) x

/-- Of two isomorphic `𝒪_X`-modules, one is flat over `Y` if and only if the other is. -/
theorem isFlatOver_iff_of_iso (f : X ⟶ Y) {F G : Modules.{u, u} B S hS X hX} (e : F ≅ G) :
    IsFlatOver B S hS hX f F ↔ IsFlatOver B S hS hX f G :=
  forall_congr' fun d ↦ isFlatOverOnChartDiagram_iff_of_iso B S hS hX e d

/-- An `𝒪_X`-module that is isomorphic to a module flat over `Y` is flat over `Y`. -/
theorem IsFlatOver.of_iso {f : X ⟶ Y} {F G : Modules.{u, u} B S hS X hX} (e : F ≅ G)
    (h : IsFlatOver B S hS hX f F) : IsFlatOver B S hS hX f G :=
  (isFlatOver_iff_of_iso B S hS hX f e).mp h

end AlgebraicGeometry.Space

end
