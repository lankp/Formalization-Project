/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Flat/StalkFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import Preliminaries.SheavesOnSpaces.StalkFiniteType.FinitePresentation
public import SchemeTheory.LimitsOfSchemes.LocalSchemesFpqcCover.Basic
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.ShrinkingOverBase
public import SchemeTheory.MoreOnFlatness.Etale.ElementaryNeighborhoodFlatness

/-!
# Finite presentation of the stalks of a flat module of finite type

Let $f : X → S$ be locally of finite presentation and let $F$ be a quasi-coherent
$\mathcal O_X$-module of finite type. If $F$ is flat over $S$ at $x$, then $F_x$ is an
$\mathcal O_{X, x}$-module of finite presentation.

## Main results

* `DCAG.Flatness.finitePresentation_stalk_of_isFlatOverAt`

## References

* [Stacks Project, Tag 05I7](https://stacks.math.columbia.edu/tag/05I7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Flatness

/-- Let `f : X ⟶ S` be locally of finite presentation and let `F` be a quasi-coherent `𝒪_X`-module
of finite type. If `F` is flat over `S` at `x`, then `F_x` is an `𝒪_{X, x}`-module of finite
presentation. -/
@[stacks 05I7]
theorem finitePresentation_stalk_of_isFlatOverAt
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFinitePresentation f] (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] (x : X)
    (hflat : IsFlatOverAt f.toLRSHom.toShHom F x) :
    Module.FinitePresentation (ToType (X.presheaf.stalk x))
      (ToType (TopCat.Presheaf.stalk F.val.presheaf x)) := by
  obtain ⟨U, -, V, v, hv, hfp, -⟩ :=
    exists_elementaryEtaleNeighborhood_isFinitePresentation_isFlatOver f F x hflat
  let b := U.scheme.fromSpecStalk U.point ≫ U.toBase
  have : Flat (U.scheme.fromSpecStalk U.point) := flat_fromSpecStalk U.scheme U.point
  have : Flat b := inferInstance
  have hx : (V.ι ≫ pullback.fst f b) v = x := hv.ge rfl
  have h := DCAG.StalkFiniteType.finitePresentation_stalk_of_flat (V.ι ≫ pullback.fst f b) F v
    (DCAG.StalkFiniteType.finitePresentation_stalk
      ((Scheme.Modules.pullback (V.ι ≫ pullback.fst f b)).obj F) v)
  exact hx ▸ h

end DCAG.Flatness

end
