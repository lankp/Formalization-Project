/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperLimitStage/NoetherianChow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ChowNoetherian.Basic
public import SchemeTheory.MorphismsOfSchemes.ProperLimitStage.Basic

/-!
# Proper morphisms and limits

Let `D` be a cofiltered system of schemes with affine transition morphisms, and `f₀ : X₀ ⟶ Y₀` a
morphism of schemes over a member of `D`. If the base change of `f₀` to the limit is proper, then so
is the base change to some member of the system.

## Main results

* `exists_isProper_baseChange_of_isLimit_of_isNoetherian`: this statement for a separated morphism
  `f₀` with Noetherian target.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0200, 081F
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe v u

/-- Let `f₀ : X₀ ⟶ Y₀` be a separated morphism of schemes over a member of a cofiltered system with
affine transition morphisms, with `Y₀` Noetherian.  If its base change to the limit is proper, then
so is its base change to some member of the system. -/
theorem exists_isProper_baseChange_of_isLimit_of_isNoetherian
    {I : Type v} [Category.{v} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    (c : Cone D) (hc : IsLimit c) (i₀ : I)
    (X₀ Y₀ : Over (D.obj i₀)) (f₀ : X₀ ⟶ Y₀)
    [CompactSpace (D.obj i₀)] [QuasiSeparatedSpace (D.obj i₀)]
    [CompactSpace X₀.left] [QuasiSeparatedSpace X₀.left]
    [QuasiSeparatedSpace Y₀.left]
    [LocallyOfFiniteType f₀.left]
    [IsProper ((Over.pullback (c.π.app i₀)).map f₀).left]
    [IsNoetherian Y₀.left] [IsSeparated f₀.left] :
    ∃ (i : I) (hi : i ⟶ i₀), IsProper ((Over.pullback (D.map hi)).map f₀).left :=
  exists_isProper_baseChange_of_isLimit_of_hasChowModification D c hc i₀ X₀ Y₀ f₀
    (hasChowModification.{u} f₀.left)

end AlgebraicGeometry
