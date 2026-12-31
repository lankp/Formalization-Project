/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SeparatedEtaleDiagonalPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePushforwardSplitCounit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeAdjunction
public import Preliminaries.Categories.Adjunction.UnitSplitEpiTransport

/-!
# The direct image of modules along the diagonal of a separated étale morphism

Let `f : X ⟶ Y` be a separated étale morphism of algebraic spaces with diagonal `Δ : X ⟶ X ×_Y X`,
and let `p : X ×_Y X ⟶ X` be the first projection. The direct image `Δ_*F` has the sections `F(V
×_{X ×_Y X} X)` over an étale chart `V`. If the unit `p^*F ⟶ Δ_*Δ^*p^*F` in this description is a
split epimorphism, then so is the adjunction map `f^*f_*F ⟶ F`.

## Main definitions

* `AlgebraicGeometry.Space.diagonalSmallBaseChangeAdjunction`: the adjunction of `Δ^*` and the
  direct image on charts.
* `AlgebraicGeometry.Space.counitSplitEpiOfSplitEpiChartUnit`: the splitting of `f^*f_*F ⟶ F`.

## References

* [Stacks Project, Tag 0HAP](https://stacks.math.columbia.edu/tag/0HAP)
* [Stacks Project, Tag 03HL](https://stacks.math.columbia.edu/tag/03HL)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-! ### Representability of the diagonal -/

/-- The diagonal of a separated morphism of algebraic spaces is representable. -/
theorem relativelyRepresentable_selfFibreDiagonal (f : X ⟶ Y)
    (hsep : IsSeparated B S hS f.hom) :
    yoneda.relativelyRepresentable (selfFibreDiagonal B S hS f).hom :=
  hsep.rep

/-! ### The chart-level adjunction at the diagonal -/

/-- Restriction of modules along the diagonal of a separated étale morphism is left adjoint to the
direct image described on charts. -/
noncomputable def diagonalSmallBaseChangeAdjunction (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom) :
    etaleModulePullback.{u, u} B S hS (selfFibreDiagonal B S hS f)
        (isEtale_selfFibreDiagonal B S hS f het) ⊣
      smallBaseChangeModulePushforward.{u, u} B S hS (selfFibreDiagonal B S hS f)
        (relativelyRepresentable_selfFibreDiagonal B S hS f hsep) :=
  etaleModulePullbackSmallBaseChangeAdjunction B S hS (selfFibreDiagonal B S hS f)
    (isEtale_selfFibreDiagonal B S hS f het)
    (relativelyRepresentable_selfFibreDiagonal B S hS f hsep)

/-! ### Transport of the splitting -/

/-- A splitting of the unit `N ⟶ Δ_*Δ^*N` for the direct image described on charts gives one for the
direct image of modules. -/
noncomputable def splitEpiDiagonalUnitOfSplitEpiChartUnit (f : X ⟶ Y)
    (het : IsEtale B S hS f.hom) (hsep : IsSeparated B S hS f.hom)
    (N : Modules.{u, u} B S hS (selfFibreSquare B S hS f).1 (selfFibreSquare B S hS f).2)
    (hsplit : SplitEpi ((diagonalSmallBaseChangeAdjunction B S hS f het hsep).unit.app N)) :
    SplitEpi ((modulePullbackAdjunction B S hS (selfFibreDiagonal B S hS f)).unit.app N) :=
  DCAG.Adjunction.splitEpiUnitOfSplitEpiUnitOfIsoLeft
    (modulePullbackAdjunction B S hS (selfFibreDiagonal B S hS f))
    (diagonalSmallBaseChangeAdjunction B S hS f het hsep)
    (modulePullbackIsoEtaleModulePullback B S hS (selfFibreDiagonal B S hS f)
      (isEtale_selfFibreDiagonal B S hS f het)) N hsplit

/-- Let `f` be a separated étale morphism, `p` the first projection of `X ×_Y X` and `F` an
`𝒪_X`-module. If the unit `p^*F ⟶ Δ_*Δ^*p^*F` on charts is a split epimorphism, then so is `f^*f_*F
⟶ F`. -/
noncomputable def counitSplitEpiOfSplitEpiChartUnit (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    (hsplit : SplitEpi ((diagonalSmallBaseChangeAdjunction B S hS f het hsep).unit.app
      ((etaleModulePullback.{u, u} B S hS (selfFibreFst B S hS f)
        (isEtale_selfFibreFst B S hS f het)).obj F))) :
    SplitEpi ((modulePullbackAdjunction B S hS f).counit.app F) :=
  counitSplitEpiOfSplitEpiDiagonalUnit B S hS f het F
    (splitEpiDiagonalUnitOfSplitEpiChartUnit B S hS f het hsep _ hsplit)

end AlgebraicGeometry.Space
