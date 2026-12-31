/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFreeRank/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.AffineTarget
public import Preliminaries.MoreOnAlgebra.FiniteLocallyFreeRank.Module
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat

/-!
# Base change of finite locally free morphisms of a given rank

* `DCAG.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback`: a base change of a finite locally free
  morphism of rank `d` is finite locally free of rank `d`.

## References

* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
* [Stacks Project, Tag 02KD](https://stacks.math.columbia.edu/tag/02KD)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TensorProduct

universe u

namespace DCAG.Morphisms

/-- The statement of `IsFiniteLocallyFreeOfRank.of_isPullback` for affine bases. -/
private theorem isFiniteLocallyFreeOfRank_of_isPullback_of_isAffine {Z X Y S : Scheme.{u}}
    [IsAffine S] [IsAffine X] {f : X ⟶ S} {g : Y ⟶ S} {f' : Z ⟶ Y} {g' : Z ⟶ X}
    (sq : IsPullback g' f' f g) {d : ℕ} (hg : IsFiniteLocallyFreeOfRank g d) :
    IsFiniteLocallyFreeOfRank g' d := by
  have hgA : IsAffineHom g := hg.toIsAffineHom
  have : IsAffine Y := isAffine_of_isAffineHom g
  have : IsAffine Z := IsAffine.of_isPullback sq
  have hg'A : IsAffineHom g' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback sq.flip hgA
  have hgFin : IsFinite g :=
    ((isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation g).mp
      (IsFiniteLocallyFreeOfRank.isFiniteLocallyFree g d)).1
  have hpush : IsPushout f.appTop g.appTop g'.appTop f'.appTop :=
    isPushout_appTop_of_isPullback sq
  algebraize [f.appTop.hom, g.appTop.hom, g'.appTop.hom, f'.appTop.hom,
    g'.appTop.hom.comp f.appTop.hom]
  have htower : IsScalarTower ↑Γ(S, ⊤) ↑Γ(Y, ⊤) ↑Γ(Z, ⊤) :=
    .of_algebraMap_eq' <| congr($(hpush.1.1).hom)
  have hpush' : Algebra.IsPushout ↑Γ(S, ⊤) ↑Γ(X, ⊤) ↑Γ(Y, ⊤) ↑Γ(Z, ⊤) :=
    CommRingCat.isPushout_iff_isPushout.mp hpush
  have hfin : Module.Finite ↑Γ(S, ⊤) ↑Γ(Y, ⊤) := g.finite_appTop
  have hmod : Module.IsFiniteLocallyFreeOfRank ↑Γ(S, ⊤) ↑Γ(Y, ⊤) d :=
    (isFiniteLocallyFreeOfRank_iff_module_of_isAffine g d rfl).mp hg
  exact (isFiniteLocallyFreeOfRank_iff_module_of_isAffine g' d rfl).mpr <|
    (hmod.baseChange ↑Γ(X, ⊤)).of_linearEquiv
    (Algebra.IsPushout.equiv ↑Γ(S, ⊤) ↑Γ(X, ⊤) ↑Γ(Y, ⊤) ↑Γ(Z, ⊤)).toLinearEquiv

open AffineTargetMorphismProperty in
/-- Being finite locally free of rank `d` is stable under base change. -/
instance isFiniteLocallyFreeOfRank_isStableUnderBaseChange (d : ℕ) :
    (IsFiniteLocallyFreeOfRank.property.{u} d).IsStableUnderBaseChange :=
  isStableUnderBaseChange_of_isStableUnderBaseChangeOnAffine_of_isZariskiLocalAtTarget _
    fun _ _ _ _ _ _ _ _ _ _ sq hg => isFiniteLocallyFreeOfRank_of_isPullback_of_isAffine sq hg

/-- In a cartesian square, the base change of a finite locally free morphism of rank `d` is finite
locally free of rank `d`. -/
theorem IsFiniteLocallyFreeOfRank.of_isPullback {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} {g' : X' ⟶ X} {g : Y' ⟶ Y} {d : ℕ} (sq : IsPullback g' f' f g)
    [IsFiniteLocallyFreeOfRank f d] : IsFiniteLocallyFreeOfRank f' d :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := IsFiniteLocallyFreeOfRank.property.{u} d) sq ‹_›

end DCAG.Morphisms

end
