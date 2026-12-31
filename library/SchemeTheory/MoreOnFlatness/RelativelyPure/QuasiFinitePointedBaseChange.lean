/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/RelativelyPure/QuasiFinitePointedBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.MoreOnFlatness.Impurity.QuasiFiniteNeighborhood
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Permanence

/-!
# Purity ascends along quasi-finite base changes

## Main results

* `AlgebraicGeometry.isPureAlong_of_quasiFiniteAt_of_isPureAlong`: if `ℱ` is pure along the fibre
  over `s` and `S' ⟶ S` is quasi-finite at a point `s'` over `s`, then the base change of `ℱ` is
  pure along the fibre over `s'`.

## References

* [Stacks Project, Tag 05J7](https://stacks.math.columbia.edu/tag/05J7)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- If a module is pure along the fibre over `s` and `g : S' ⟶ S` is quasi-finite at a point `s'`
over `s`, then its base change is pure along the fibre over `s'`. -/
@[stacks 05J7]
theorem isPureAlong_of_quasiFiniteAt_of_isPureAlong {P Q : PrePureSituation.{u}}
    (g : Q.S ⟶ P.S) (hg : g.base Q.s = P.s) (toX : Q.X ⟶ P.X)
    (hpb : IsPullback toX Q.f P.f g)
    (hF : Q.F ≅ (Scheme.Modules.pullback toX).obj P.F)
    (hqf : quasiFiniteAt g Q.s) (hP : IsPureAlong P) :
    IsPureAlong Q := by
  intro D _ _ hD
  have hD' : quasiFiniteAt D.g D.t :=
    (forall_quasiFiniteAt_iff D.g).2 ⟨inferInstance, inferInstance⟩ D.t
  obtain ⟨D₂, h₂, hD₂, hE₂⟩ :=
    exists_isImpurity_elementaryEtaleNeighborhood_of_quasiFiniteAt P
      ⟨ImpurityDiagram.alongBaseChange g hg toX hpb D,
        isImpurity_alongBaseChange g hg toX hpb hF D hD,
        quasiFiniteAt_comp D.g g D.t hD' (D.mapsToChosenPoint.symm ▸ hqf)⟩
  exact hP D₂ h₂ hE₂ hD₂

end AlgebraicGeometry
