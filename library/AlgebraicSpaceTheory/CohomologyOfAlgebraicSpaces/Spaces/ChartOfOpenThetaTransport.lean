/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartOfOpenThetaTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartOfOpenMorphismLift

/-!
# A morphism over the complement of `V(ℐ)`, on the charts of `X`

Let `ℐ` be a sheaf of ideals on an algebraic space `X`, `U = X ∖ V(ℐ)`, and `𝒢`, `ℱ` modules on `X`.
A morphism `θ : 𝒢|_U ⟶ ℱ|_U` has a component at every chart of `X` that is a chart of `U`.

## Main definitions

* `homOnChart`: the component of `θ` at a chart of `X` that is a chart of `U`.
* `complementHomOnChart`: the component at an open of a chart's scheme that misses the support.

## Main results

* `homOnChart_naturality`, `complementHomOnChart_naturality_of_eq`: they commute with restriction.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 07UM
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (I : IdealSheaves B S hS X.1 X.2)
    (G F : Modules.{u, u} B S hS X.1 X.2)

/-! ### A component of `θ` at a chart of `X` -/

variable (θ : (restrictToIdealComplement B S hS X I).obj G ⟶
  (restrictToIdealComplement B S hS X I).obj F)

/-- The component of `θ : 𝒢|_U ⟶ ℱ|_U` at a chart of `X` that is a chart `P` of `U`. -/
def homOnChart {P : SmallEtale B S hS (idealComplement B S hS X I).1}
    {Q : SmallEtale B S hS X.1} (hP : pc B S hS X I P = Q) :
    G.val.obj (op Q) ⟶ F.val.obj (op Q) := by
  subst hP
  exact θ.val.app (op P)

/-- The component `homOnChart` at a chart of `U` is the component of `θ`. -/
theorem homOnChart_rfl (P : SmallEtale B S hS (idealComplement B S hS X I).1) :
    homOnChart B S hS X I G F θ (rfl : pc B S hS X I P = pc B S hS X I P) =
      θ.val.app (op P) := rfl

/-- The components `homOnChart` of `θ` commute with restriction along a morphism of charts of `U`.
-/
theorem homOnChart_naturality
    {P' P : SmallEtale B S hS (idealComplement B S hS X I).1}
    {Q' Q : SmallEtale B S hS X.1} (hP' : pc B S hS X I P' = Q')
    (hP : pc B S hS X I P = Q) (k : Q' ⟶ Q) (l : P' ⟶ P)
    (hl : pcMap B S hS X I l = eqToHom hP' ≫ k ≫ eqToHom hP.symm)
    (x : G.val.obj (op Q)) :
    homOnChart B S hS X I G F θ hP' (G.val.map k.op x) =
      F.val.map k.op (homOnChart B S hS X I G F θ hP x) := by
  subst hP'
  subst hP
  obtain rfl : k = pcMap B S hS X I l := by
    rw [hl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact PresheafOfModules.naturality_apply θ.val l.op x

/-! ### The components at the opens of a chart's scheme -/

variable (hI : IsCartesianOnAffineCharts I.toSheafOfModules)

/-- The component of `θ : 𝒢|_U ⟶ ℱ|_U` at the chart of an open of a chart's scheme that misses the
support of the ideal. -/
def complementHomOnChart (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens)
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hI A).support.compl : (chartScheme A).Opens)) :
    G.val.obj (op (openChart B S hS X.1 A V)) ⟶ F.val.obj (op (openChart B S hS X.1 A V)) :=
  homOnChart B S hS X I G F θ (pc_idealComplementChart B S hS X I hI A V hV)

/-- The components `complementHomOnChart` of `θ` commute with restriction. -/
theorem complementHomOnChart_naturality_of_eq (A : SmallEtale B S hS X.1)
    {V' V : (chartScheme A).Opens} (h : V' ≤ V)
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hI A).support.compl : (chartScheme A).Opens))
    {Q' Q : SmallEtale B S hS X.1} (hQ' : openChart B S hS X.1 A V' = Q')
    (hQ : openChart B S hS X.1 A V = Q) (k : Q' ⟶ Q) (x : G.val.obj (op Q)) :
    homOnChart B S hS X I G F θ
          ((pc_idealComplementChart B S hS X I hI A V' (h.trans hV)).trans hQ')
          (G.val.map k.op x) =
      F.val.map k.op (homOnChart B S hS X I G F θ
        ((pc_idealComplementChart B S hS X I hI A V hV).trans hQ) x) := by
  obtain ⟨l, hl⟩ := exists_pcMap_idealComplementChartHom_eq B S hS X I hI A h hV hQ' hQ k
  exact homOnChart_naturality B S hS X I G F θ _ _ k l hl x

end AlgebraicGeometry.Space

end
