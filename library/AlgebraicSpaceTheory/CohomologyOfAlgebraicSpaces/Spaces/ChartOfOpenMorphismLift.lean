/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartOfOpenMorphismLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealComplementChartOpen

/-!
# Charts over an open of the scheme of a chart

Let `ℐ` be a sheaf of ideals on an algebraic space `X` and `U = X ∖ V(ℐ)`.  An open of the scheme of
a chart of `X` that misses the support of the ideal gives a chart of `U`, functorially.

## Main definitions

* `pcMap`: a morphism of charts of `U`, as a morphism of charts of `X`.
* `idealComplementChart`: the chart of `U` of such an open.

## Main results

* `exists_smallEtalePostcomp_map_eq`: composition with an étale monomorphism is full on charts.
* `exists_pcMap_eq`: every morphism between charts of `U`, as charts of `X`, is one of charts of
  `U`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03LQ, 07UM
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Postcomposition along a monomorphism is full -/

section Postcomp

variable {X Y : AlgebraicSpaces B S hS}

/-- A morphism of the postcompositions of two étale charts of `X` along a monomorphic étale morphism
`f : X ⟶ Y` is the postcomposition of a morphism of those charts. -/
theorem exists_smallEtalePostcomp_map_eq (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (hmono : Mono f.hom) {P Q : SmallEtale B S hS X.1}
    (a : (smallEtalePostcomp B S hS f hf).obj P ⟶ (smallEtalePostcomp B S hS f hf).obj Q) :
    ∃ l : P ⟶ Q, (smallEtalePostcomp B S hS f hf).map l = a := by
  have := hmono
  refine ⟨ObjectProperty.homMk (CostructuredArrow.homMk a.hom.left ?_), ?_⟩
  · exact (cancel_mono f.hom).1
      ((Category.assoc _ _ _).trans (CostructuredArrow.w a.hom))
  · apply ObjectProperty.hom_ext
    exact CostructuredArrow.hom_ext _ _ rfl

end Postcomp

variable (X : AlgebraicSpaces B S hS) (I : IdealSheaves B S hS X.1 X.2)

/-! ### Lifting a morphism of charts along the inclusion of the open complement -/

/-- The inclusion `j : U ⟶ X` of `U = X ∖ V(ℐ)` is a monomorphism of presheaves, being the inclusion
of a subfunctor. -/
theorem mono_idealComplementι_hom : Mono (idealComplementι B S hS X I).hom :=
  inferInstanceAs (Mono (idealComplementSubfunctor B S hS X I).ι)

/-- Postcomposition with `j : U ⟶ X` on a morphism of étale charts of `U = X ∖ V(ℐ)`, the
morphism-level counterpart of `pc`. -/
abbrev pcMap {P Q : SmallEtale B S hS (idealComplement B S hS X I).1} (l : P ⟶ Q) :
    pc B S hS X I P ⟶ pc B S hS X I Q :=
  (smallEtalePostcomp B S hS (idealComplementι B S hS X I)
    (isEtale_idealComplementι B S hS X I)).map l

/-- A morphism of étale charts of `X` between two charts that come from `U = X ∖ V(ℐ)` comes from a
morphism of charts of `U`: `exists_smallEtalePostcomp_map_eq` for the inclusion of the open
complement, which is a monomorphism. -/
theorem exists_pcMap_eq {P Q : SmallEtale B S hS (idealComplement B S hS X I).1}
    (a : pc B S hS X I P ⟶ pc B S hS X I Q) :
    ∃ l : P ⟶ Q, pcMap B S hS X I l = a :=
  exists_smallEtalePostcomp_map_eq B S hS (idealComplementι B S hS X I)
    (isEtale_idealComplementι B S hS X I) (mono_idealComplementι_hom B S hS X I) a

/-- The lift of a morphism of étale charts of `X` whose two ends are identified with
postcompositions of charts of `U = X ∖ V(ℐ)`. -/
theorem exists_pcMap_eq_of_pc_eq {P' P : SmallEtale B S hS (idealComplement B S hS X I).1}
    {Q' Q : SmallEtale B S hS X.1} (hP' : pc B S hS X I P' = Q')
    (hP : pc B S hS X I P = Q) (k : Q' ⟶ Q) :
    ∃ l : P' ⟶ P, pcMap B S hS X I l = eqToHom hP' ≫ k ≫ eqToHom hP.symm :=
  exists_pcMap_eq B S hS X I _

/-! ### The family of charts of the open complement -/

variable (hI : IsCartesianOnAffineCharts I.toSheafOfModules)

/-- The étale chart of `U = X ∖ V(ℐ)` cut out by a Zariski open of a chart's scheme lying off the
support of the chartwise sheaf of ideals, chosen out of `exists_pc_eq_openChart`. -/
def idealComplementChart (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens)
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hI A).support.compl : (chartScheme A).Opens)) :
    SmallEtale B S hS (idealComplement B S hS X I).1 :=
  (exists_pc_eq_openChart B S hS X I hI A hV).choose

/-- The chosen chart of `U = X ∖ V(ℐ)` postcomposes with `j : U ⟶ X` to the étale chart of `X` which
the open cuts out. -/
theorem pc_idealComplementChart (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens)
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hI A).support.compl : (chartScheme A).Opens)) :
    pc B S hS X I (idealComplementChart B S hS X I hI A V hV) = openChart B S hS X.1 A V :=
  (exists_pc_eq_openChart B S hS X I hI A hV).choose_spec

/-- The lift to the charts of `U = X ∖ V(ℐ)` of a morphism between two relabellings of the charts of
`X` cut out by an inclusion of Zariski opens off the support. -/
theorem exists_pcMap_idealComplementChartHom_eq (A : SmallEtale B S hS X.1)
    {V' V : (chartScheme A).Opens} (h : V' ≤ V)
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hI A).support.compl : (chartScheme A).Opens))
    {Q' Q : SmallEtale B S hS X.1} (hQ' : openChart B S hS X.1 A V' = Q')
    (hQ : openChart B S hS X.1 A V = Q) (k : Q' ⟶ Q) :
    ∃ l : idealComplementChart B S hS X I hI A V' (h.trans hV) ⟶
        idealComplementChart B S hS X I hI A V hV,
      pcMap B S hS X I l =
        eqToHom ((pc_idealComplementChart B S hS X I hI A V' (h.trans hV)).trans hQ') ≫ k ≫
          eqToHom ((pc_idealComplementChart B S hS X I hI A V hV).trans hQ).symm :=
  exists_pcMap_eq_of_pc_eq B S hS X I
    ((pc_idealComplementChart B S hS X I hI A V' (h.trans hV)).trans hQ')
    ((pc_idealComplementChart B S hS X I hI A V hV).trans hQ) k

end AlgebraicGeometry.Space

end
