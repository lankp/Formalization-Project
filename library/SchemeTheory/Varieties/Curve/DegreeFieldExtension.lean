/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/DegreeFieldExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionEuler.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.AlgebraicCurves.GenusCurve.BaseChange
public import SchemeTheory.Varieties.Curve.Degree
public import Preliminaries.Tags.StacksAttribute

/-!
# The degree of a locally free sheaf is unchanged by extension of the ground field

Let `k'/k` be an extension of fields, let `X` be a proper scheme of dimension at most one over
`k` and let `ℰ` be a finite locally free `𝒪_X`-module of constant rank `n`. Then the degree of
`ℰ/X/k` equals the degree of `ℰ_{k'}/X_{k'}/k'`.

## Main results

* `AlgebraicGeometry.curveDegree_baseChange_field`: [Stacks, Tag 0B59].

## Implementation notes

The degree is `AlgebraicGeometry.curveDegree`, an alternating sum of the dimensions over the
ground field of the cohomology of `ℰ` minus the rank times the same sum for the structure sheaf.
Both sums are compared degreewise with
`AlgebraicGeometry.finrank_cohomologyOverField_baseChange_field`, which is [Stacks, Tag 02KH]
part (2) for an extension of the ground field: it is the only input the source's proof uses.
Two bookkeeping steps separate the two sums from that comparison. The comparison produces the
inverse image of the structure sheaf of `X`, whereas the degree upstairs is written with the
structure sheaf of `X_{k'}`; the two are identified by
`AlgebraicGeometry.Scheme.Modules.pullbackUnitIso` and the dimension is transported along that
identification by `AlgebraicGeometry.finrank_cohomologyOverField_eq_of_iso`. And the degree
upstairs needs its own properness, dimension bound and constant-rank instances; none of these is
a hypothesis of the tag, so each is supplied in the statement rather than assumed. Properness is
stable under base change, the dimension is unchanged by
`AlgebraicGeometry.topologicalKrullDim_baseChange` ([Stacks, Tag 0BY9]), and the inverse image of
a finite locally free sheaf of rank `n` is again one by
`AlgebraicGeometry.isFiniteLocallyFreeOfRank_pullback`. The three are passed as explicit
arguments of `AlgebraicGeometry.curveDegree`, which is why the statement is spelled with `@`.

The base change is given as an arbitrary cartesian square over `Spec k' ⟶ Spec k`, matching the
shape of the cohomological input and of the clauses of [Stacks, Tag 0BY9] in
`library/SchemeTheory/AlgebraicCurves/GenusCurve/BaseChange.lean`. The specialisation to the
chosen categorical pullback follows by `CategoryTheory.IsPullback.of_hasPullback`.

## References

* [Stacks Project, Tag 0B59](https://stacks.math.columbia.edu/tag/0B59)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
* [Stacks Project, Tag 0BY9](https://stacks.math.columbia.edu/tag/0BY9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 0B59.** Let `k'/k` be an extension of fields, let `X` be a proper
scheme of dimension at most one over `k` and let `ℰ` be a finite locally free `𝒪_X`-module of
constant rank. Then the degree of `ℰ` over `k` equals the degree of its inverse image on the
base change `X_{k'}` over `k'`. -/
@[stacks 0B59]
theorem curveDegree_baseChange_field (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    {X' X : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ Spec (.of k')) (f : X ⟶ Spec (.of k))
    (h : IsPullback g' f' f (Spec.map (CommRingCat.ofHom (algebraMap k k')))) [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (E : X.Modules) (rank : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E rank] :
    @curveDegree k' _ X' f' (MorphismProperty.of_isPullback (P := @IsProper) h inferInstance)
        ((topologicalKrullDim_baseChange k k' g' f' f h).trans_le hdim)
        ((Scheme.Modules.pullback g').obj E) rank
        (isFiniteLocallyFreeOfRank_pullback g' E rank) =
      curveDegree k f hdim E rank := by
  have hlf : SheafOfModules.IsFiniteLocallyFree.{u, u, u} E :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree E rank
  have := DCAG.AlgebraicGeometry.CoherenceCriteria.isQuasicoherent_of_isFiniteLocallyFree E
  have hO (n : ℕ) : Module.finrank k'
      (cohomologyOverField k' f' (SheafOfModules.unit X'.ringCatSheaf) n) =
      Module.finrank k (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) n) :=
    (finrank_cohomologyOverField_eq_of_iso k' f' (Scheme.Modules.pullbackUnitIso g') n).symm.trans
      (finrank_cohomologyOverField_baseChange_field k k' g' f' f h
        (SheafOfModules.unit X.ringCatSheaf) n)
  unfold curveDegree
  simp only [finrank_cohomologyOverField_baseChange_field k k' g' f' f h E, hO]

end AlgebraicGeometry

end
