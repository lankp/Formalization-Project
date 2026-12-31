/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/DegreeFieldExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.AlgebraicCurves.GenusCurve.BaseChange
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic

/-!
# The degree of a locally free sheaf is unchanged by extension of the ground field

Let `k'/k` be an extension of fields, let `X` be a proper scheme of dimension at most one over
`k` and let `ℰ` be a finite locally free `𝒪_X`-module of constant rank. Then the degree of `ℰ` over
`k` equals the degree over `k'` of its inverse image on `X_{k'}`.

## Main results

* `AlgebraicGeometry.curveDegree_baseChange_field`: the equality of the degrees.

## References

* [Stacks Project, Tag 0B59](https://stacks.math.columbia.edu/tag/0B59)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **[Stacks, Tag 0B59]** Let `k'/k` be an extension of fields, let `X` be a proper scheme of
dimension at most one over `k` and let `ℰ` be a finite locally free `𝒪_X`-module of constant rank.
Then the degree of `ℰ` over `k` equals the degree of its inverse image on the base change `X_{k'}`
over `k'`. -/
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
