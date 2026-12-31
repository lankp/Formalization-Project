/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/PicardZeroRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.PicardSchemeDegree

/-!
# The degree-zero component of a Picard scheme as a group scheme

Let $P$ be a group scheme over $S$ that represents the rigidified Picard functor
$\operatorname{Pic}_{X/S,\sigma}$ of a flat proper relative curve. The component $P^0$ of degree
zero represents the subfunctor $\operatorname{Pic}^0_{X/S,\sigma}$ of the classes of degree zero on
every fibre, and so it is a group scheme over $S$.

## Main definitions

* `DCAG.RigidifiedPicard.degreeLocusZeroGrp`: the group scheme $P^0$.
* `DCAG.RigidifiedPicard.degreeLocusZeroGrpIso`: its functor of points is
  $\operatorname{Pic}^0_{X/S,\sigma}$.

## Main results

* `DCAG.RigidifiedPicard.exists_grp_iso_functorZero`: $\operatorname{Pic}^0_{X/S,\sigma}$ is a group
  scheme with every property of $P$ that is local on the source.

## References

* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.RigidifiedPicard

variable {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f] [IsProper f]
  (hdim : ∀ s : S, topologicalKrullDim ↥(f.fiber s) ≤ 1)
  (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S) (P : Grp (Over S)) (e : yonedaGrp.obj P ≅ functor f σ hσ)

/-- The component $P^0$ with the group structure of the functor
$\operatorname{Pic}^0_{X/S,\sigma}$. -/
def degreeLocusZeroGrp : Grp (Over S) :=
  letI := GrpObj.ofRepresentableBy _ _ (degreeLocusZeroRepresentableBy f hdim σ hσ P e)
  ⟨degreeLocusOver f hdim σ hσ P e 0⟩

/-- The functor of points of $P^0$ is $\operatorname{Pic}^0_{X/S,\sigma}$. -/
def degreeLocusZeroGrpIso :
    yonedaGrp.obj (degreeLocusZeroGrp f hdim σ hσ P e) ≅ functorZero f hdim σ hσ :=
  yonedaGrpObjIsoOfRepresentableBy _ _ (degreeLocusZeroRepresentableBy f hdim σ hσ P e)

/-- A property that is local on the source holds for $P^0$ over $S$ if it holds for $P$. -/
theorem of_isZariskiLocalAtSource_degreeLocusZeroGrp (Q : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtSource Q] (h : Q P.X.hom) : Q (degreeLocusZeroGrp f hdim σ hσ P e).X.hom :=
  IsZariskiLocalAtSource.comp h (degreeLocus f hdim σ hσ P e 0).ι

include e in
/-- If the rigidified Picard functor of a flat proper relative curve is represented by a group
scheme $P$, then the functor $\operatorname{Pic}^0_{X/S,\sigma}$ is represented by a group scheme
that has every property of $P$ over $S$ that is local on the source. -/
theorem exists_grp_iso_functorZero :
    ∃ A : Grp (Over S), Nonempty (yonedaGrp.obj A ≅ functorZero f hdim σ hσ) ∧
      ∀ (Q : MorphismProperty Scheme.{u}) [IsZariskiLocalAtSource Q], Q P.X.hom → Q A.X.hom :=
  ⟨degreeLocusZeroGrp f hdim σ hσ P e, ⟨degreeLocusZeroGrpIso f hdim σ hσ P e⟩, fun Q _ ↦
    of_isZariskiLocalAtSource_degreeLocusZeroGrp f hdim σ hσ P e Q⟩

end DCAG.RigidifiedPicard

end
