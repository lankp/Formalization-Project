/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/SectionsEquivBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.TautologicalDatumBaseChangeSpec
public import SchemeTheory.Divisors.ProjectiveBundle.ClassifiesDescent.Uniqueness
public import SchemeTheory.Divisors.ProjectiveBundle.Sections
public import SchemeTheory.Divisors.ReflexiveStalk.Basic

/-!
# Tautological data with isomorphic universal quotients

Two tautological data on a projective bundle whose universal quotients agree up to an isomorphism of
the twists give the same map from sections to invertible quotients.

## Main results

* `DCAG.RelativeProj.TautologicalDatum.sectionsMap_eq_of_univ_comp`

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.RelativeProj

namespace TautologicalDatum

variable {X : Scheme.{u}} {F : X.Modules} [F.IsQuasicoherent]

/-- If the universal quotient of `D` followed by an isomorphism of the twists is that of `D'`, then
`D` and `D'` give the same map from sections to classes of invertible quotients. -/
theorem sectionsMap_eq_of_univ_comp (D D' : TautologicalDatum X F) (φ : D.twist ≅ D'.twist)
    (h : D.univ ≫ φ.hom = D'.univ) : D.sectionsMap = D'.sectionsMap := by
  funext σ
  refine Quotient.sound ⟨(Scheme.Modules.pullback σ.1).mapIso φ, ?_⟩
  change (D.pullbackQuotientMap σ.1 σ.2) ≫ (Scheme.Modules.pullback σ.1).map φ.hom =
    D'.pullbackQuotientMap σ.1 σ.2
  simp only [pullbackQuotientMap, Category.assoc, ← Functor.map_comp, h]

end TautologicalDatum

end DCAG.RelativeProj

end
