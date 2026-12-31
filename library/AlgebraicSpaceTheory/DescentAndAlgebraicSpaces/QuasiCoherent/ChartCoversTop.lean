/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/ChartCoversTop.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.ChartRefinement

/-!
# The étale charts of the members of an étale covering

## Main definitions

* `AlgebraicGeometry.Space.memberChart`: the étale chart of `X` given by an étale chart of a member
  of a family of étale morphisms to `X`.

## Main results

* `AlgebraicGeometry.Space.coversTop_of_isEtaleCovering`: the étale charts of the members of an
  étale covering of `X` cover `X`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

/-- The chart of the small étale site of `X` attached to a member `i` of a family of algebraic
spaces étale over `X` together with a chart of that member: the chart postcomposed with `f i`. -/
abbrev memberChart (p : Σ i : I, SmallEtale B S hS (Yi i).1) : SmallEtale B S hS X.1 :=
  (smallEtalePostcomp B S hS (f p.1) (hf p.1)).obj p.2

/-- The charts of the members of an étale covering cover the final object of the small étale site
of `X`. -/
theorem coversTop_of_isEtaleCovering
    (hcov : IsEtaleCovering B S hS (fun i ↦ (Yi i).1) (fun i ↦ (f i).hom)) :
    (SmallEtale.topology B S hS X.1).CoversTop
      (memberChart B S hS Yi f hcov.etale) := by
  intro W
  obtain ⟨V, q, hcover⟩ := exists_refinement_of_isEtaleCovering B S hS Yi f hcov W
  refine (SmallEtale.topology B S hS X.1).superset_covering ?_ hcover
  rintro Z r ⟨_, b, _, ⟨i⟩, rfl⟩
  exact ⟨⟨i, V i⟩, ⟨b⟩⟩

end AlgebraicGeometry.Space

end
