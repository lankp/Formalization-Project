/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProetaleEtaleSheafPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.Presheaf.Functoriality.StructuredArrowCompletion
public import SchemeTheory.EtaleCohomology.BaseChangeContinuous
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison

/-!
# The small étale and the small pro-étale site among all schemes

Let `S` be a scheme. The functors from the small étale and from the small pro-étale site of `S` to
the category of all `S`-schemes, with the étale topology, are cocontinuous; the first is also
continuous.

## References

* [Stacks Project, Tag 0GLZ](https://stacks.math.columbia.edu/tag/0GLZ)
* [Stacks Project, Tag 098A](https://stacks.math.columbia.edu/tag/098A)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- The functor from the small étale site of `S` to all `S`-schemes with the étale topology is
continuous. -/
lemma Scheme.Etale.forget_isContinuous (S : Scheme.{u}) :
    (Scheme.Etale.forget S).IsContinuous S.smallEtaleTopology (Scheme.etaleTopology.over S) := by
  let : RepresentablyFlat (Scheme.Etale.forget S) :=
    flat_of_preservesFiniteLimits (Scheme.Etale.forget S)
  rw [Functor.isContinuous_iff_coverPreserving]
  exact (Scheme.Etale.forget S).coverPreserving_restrictedTopology _

attribute [local instance] Scheme.Etale.forget_isContinuous

/-- The functor from the small étale site of `S` to all `S`-schemes with the étale topology is
cocontinuous. -/
lemma Scheme.Etale.forget_isCocontinuous (S : Scheme.{u}) :
    (Scheme.Etale.forget S).IsCocontinuous S.smallEtaleTopology
      (Scheme.etaleTopology.over S) := by
  let : (Scheme.Etale.forget S).IsContinuous
      ((Scheme.Etale.forget S).restrictedTopology (Scheme.etaleTopology.over S))
      (Scheme.etaleTopology.over S) := Scheme.Etale.forget_isContinuous S
  change (Scheme.Etale.forget S).IsCocontinuous
    ((Scheme.Etale.forget S).restrictedTopology (Scheme.etaleTopology.over S)) _
  infer_instance

attribute [local instance] Scheme.Etale.forget_isCocontinuous

/-- The functor from the small pro-étale site of `S` to all `S`-schemes with the étale topology is
cocontinuous. -/
lemma Scheme.ProEt.forget_isCocontinuous (S : Scheme.{u}) :
    (Scheme.ProEt.forget S).IsCocontinuous (Scheme.ProEt.topology S)
      (Scheme.etaleTopology.over S) := by
  have hle : Scheme.etaleTopology.over S ≤ Scheme.proetaleTopology.over S :=
    GrothendieckTopology.over_mono Scheme.etaleTopology_le_proetaleTopology S
  let : (Scheme.ProEt.forget S).IsContinuous
      ((Scheme.ProEt.forget S).restrictedTopology (Scheme.proetaleTopology.over S))
      (Scheme.proetaleTopology.over S) := by
    rw [Functor.isContinuous_iff_coverPreserving]
    exact (Scheme.ProEt.forget S).coverPreserving_restrictedTopology _
  constructor
  intro X R hR
  rw [Scheme.ProEt.topology_eq_inducedTopology,
    ← Functor.restrictedTopology_eq_inducedTopology]
  exact Functor.IsCocontinuous.cover_lift (hle _ hR)

end AlgebraicGeometry
