/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProetaleEtaleSheafPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Presheaf
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.Topology.Order
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.EtaleCohomology.BaseChangeContinuous
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison
public import Preliminaries.SitesAndSheaves.Continuous

/-!
# The inverse image of an étale sheaf on the small pro-étale site

Let `S` be a scheme.  The inclusion `u : S_étale → S_proétale` of the small étale category into
the small pro-étale category is a continuous functor of sites, so it defines a morphism of sites
`ε : S_proétale → S_étale`, whose inverse image `ε⁻¹ = u^s` is the sheafification of the left Kan
extension along `u`.  This file computes `ε⁻¹` by a formula: for a sheaf `ℱ` on `S_étale` the rule
sending a pro-étale object `f : Y → S` to `Γ(Y_étale, f_étale⁻¹ℱ)` is a sheaf on `S_proétale`, and
it is `ε⁻¹ℱ`.

The rule is realized as the restriction to `S_proétale` of the inverse image of `ℱ` on *all*
`S`-schemes for the big étale topology localized at `S`.

## Main definitions

* `AlgebraicGeometry.Scheme.bigEtaleInverseImage` is the inverse image of a sheaf on the small
  étale site of `S` along the inclusion of the small étale category into all `S`-schemes.

## Implementation notes

The small sites are Mathlib's: `AlgebraicGeometry.Scheme.Etale` with
`AlgebraicGeometry.Scheme.smallEtaleTopology`, and `AlgebraicGeometry.Scheme.ProEt` with
`AlgebraicGeometry.Scheme.ProEt.topology`.  The coefficient universe is independent of the
universe of the scheme and large enough for the Kan extensions: sheaves of types valued in
`Type (max (u + 1) v)`, the objects of both small categories living in `Type (u + 1)`.

## References

* [Stacks Project, Tag 0GLZ](https://stacks.math.columbia.edu/tag/0GLZ)
* [Stacks Project, Tag 098A](https://stacks.math.columbia.edu/tag/098A)
* [Stacks Project, Tag 09XN](https://stacks.math.columbia.edu/tag/09XN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

/-! ### The two forgetful functors of the small sites -/

namespace AlgebraicGeometry

/-- The forgetful functor from the small étale category to `S`-schemes is continuous. -/
public lemma Scheme.Etale.forget_isContinuous (S : Scheme.{u}) :
    (Scheme.Etale.forget S).IsContinuous S.smallEtaleTopology (Scheme.etaleTopology.over S) := by
  let : RepresentablyFlat (Scheme.Etale.forget S) :=
    flat_of_preservesFiniteLimits (Scheme.Etale.forget S)
  rw [Functor.isContinuous_iff_coverPreserving]
  exact (Scheme.Etale.forget S).coverPreserving_restrictedTopology _

attribute [local instance] Scheme.Etale.forget_isContinuous

/-- The forgetful functor from the small étale category to `S`-schemes is cocontinuous. -/
public lemma Scheme.Etale.forget_isCocontinuous (S : Scheme.{u}) :
    (Scheme.Etale.forget S).IsCocontinuous S.smallEtaleTopology
      (Scheme.etaleTopology.over S) := by
  let : (Scheme.Etale.forget S).IsContinuous
      ((Scheme.Etale.forget S).restrictedTopology (Scheme.etaleTopology.over S))
      (Scheme.etaleTopology.over S) := Scheme.Etale.forget_isContinuous S
  change (Scheme.Etale.forget S).IsCocontinuous
    ((Scheme.Etale.forget S).restrictedTopology (Scheme.etaleTopology.over S)) _
  infer_instance

attribute [local instance] Scheme.Etale.forget_isCocontinuous

/-- The forgetful functor from the small pro-étale category to `S`-schemes is cocontinuous for
the big étale topology localized at `S`: an étale covering is a pro-étale covering. -/
public lemma Scheme.ProEt.forget_isCocontinuous (S : Scheme.{u}) :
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

end
