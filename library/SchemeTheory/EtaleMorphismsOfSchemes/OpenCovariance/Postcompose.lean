/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/OpenCovariance/Postcompose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.DescentFullyFaithful
public import SchemeTheory.EtaleCohomology.Etale.SupportSections
public import SchemeTheory.EtaleMorphismsOfSchemes.UnramifiedTopological.Sections
public import SchemeTheory.EtaleCohomology.ClosedImmersionsPushforward.LiftingMorphisms
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Topology.LocallyClosed
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import SchemeTheory.TopologiesOnSchemes.Etale.BaseChangeCommutation
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRepresentable
public import Mathlib.CategoryTheory.Adjunction.CompositionIso

/-!
# Post-composition with an open immersion and images of finite supports

Let `j : X' ⟶ X` be an open immersion in a big étale site. This file sets up the comparison of
the small étale sites of `X'` and `X` used to build the covariance map
`(j ≫ f)_!(F|_{X'}) ⟶ f_!F` of Stacks 0F6S: post-composition with `j`, restriction of abelian
sheaves along `j`, the open immersions `X'_V ⟶ X_V` it induces on étale base changes, and the
image of a support finite over an étale test object `V` under them.

## Implementation notes

Post-composition with `j` is `AlgebraicGeometry.smallEtalePostcompose` at `j` itself, viewed as
an object of the small étale site of `X`, so full faithfulness, preservation of fibre products
and continuity are the general statements proved there. Fullness needs the structure morphism
of that object to be a monomorphism, which it is because an open immersion is.

`AlgebraicGeometry.SmallEtale.openCovarianceSupportOpen` and
`AlgebraicGeometry.SmallEtale.openCovarianceSupportObject` are convenience abbreviations for the
canonical open of a finite support and that open as an object of the small étale site.

## References

* [Stacks Project, Tag 0F6S](https://stacks.math.columbia.edu/tag/0F6S)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) {X' X Y : B.Scheme} (j : X' ⟶ X)
  [IsOpenImmersion (B.inclusion.map j)]

section Postcompose

/-- An open immersion of a big étale site is a monomorphism of that site. -/
public instance mono_openImmersion : Mono j := by
  refine ⟨fun {Z} g h e => B.inclusion.map_injective ?_⟩
  have : Mono (B.inclusion.map j) := inferInstance
  rw [← cancel_mono (B.inclusion.map j), ← Functor.map_comp, ← Functor.map_comp, e]

/-- Post-composition between slice categories preserves fibre products: the forgetful functor
of a slice creates connected limits, and post-composition does not change it. -/
public instance preservesPullbacks_overMap {P Q : B.Scheme} (g : P ⟶ Q) :
    PreservesLimitsOfShape WalkingCospan (Over.map g) := by
  have h : PreservesLimitsOfShape WalkingCospan (Over.map g ⋙ Over.forget Q) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan (Over.forget P))
  exact preservesLimitsOfShape_of_reflects_of_preserves (Over.map g) (Over.forget Q)

end Postcompose

section BaseChangeHom

variable (f : X ⟶ Y)

omit [IsOpenImmersion (B.inclusion.map j)] in
/-- Precomposing with an isomorphism of schemes does not change the image of a morphism. -/
public theorem scheme_range_comp_iso {P Q R : Scheme.{u}} (e : P ⟶ Q) [IsIso e] (k : Q ⟶ R) :
    Set.range (e ≫ k).base = Set.range k.base := by
  have hsurj : Function.Surjective e.base := fun x =>
    ⟨(inv e).base x, congrArg (fun m : Q ⟶ Q => m.base x) (IsIso.inv_hom_id e)⟩
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hsurj.range_eq, Set.image_univ]

end BaseChangeHom

end AlgebraicGeometry.SmallEtale

end
