/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/SeparatingPointsTangentVectors/DegreeTwoGeneration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.FreePresentation
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.PinnedTwist
public import SchemeTheory.PropertiesOfSchemes.SectionPowerOverOpen.Basic
public import SchemeTheory.PropertiesOfSchemes.StalkwiseGeneration.Basic
public import SchemeTheory.MorphismsOfSchemes.CoproductImmersion
public import Preliminaries.MoreOnAlgebra.PicardUFD.Affine
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import SchemeTheory.Varieties.ClosedPointFinrank
public import SchemeTheory.EtaleMorphismsOfSchemes.RelativeProjSeparated
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.DegreeOne
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.Topology
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.Dimension.Basic
public import Preliminaries.Topology.Dimension.Codimension
public import Mathlib.RingTheory.Nullstellensatz
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.SeparatingPointsTangentVectors.Basic
public import SchemeTheory.MoreOnMorphisms.QuasiFiniteEtaleLocalisation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme

/-!
# Generation of an invertible module from the degree-two hypothesis

Let `k` be an algebraically closed field, let `X` be proper over `k` through `p` and let `ℒ` be
an invertible module on `X`. If `H⁰(X, ℒ) ⟶ H⁰(Z, ℒ|_Z)` is surjective for every closed
subscheme `Z ⊆ X` which is zero-dimensional of degree two over `k`, then the global sections of
`ℒ` generate it.

This is the step of [Stacks, Tag 0E8T](https://stacks.math.columbia.edu/tag/0E8T) that cannot be
routed through condition (1) of [Stacks, Tag
0E8S](https://stacks.math.columbia.edu/tag/0E8S): separation of closed points does not imply
generation when `X` has a single closed point, as
`library/SchemeTheory/Varieties/SeparatingPointsTangentVectors/Basic.lean` records with
two counterexamples. The degree-two hypothesis is therefore consumed directly, and the
one-point case is treated on its own, where an invertible module has a nonvanishing global
section outright.

## Auxiliary results

* `AlgebraicGeometry.maximalIdeal_stalk_eq_bot_of_field` and
  `AlgebraicGeometry.mem_nonvanishingLocus_of_ne_zero_of_field`: on the spectrum of a field every
  nonzero global section of a module is nonvanishing.
* `AlgebraicGeometry.mem_nonvanishingLocus_of_not_vanishesAlong`: a global section which does not
  vanish at a point, in the sense that its pullback to the residue-field point is nonzero, is
  nonvanishing there. This is [Stacks, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
  together with the previous item.
* `AlgebraicGeometry.exists_mem_nonvanishingLocus_of_subsingleton`: on a one-point scheme an
  invertible module has a global section nonvanishing at that point.
* `AlgebraicGeometry.generatesStalks_of_forall_exists_mem_nonvanishingLocus`: a family of global
  sections of an invertible module which at every point has a nonvanishing member generates the
  stalks.

## What is not proved here

The morphism produced here realizes the linear system spanned by the finitely many generating
sections, and nothing below shows that system to be *complete*: the criterion of
[Stacks, Tag 0E8S](https://stacks.math.columbia.edu/tag/0E8S), as
`AlgebraicGeometry.isClosedImmersion_of_surjectsOnDegreeTwo` consumes it, asks the family of
sections to exhaust `H⁰(X, ℒ)`, because the separating section the degree-two hypothesis
produces is an arbitrary global section and must itself be pulled back from the target. Closing
that gap needs the finite-dimensionality of `H⁰(X, ℒ)` of
[Stacks, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6) — so that a `k`-basis can be taken
as the generating family — together with the `k`-linearity of the comparison
`H⁰(𝐏, 𝒪(1)) ⟶ H⁰(X, ℒ)` and of vanishing at a point, neither of which is available at the
spelling in which the pullback of sections is stated here. So
`AlgebraicGeometry.isRelativelyVeryAmple_of_surjectsOnDegreeTwo_of_complete` still takes its
morphism, its twist isomorphism and its completeness hypothesis.

## References

* [Stacks Project, Tag 0E8T](https://stacks.math.columbia.edu/tag/0E8T)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open DCAG.Ample (IsInvertibleModule)

universe u

namespace AlgebraicGeometry

/-! ### Nonvanishing at a point and vanishing along the residue-field point -/

/-- **The local ring of the spectrum of a field has zero maximal ideal**, being the field. -/
theorem maximalIdeal_stalk_eq_bot_of_field (K : Type u) [Field K] (z : Spec (.of K)) :
    IsLocalRing.maximalIdeal ((Spec (.of K)).presheaf.stalk z) = ⊥ := by
  let e : (Spec (.of K)).presheaf.stalk z ≅ CommRingCat.of K :=
    (Spec (.of K)).presheaf.stalkCongr
      (by rw [show z = IsLocalRing.closedPoint K from Subsingleton.elim _ _]; rfl) ≪≫
      stalkClosedPointIso (.of K)
  exact (Ideal.map_eq_bot_iff_of_injective (ConcreteCategory.bijective_of_isIso e.hom).1).mp
    ((IsLocalRing.map_maximalIdeal_of_surjective e.hom.hom
      (ConcreteCategory.bijective_of_isIso e.hom).2).trans IsLocalRing.maximalIdeal_eq_bot)

/-- **A nonzero global section of a module on the spectrum of a field is nonvanishing.** The
local ring is the field, so `𝔪 · M` is the zero submodule, and the germ of a nonzero global
section on a one-point space is nonzero. -/
theorem mem_nonvanishingLocus_of_ne_zero_of_field (K : Type u) [Field K]
    (M : (Spec (.of K)).Modules) (t : Γ(M, ⊤)) (ht : t ≠ 0) (z : Spec (.of K)) :
    z ∈ DCAG.Ample.nonvanishingLocus M t := by
  have hbot : DCAG.ModuleStalk.maximalSmul M z = ⊥ := by
    change IsLocalRing.maximalIdeal ((Spec (.of K)).presheaf.stalk z) • (⊤ : Submodule _ _) = ⊥
    rw [maximalIdeal_stalk_eq_bot_of_field, Submodule.bot_smul]
  intro hmem
  rw [hbot, Submodule.mem_bot] at hmem
  refine ht ?_
  let F : TopCat.Sheaf AddCommGrpCat.{u} (Spec (.of K)) := ⟨M.presheaf, M.isSheaf⟩
  refine TopCat.Presheaf.section_ext F ⊤ t 0 fun y _ => ?_
  rw [Subsingleton.elim y z, map_zero]
  exact hmem

/-- **A global section which does not vanish at a point is nonvanishing there.** Vanishing at `x`
means that the pullback of the section to `Spec κ(x)` is zero; the nonvanishing locus of that
pullback is the preimage of the nonvanishing locus by [Stacks, Tag
0H78](https://stacks.math.columbia.edu/tag/0H78), and over a field a nonzero section is
nonvanishing. -/
theorem mem_nonvanishingLocus_of_not_vanishesAlong {X : Scheme.{u}} (L : X.Modules) (x : X)
    (s : Γ(L, ⊤)) (hs : ¬ VanishesAlong (X.fromSpecResidueField x) s) :
    x ∈ DCAG.Ample.nonvanishingLocus L s := by
  have hz := mem_nonvanishingLocus_of_ne_zero_of_field (X.residueField x)
    ((Scheme.Modules.pullback (X.fromSpecResidueField x)).obj L)
    (DCAG.NonvanishingPullback.pullbackGlobalSection (X.fromSpecResidueField x) L s) hs
    (IsLocalRing.closedPoint (X.residueField x))
  have h := (DCAG.NonvanishingPullback.mem_nonvanishingLocus_pullback_iff
    (X.fromSpecResidueField x) L s
    (IsLocalRing.closedPoint (X.residueField x))).mp hz
  have heq : (X.fromSpecResidueField x) (IsLocalRing.closedPoint (X.residueField x)) = x :=
    X.fromSpecResidueField_apply x _
  rwa [heq] at h

end AlgebraicGeometry

end
