/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SectionsWithSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChange
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Preliminaries.Tags.StacksAttribute

/-!
# Sections with support in a closed subspace

Let `X` be an algebraic space over a scheme `S` and let `F` be an abelian sheaf on the small
étale site of `X`. For a subset `T` of the points of `X`, the sections of `F` over an étale
chart whose support maps into `T` form an abelian subsheaf of `F`: the condition is a subgroup
condition over each chart, it is stable under restriction, and it is local on covering sieves.
For `T` the point set of a closed immersion `i : Z ⟶ X` this subsheaf is the sheaf
`H_Z(F)` of Stacks 0A4L, and pushing it to the small étale site of `Z` along the inverse image
gives the functor `H_Z` from abelian sheaves on `X_étale` to abelian sheaves on `Z_étale`.

## Main definitions

* `AlgebraicGeometry.Space.SectionSupportedOn`: the condition on a section of an abelian sheaf
  over an étale chart that its support maps into a prescribed set of points.

## Main results

* `AlgebraicGeometry.Space.eq_zero_of_supportOfSection_eq_empty`: a section with empty support
  is zero.

## Implementation notes

The subsheaf is built as in
`library/AlgebraicSpaceTheory/LimitsOfAlgebraicSpaces/Spaces/SupportedSectionsSubsheaf.lean`, where
the same
construction is carried out for sheaves of modules: the four closure properties of the support
recorded with Stacks 04KA give the subgroup over each chart and its stability under
restriction, and locality is joint surjectivity of a covering sieve on points,
`AlgebraicGeometry.Space.SmallEtale.exists_mem_arrows_pointsMap_eq`. The sheaf condition is
then checked on the underlying sets through `CategoryTheory.Subfunctor.isSheaf_iff`, and
transported back to abelian groups by `CategoryTheory.Presheaf.isSheaf_of_isSheaf_comp`.

The subsheaf on `X_étale` is stated for an arbitrary set `T` of points of an arbitrary presheaf
on the big fppf site, and with the coefficient universe free: no sheafification is involved, so
nothing forces the universe of the abelian groups. The functor `H_Z` to `Z_étale` is a different
matter. Its second factor is the inverse image along `i`, which exists only where the small
étale site has sheafification for abelian groups, and the universe chosen here is `u + 1`, the
universe in which the objects of the site live. There `AlgebraicGeometry.Space.SmallEtale`
carries `HasSheafify` as an instance, so the inverse image is the honest functor
`CategoryTheory.Functor.sheafPullback` rather than a left adjoint extracted from an existence
statement; it is also the universe of the two results about a closed immersion that consumers of
this file use, the left-inverse clause of Stacks 04E5, part (2) and the exactness of the inverse
image of Stacks 04K2. At the wider universe `max (u + 1) v` of
`AlgebraicGeometry.Space.smallEtalePushforward_isRightAdjoint_abelian` the inverse image is only
available as `Classical.choice` of a `Nonempty`, which is why that universe is not used.

Stacks 0A4L also introduces the sections with support `Γ_Z(X, -)`, its right derived functor,
the cohomology with support, the derived functor `R 𝓗_Z` and the spectral sequence relating them;
those are in `StacksFrontier/AlgebraicGeometry/Spaces/GlobalSectionsWithSupport.lean`,
`StacksFrontier/AlgebraicGeometry/Spaces/SectionsWithSupportLeftExact.lean`,
`StacksFrontier/AlgebraicGeometry/Spaces/DerivedSectionsWithSupportEquivalence.lean`,
`StacksFrontier/AlgebraicGeometry/Spaces/CohomologyWithSupportTriangle.lean` and
`StacksFrontier/AlgebraicGeometry/Spaces/CohomologyWithSupportSpectralSequence.lean`, each carrying
the tag with a note naming the part of the section it formalizes.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
* [Stacks Project, Tag 04KB](https://stacks.math.columbia.edu/tag/04KB)
* [Stacks Project, Tag 0A4L](https://stacks.math.columbia.edu/tag/0A4L)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

section Subsheaf

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-! ### Sections with support in a subset of the points -/

/-- A section of an abelian sheaf on the small étale site over an étale chart is *supported
on* a set `T` of points of the ambient presheaf when its support maps into `T`. -/
def SectionSupportedOn (T : Set (points B S hS X))
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X) (σ : F.obj.obj (op U)) : Prop :=
  supportOfSection B S hS X F U σ ⊆ pointsMap B S hS _ U.obj.hom ⁻¹' T

variable {B S hS X} {T : Set (points B S hS X)}
    {F G : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v}}

/-- A section with empty support is zero: its largest open zero locus is the whole chart, so
the restriction criterion applies to the identity. -/
theorem eq_zero_of_supportOfSection_eq_empty (U : SmallEtale B S hS X)
    (σ : F.obj.obj (op U)) (hσ : supportOfSection B S hS X F U σ = ∅) : σ = 0 := by
  have htop : ∀ y : points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj U)),
      y ∈ (largestOpenZeroLocus B S hS X F U σ).1 := by
    intro y
    by_contra hy
    exact (Set.eq_empty_iff_forall_notMem.1 hσ y) hy
  have h := (largestOpenZeroLocus_restrict_iff B S hS X F U σ U (𝟙 U)).2 fun y ↦ htop _
  rw [op_id, F.obj.map_id] at h
  exact h

end Subsheaf

/-! ### The functor `H_Z` of a closed immersion -/

section ClosedImmersion

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Z X : AlgebraicSpaces B S hS}

/-- The direct image of abelian sheaves along a morphism of algebraic spaces with representable
underlying morphism: restriction along base change of étale scheme charts. -/
abbrev smallEtaleAbelianPushforward (i : Z ⟶ X)
    (hr : yoneda.relativelyRepresentable i.hom) :
    Sheaf (SmallEtale.topology B S hS Z.1) AddCommGrpCat.{v} ⥤
      Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{v} :=
  letI := (smallBaseChange_isMorphismOfSites B S hS i hr).toIsContinuous
  (smallBaseChange B S hS i hr).sheafPushforwardContinuous AddCommGrpCat.{v}
    (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Z.1)

/-- The direct image of abelian sheaves on small étale sites is additive: it is restriction
along a functor, so it is computed on sections. -/
instance smallEtaleAbelianPushforward_additive (i : Z ⟶ X)
    (hr : yoneda.relativelyRepresentable i.hom) :
    (smallEtaleAbelianPushforward.{v} B S hS i hr).Additive where
  map_add := by
    refine Sheaf.hom_ext ?_
    ext U x
    rfl

end ClosedImmersion

end AlgebraicGeometry.Space

end
