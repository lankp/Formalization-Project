/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentPerfectObjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.QuasiCompactInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.RestrictToSmaller
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectObject
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import SchemeTheory.CohomologyOfSchemes.CompactOpenInduction.Basic

/-!
# Relatively perfect objects in a relative descent situation

Let `S = lim Sᵢ` be a directed limit of quasi-compact quasi-separated schemes with affine transition
maps, `X₀ ⟶ S₀` flat and of finite presentation, and `Xᵢ ⟶ Sᵢ` and `X ⟶ S` its base changes
([Stacks, Tag 0DI6]).  By [Stacks, Tag 0DI8] the category of `S`-perfect objects of `D(𝒪_X)` is the
colimit of the categories of `Sᵢ`-perfect objects of `D(𝒪_{Xᵢ})`.  The file states one half: every
`S`-perfect object of `D(𝒪_X)` is the derived pullback of an `Sᵢ`-perfect object of `D(𝒪_{Xᵢ})`, for
some `i`.

## Main definitions

* `AlgebraicGeometry.RelativeDescentSituation.structureMapAt`: the morphism `Xᵢ ⟶ Sᵢ`.
* `AlgebraicGeometry.RelativeDescentSituation.structureMapLimit`: the morphism `X ⟶ S`.
* `AlgebraicGeometry.RelativeDescentSituation.StageCertificates` and
  `AlgebraicGeometry.RelativeDescentSituation.LimitCertificates`: the derived tensor products over
  the inverse images of `𝒪_{Sᵢ}` and `𝒪_S`.
* `AlgebraicGeometry.RelativeDescentSituation.PerfectEssentiallySurjective`: every `S`-perfect
  object comes from some `Xᵢ`.

## References

* [Stacks Project, Tag 0DI6](https://stacks.math.columbia.edu/tag/0DI6)
* [Stacks Project, Tag 0DI8](https://stacks.math.columbia.edu/tag/0DI8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open StrictlyPerfect
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry.RelativeDescentSituation

variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] (D : RelativeDescentSituation.{u, u} I)

/-- The morphism `Xᵢ ⟶ Sᵢ`, the base change of `X₀ ⟶ S₀`. -/
abbrev structureMapAt (i : D.LaterIndex) :
    D.schemeAt i ⟶ D.descent.system.obj (op i.1) :=
  pullback.snd D.X₀.hom (D.baseMap i)

/-- The morphism `X ⟶ S`, the base change of `X₀ ⟶ S₀`. -/
abbrev structureMapLimit : D.limitScheme ⟶ D.descent.limitCone.pt :=
  pullback.snd D.X₀.hom (D.descent.limitCone.π.app (op D.descent.base))

/-- The derived tensor products on the open subspaces of `Xᵢ` with the inverse image of
`𝒪_{Sᵢ}`. -/
abbrev StageCertificates (i : D.LaterIndex) : Type _ :=
  ∀ U : Opens (RingedSpace.inverseImage (D.descent.system.obj (op i.1)).toRingedSpace
      (D.structureMapAt i).base).carrier,
    RingedSpace.CertifiedDerivedSheafTensoring.{u + 1, u}
      ((RingedSpace.inverseImage (D.descent.system.obj (op i.1)).toRingedSpace
        (D.structureMapAt i).base).restrict U.isOpenEmbedding)

/-- The derived tensor products on the open subspaces of `X` with the inverse image of `𝒪_S`. -/
abbrev LimitCertificates : Type _ :=
  ∀ U : Opens (RingedSpace.inverseImage D.descent.limitCone.pt.toRingedSpace
      D.structureMapLimit.base).carrier,
    RingedSpace.CertifiedDerivedSheafTensoring.{u + 1, u}
      ((RingedSpace.inverseImage D.descent.limitCone.pt.toRingedSpace
        D.structureMapLimit.base).restrict U.isOpenEmbedding)

/-- **Every `S`-perfect object comes from a stage**: every object of `D(𝒪_X)` perfect relative to
`S` is the derived pullback of an object of `D(𝒪_{Xᵢ})` perfect relative to `Sᵢ`, for some `i`.  See
also [Stacks, Tag 0DI8]. -/
def PerfectEssentiallySurjective (cl : D.LimitCertificates)
    (cs : ∀ i : D.LaterIndex, D.StageCertificates i) : Prop :=
  letI : Flat D.X₀.hom := D.flat
  letI : LocallyOfFinitePresentation D.X₀.hom :=
    D.finitePresentation.locallyOfFinitePresentation
  ∀ E : DerivedCategory (OXMod.{u, u} D.limitScheme.toRingedSpace),
    D.structureMapLimit.IsPerfectRelativeTo cl E →
      ∃ (i : D.LaterIndex) (Ei : DerivedCategory (OXMod.{u, u} (D.schemeAt i).toRingedSpace)),
        (D.structureMapAt i).IsPerfectRelativeTo (cs i) Ei ∧
          Nonempty ((derivedPullback (D.projection i).toLRSHom.toShHom).obj Ei ≅ E)

end AlgebraicGeometry.RelativeDescentSituation

end
