/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Localization.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Triangulated.Defs
public import Preliminaries.DerivedCategories.Quotient
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Defs

/-!
# The definitions on singularity categories that the statements of [Lan26g] use

The singularity category `D_sg(X)` of an algebraic space `X` is the Verdier quotient of `D^b_coh(X)`
by `Perf(X)`.  A functor `F` on the derived categories that preserves `D^b_coh` induces a functor
`G` on the singularity categories if `G` commutes with `F` and the quotient functors; by the
universal property of the quotient, `G` is then unique up to isomorphism.  The loci `fm_sg(K)` and
`FM_sg(K)` of a kernel `K` are defined with this notion.

## Main definitions

* `DCAG.SingularityCategory.Dsg`, `…toDsg`: the category `D_sg(X)` and the quotient functor
  `D^b_coh(X) ⥤ D_sg(X)`.
* `DCAG.SingularityCategory.IsInducedOnDsg`: a functor on `D_sg` is induced by `F`.
* `DCAG.SingularityCategory.IsFullyFaithfulOnDsg`, `…IsEquivalenceOnDsg`: `F` induces a
  fully faithful functor, respectively an equivalence, of singularity categories.
* `DCAG.SingularityCategory.fullyFaithfulLocus`, `…equivalenceLocus`: the loci `fm_sg(K)`
  and `FM_sg(K)`.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Sections 1 and 5.
* [Stacks] The Stacks Project, Tags 05RI and 05RJ.

## Tags

singularity category, Verdier quotient, Fourier–Mukai locus, étale germ
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.SingularityCategory

open AlgebraicSpace DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The shift functors of `D^b_coh(X)` are additive.  This is Mathlib's instance for full
subcategories; stated here because the instance search exceeds the default limits. -/
instance additive_shiftFunctor_dbCoh (X : AlgebraicSpaces B S hS) (n : ℤ) :
    (shiftFunctor (DbCoh X).FullSubcategory n).Additive :=
  ObjectProperty.instAdditiveFullSubcategoryShiftFunctor _ n

/-- The perfect objects of `D^b_coh(X)`.  For Noetherian `X` these are all perfect objects of
`D(𝒪_X)`.  An abbreviation, so that the closure under shifts and isomorphisms of an inverse image
applies. -/
abbrev perfDbCoh (X : AlgebraicSpaces B S hS) : ObjectProperty (DbCoh X).FullSubcategory :=
  (Perf X).inverseImage (DbCoh X).ι

/-- **The singularity category** `D_sg(X) = D^b_coh(X)/Perf(X)` of an algebraic space `X`, the
Verdier quotient (Stacks, Tag 05RI, AxiomMath's `ObjectProperty.verdierQuotient`).  An abbreviation,
so that the triangulated structure of a Verdier quotient applies. -/
abbrev Dsg (X : AlgebraicSpaces B S hS) : Type _ := (perfDbCoh X).verdierQuotient

/-- The quotient functor `π^sg : D^b_coh(X) ⥤ D_sg(X)`.  An abbreviation, so that the exactness of
the quotient functor and its universal property apply. -/
abbrev toDsg (X : AlgebraicSpaces B S hS) : (DbCoh X).FullSubcategory ⥤ Dsg X :=
  (perfDbCoh X).trW.Q

variable {Y₁ Y₂ : AlgebraicSpaces B S hS}

/-- The functor `D^b_coh(Y₁) ⥤ D^b_coh(Y₂)` induced by a functor on the derived categories that
preserves `D^b_coh`. -/
abbrev dbCohMap (F : D B S hS Y₁ ⥤ D B S hS Y₂) (hb : DbCoh Y₁ ≤ (DbCoh Y₂).inverseImage F) :
    (DbCoh Y₁).FullSubcategory ⥤ (DbCoh Y₂).FullSubcategory :=
  (DbCoh Y₂).lift ((DbCoh Y₁).ι ⋙ F) fun A ↦ hb _ A.property

/-- The functor `G : D_sg(Y₁) ⥤ D_sg(Y₂)` is **induced** by the functor `F` on the derived
categories: `F` preserves `D^b_coh`, and `G` commutes with `F` and the quotient functors up to
isomorphism (Stacks, Tag 05RJ).  Such a `G` is unique up to isomorphism. -/
def IsInducedOnDsg (F : D B S hS Y₁ ⥤ D B S hS Y₂) (G : Dsg Y₁ ⥤ Dsg Y₂) : Prop :=
  ∃ hb : DbCoh Y₁ ≤ (DbCoh Y₂).inverseImage F,
    Nonempty (toDsg Y₁ ⋙ G ≅ dbCohMap F hb ⋙ toDsg Y₂)

/-- The functor `F` induces a fully faithful functor `D_sg(Y₁) ⥤ D_sg(Y₂)`. -/
def IsFullyFaithfulOnDsg (F : D B S hS Y₁ ⥤ D B S hS Y₂) : Prop :=
  ∃ G : Dsg Y₁ ⥤ Dsg Y₂, IsInducedOnDsg F G ∧ G.Full ∧ G.Faithful

/-- The functor `F` induces an equivalence `D_sg(Y₁) ⥤ D_sg(Y₂)`. -/
def IsEquivalenceOnDsg (F : D B S hS Y₁ ⥤ D B S hS Y₂) : Prop :=
  ∃ G : Dsg Y₁ ⥤ Dsg Y₂, IsInducedOnDsg F G ∧ G.IsEquivalence

section Loci

variable {S' : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Definition 5.2** (`def:singular_FM_locus`), the locus `fm_sg(E)`: the points `p` of `|S'|`
that have an étale germ `(U, u)` such that `Φ_{E_t}^sg` is fully faithful, for the base change `E_t`
of `E` along `t : Spec 𝒪_{U,u} ⟶ S'`.

Source statement: "Assume \Cref{setup:relatively_perfect_adjoint_pair}. Write
$\operatorname{fm}_{\operatorname{sg}}(E)$ (resp.\ $\operatorname{FM}_{\operatorname{sg}}(E)$) for
the collection of $p\in |S|$ such that there exists an \'{e}tale germ $s\colon (U,u)\to (S,p)$ such
that $\Phi_{\mathbf{L}(s^\prime)^\ast E}^{\operatorname{sg}}$ is fully faithful (resp.\ an
equivalence); here $s^\prime \colon Y_1\times_S Y_2 \times_S \operatorname{Spec}(\mathcal{O}_{U,u})
\to Y_1\times_S Y_2$ is the canonical projection induced by the composite
$\operatorname{Spec}(\mathcal{O}_{U,u}) \to U \xrightarrow{s} S$ of the canonical morphism and $s$."
The set is defined for every kernel; the hypotheses of Setup 4.2 are those of the results.
Definition 1.4 (`introdef:germwise_loci`) of the introduction is the same definition. -/
@[paper Lan26g "def:singular_FM_locus" "(fully faithful)",
  paper Lan26g "introdef:germwise_loci" "(fully faithful)"]
def fullyFaithfulLocus (K : D B S hS (pullback f₁ f₂)) : Set (Pts S') :=
  {p | ∃ s : EtaleGerm S' p, IsFullyFaithfulOnDsg (IntegralTransform.fibreTransform f₁ f₂ s.localHom
    K)}

/-- **Definition 5.2** (`def:singular_FM_locus`), the locus `FM_sg(E)`: the points `p` of `|S'|`
that have an étale germ `(U, u)` such that `Φ_{E_t}^sg` is an equivalence, for the base change `E_t`
of `E` along `t : Spec 𝒪_{U,u} ⟶ S'`.  The source statement is quoted at `fullyFaithfulLocus`. -/
@[paper Lan26g "def:singular_FM_locus" "(equivalence)",
  paper Lan26g "introdef:germwise_loci" "(equivalence)"]
def equivalenceLocus (K : D B S hS (pullback f₁ f₂)) : Set (Pts S') :=
  {p | ∃ s : EtaleGerm S' p, IsEquivalenceOnDsg (IntegralTransform.fibreTransform f₁ f₂ s.localHom
    K)}

variable {f₁ f₂}

end Loci

end DCAG.SingularityCategory
