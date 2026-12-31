/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleLocalRing.Defs
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IsTensorProduct
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
public import Preliminaries.CommutativeAlgebra.HenselizationUniverse.Basic
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.HenselizationTower
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.FlatnessAndReducedness
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NoetherianCompletions
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NormalityAndDimension
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
import Preliminaries.Tags.Attribute

/-!
# Local rings over which the direct image is a localization

A Noetherian local ring `A` has property (FF), respectively (EQ), if the functor `Φ` over the closed
point is fully faithful, respectively an equivalence, for every proper morphism `g : Y ⟶ Spec A`
from a regular algebraic space with `𝒪 ≅ Rg_*𝒪_Y`.

## Main definitions

* `DCAG.DirectImageLocalization.HasFullyFaithfulDirectImages`: property (FF).
* `DCAG.DirectImageLocalization.HasEquivalenceDirectImages`: property (EQ).
* `DCAG.DirectImageLocalization.HasFullyFaithfulDirectImagesAfterCompletion`: property (FF)
  for the completed strict henselization of the completion.
* `DCAG.DirectImageLocalization.HasFullyFaithfulDirectImagesAt`: property (FF) for the
  completion of the étale local ring at a geometric point of an algebraic space.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 5.7 and
  Theorem 11.8.

## Tags

derived direct image, Verdier quotient, fully faithful, local ring
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry (yonedaSpace)
open AlgebraicGeometry AlgebraicGeometry.Space IsLocalRing AlgebraicGeometry.BigFppfOver

universe u

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (B S hS) in
/-- **Definition 5.7** (`def:ff-supported`), property (FF): the functor `Φ` over the closed point is
fully faithful for every proper morphism `g : Y ⟶ Spec A` from a regular algebraic space with
`𝒪 ≅ Rg_*𝒪_Y`.

Source statement: "Let $A$ be a Noetherian local ring with closed point $x$. Consider the proper
morphisms $g\colon Y \to \operatorname{Spec}(A)$ such that $Y$ is a regular Noetherian algebraic
space and $g$ satisfies $\mathcal{O}_{\operatorname{Spec}(A)} \cong \mathbf{R}g_\ast\mathcal{O}_Y$.
We say that $A$ has property $(\textrm{FF})$ (resp. property $(\textrm{EQ})$) if $\Phi^{\{x\}}_g$ is
fully faithful (resp. an equivalence) for every such $g$."

The space `Y` is Noetherian because it is proper over `Spec A`.  The schemes and spaces are those of
the big fppf site `B` over `S`, so the property says something only if `B` contains `Spec A`.  By
`AlgebraicGeometry.BigFppfSite.contains_spec_adicCompletion_of_isHenselization`, a site containing
the spectrum of a Noetherian local ring contains that of its completed strict henselization, for
which the property is used in the reduction to complete rings
(`HasFullyFaithfulDirectImages.of_completion_strictHenselization`). -/
@[paper Lan26m "def:ff-supported" "(FF)"]
def HasFullyFaithfulDirectImages (A : Type u) [CommRing A] : Prop :=
  ∀ ⦃T : BigFppfOver B S hS⦄ (_ : (toScheme B S hS).obj T ≅ Spec (.of A))
    ⦃Y : AlgebraicSpaces B S hS⦄ (g : Y ⟶ yonedaSpace B S hS T)
    (hT : IsNoetherianSpace (yonedaSpace B S hS T)) (hg : IsProperHom g)
    ⦃x : Pts (yonedaSpace B S hS T)⦄ (hx : IsClosedPt x),
    IsRegularSpace Y → IsStructureUnitIso g →
      (quotientPush g hT hg hx).Full ∧ (quotientPush g hT hg hx).Faithful

variable (B S hS) in
/-- **Definition 5.7** (`def:ff-supported`), property (EQ): the functor `Φ` over the closed point is
an equivalence for every proper morphism `g : Y ⟶ Spec A` from a regular algebraic space with
`𝒪 ≅ Rg_*𝒪_Y`.

Source statement: "Let $A$ be a Noetherian local ring with closed point $x$. Consider the proper
morphisms $g\colon Y \to \operatorname{Spec}(A)$ such that $Y$ is a regular Noetherian algebraic
space and $g$ satisfies $\mathcal{O}_{\operatorname{Spec}(A)} \cong \mathbf{R}g_\ast\mathcal{O}_Y$.
We say that $A$ has property $(\textrm{FF})$ (resp. property $(\textrm{EQ})$) if $\Phi^{\{x\}}_g$ is
fully faithful (resp. an equivalence) for every such $g$."

As for (FF), the property says something only if the site `B` contains `Spec A`. -/
@[paper Lan26m "def:ff-supported" "(EQ)"]
def HasEquivalenceDirectImages (A : Type u) [CommRing A] : Prop :=
  ∀ ⦃T : BigFppfOver B S hS⦄ (_ : (toScheme B S hS).obj T ≅ Spec (.of A))
    ⦃Y : AlgebraicSpaces B S hS⦄ (g : Y ⟶ yonedaSpace B S hS T)
    (hT : IsNoetherianSpace (yonedaSpace B S hS T)) (hg : IsProperHom g)
    ⦃x : Pts (yonedaSpace B S hS T)⦄ (hx : IsClosedPt x),
    IsRegularSpace Y → IsStructureUnitIso g → (quotientPush g hT hg hx).IsEquivalence

variable (B S hS) in
/-- `R` is Noetherian, and the completion of a strict henselization `A` of the completion of `R` has
property (FF).  This is the hypothesis at one point of
`full_and_faithful_quotientPush_of_afterCompletion` ([Lan26m, Theorem 5.10]).  Any two such
completions are isomorphic, and property (FF) depends only on the ring up to isomorphism
(`HasFullyFaithfulDirectImages.of_ringEquiv`), so it holds for all `A` if it holds for one.  If the
site contains the spectrum of `R`, it contains that of the completion of `A`, by
`AlgebraicGeometry.BigFppfSite.contains_spec_adicCompletion_of_isHenselization`. -/
def HasFullyFaithfulDirectImagesAfterCompletion (R : Type u) [CommRing R] [IsLocalRing R] :
    Prop :=
  ∃ (_ : IsNoetherianRing R) (K : Type u) (_ : Field K)
    (_ : Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) K)
    (_ : IsSepClosure (ResidueField (AdicCompletion (maximalIdeal R) R)) K)
    (A : Type u) (_ : CommRing A) (_ : IsLocalRing A)
    (_ : Algebra (AdicCompletion (maximalIdeal R) R) A)
    (_ : IsHenselization (AdicCompletion (maximalIdeal R) R) K A),
    HasFullyFaithfulDirectImages B S hS (AdicCompletion (maximalIdeal A) A)

/-- The completion of the étale local ring `𝒪_{X,x}` of an algebraic space `X` at a geometric point
`x` has property (FF).  This is the hypothesis at one point of
`full_and_faithful_quotientPush_of_etaleLocalRing` ([Lan26m, Theorem 11.8]).

The ring `𝒪_{X,x}` lies one universe above the schemes of the site, and property (FF) is stated for
rings in the universe of the schemes.  So the property is required of a copy `A` of the completion
in that universe.  For `X` Noetherian there is such an `A`, and the site contains its spectrum
(`exists_ringEquiv_adicCompletion_etaleLocalRing`), so the property is not empty of content.  It
holds for some `A` if and only if it holds for every `A` (`hasFullyFaithfulDirectImagesAt_iff`), and
it depends only on the point of `X` under `x` (`hasFullyFaithfulDirectImagesAt_iff_of_image_eq`). -/
def HasFullyFaithfulDirectImagesAt {X : AlgebraicSpaces B S hS} (x : GeometricPoint B S hS X.1) :
    Prop :=
  ∃ (A : Type u) (_ : CommRing A), HasFullyFaithfulDirectImages B S hS A ∧
    Nonempty (AdicCompletion (maximalIdeal (Space.etaleLocalRing B S hS X.1 x))
      (Space.etaleLocalRing B S hS X.1 x) ≃+* A)

end DCAG.DirectImageLocalization
