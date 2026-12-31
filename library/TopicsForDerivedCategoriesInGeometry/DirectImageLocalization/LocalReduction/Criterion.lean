/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RegularLocalRings
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Defs
public import Preliminaries.Categories.ObjectProperty.RetractDense.Defs
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.LocalReduction.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleLocalRing.Regular
import Preliminaries.Tags.Attribute
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.DenseImage
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.LocalReduction.Basic
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.LocalReduction.EtaleChart
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.PointwiseCriterion
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.SplitUnit
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.StructureUnitPermanence

/-!
# The derived direct image as a localization, from complete local rings

Let `f : Y ⟶ X` be a proper morphism from a regular algebraic space to a Noetherian one with
`𝒪_X ≅ Rf_*𝒪_Y`, and `Z` a closed subset of `|X|`.  If at each point of `Z` at which `X` is not
regular the completion of the étale local ring has property (FF), then the functor `Φ^Z_f` is fully
faithful with dense image, and it is an equivalence if the fibres over the points of `Z` have index
`1`.  The source need not be regular if it has a proper morphism `h` from a regular algebraic space
with `𝒪 ≅ Rh_*𝒪`.

## Main results

In the namespace `DCAG.DirectImageLocalization`:

* `full_and_faithful_quotientPush_of_afterCompletion`: Theorem 5.10, with a local ring of an étale
  neighbourhood.
* `full_and_faithful_quotientPush_of_etaleLocalRing`: Theorem 11.8, with the étale local ring.
* `full_and_faithful_quotientPush_of_etaleLocalRing_of_comp`: Theorem 11.14 (1), for sources which
  are not regular.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Theorems 5.10, 11.8 and
  11.14.

## Tags

derived direct image, Verdier quotient, fully faithful, étale local ring, completion
-/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry (yonedaSpace)
open AlgebraicGeometry AlgebraicGeometry.Space IsLocalRing AlgebraicGeometry.BigFppfOver

universe u

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform
open DCAG.IntegralTransform.Elliptic

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y Y' : AlgebraicSpaces B S hS} {f : Y ⟶ X} {Z : Set (Pts X)}

local notation3 "𝒪[" U ", " u "]" => ((toScheme _ _ _).obj U).presheaf.stalk u

/-- **Theorem 5.10** (`thm:global-from-complete`): let `f : Y ⟶ X` be a proper morphism from a
regular algebraic space to a Noetherian one with `𝒪_X ≅ Rf_*𝒪_Y`.  If each point of the closed
subset `Z` at which `X` is not regular has an étale neighbourhood whose local ring has property (FF)
after completion, strict henselization and completion, then `Φ^Z_f` is fully faithful with dense
image, and it is an equivalence if the fibres over the points of `Z` have index `1`.

Source statement: "Let $X$ be a Noetherian algebraic space and $T \subseteq |X|$ be a closed subset.
Consider a proper morphism $f\colon Y \to X$ such that $Y$ is a regular Noetherian algebraic space
and $f$ satisfies $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$. Suppose that, for every
$x \in T$ at which $X$ is not regular, there exist a scheme $U$, an étale morphism
$b\colon U \to X$, and a point $u \in U$ with $|b|(u) = x$ such that the ring
$\widehat{(\widehat{\mathcal{O}_{U,u}})^{\textrm{sh}}}$ has property $(\textrm{FF})$. Then
$\Phi^T_f$ is fully faithful with dense image. Moreover, if
$d(Y \times_X \operatorname{Spec}(\kappa(x))) = 1$ for every point $x \in T$, then $\Phi^T_f$ is an
equivalence."

The space `Y` is Noetherian because `f` is proper.  The scheme `U` runs over the schemes of the
site; this loses nothing, as `U` can be replaced by an affine neighbourhood of `u`, which is
isomorphic to an object of the site.  The hypothesis
`DCAG.DirectImageLocalization.HasFullyFaithfulDirectImagesAfterCompletion` asks for property
(FF) for one strict henselization, which is weaker than asking for all.  The site contains the
spectrum of the completed ring, by
`AlgebraicGeometry.BigFppfSite.contains_spec_adicCompletion_of_isHenselization`. -/
@[paper Lan26m "thm:global-from-complete"]
theorem full_and_faithful_quotientPush_of_afterCompletion (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (hY : IsRegularSpace Y) (h : IsStructureUnitIso f) (hZ : IsClosed Z)
    (H : ∀ z ∈ Z, ¬ IsRegularAt B S hS X.1 z →
      ∃ (U : BigFppfOver B S hS) (b : yonedaSpace B S hS U ⟶ X)
        (_ : Space.IsEtale B S hS b.hom) (t : (toScheme B S hS).obj U),
        ptsMap b ((pointsEquivScheme B S hS U).symm t) = z ∧
          HasFullyFaithfulDirectImagesAfterCompletion B S hS 𝒪[U, t]) :
    ((quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful ∧
      (quotientPush f hX hf hZ).HasRetractDenseImage) ∧
      ((∀ z ∈ Z, HasFibreIndexOne f z) → (quotientPush f hX hf hZ).IsEquivalence) := by
  refine full_and_faithful_quotientPush_of_forall_isEtale_stalk hX hf h hZ
    fun W a _ ha w hw hr hW ↦ ?_
  obtain ⟨U, b, hb, t, ht, Ht⟩ := H _ hw ((isRegularAt_iff_isRegularLocalRing_stalk ha w).not.2 hr)
  exact (Ht.stalk_of_isEtale hX hb _ ha _ ht).full_and_faithful_quotientPush_stalkHom_comp
    hf hY h ha hW _ _

/-- If the completion of the étale local ring at a geometric point has property (FF), then the point
under it has an étale neighbourhood as in Theorem 5.10. -/
theorem HasFullyFaithfulDirectImagesAt.exists_isEtale (hX : IsNoetherianSpace X)
    {x : GeometricPoint B S hS X.1} (H : HasFullyFaithfulDirectImagesAt x) :
    ∃ (U : BigFppfOver B S hS) (b : yonedaSpace B S hS U ⟶ X)
      (_ : Space.IsEtale B S hS b.hom) (t : (toScheme B S hS).obj U),
      ptsMap b ((pointsEquivScheme B S hS U).symm t) = x.image ∧
        HasFullyFaithfulDirectImagesAfterCompletion B S hS 𝒪[U, t] := by
  obtain ⟨U, b, -, hb, w, hw⟩ := exists_affine_etale_chart_at_point B S hS X.1 X.2 x.image
  let a : yonedaSpace B S hS U ⟶ X := ObjectProperty.homMk b
  have ha : Space.IsEtale B S hS a.hom := (isEtale_iff_presheaf_of_yoneda B S hS _).2 hb
  have hu : ptsMap a ((pointsEquivScheme B S hS U).symm (pointsEquivScheme B S hS U w)) = x.image :=
    (congrArg _ (Equiv.symm_apply_apply _ _)).trans hw
  exact ⟨U, a, ha, _, hu, (hasFullyFaithfulDirectImagesAt_iff_afterCompletion hX ha hu).1 H⟩

/-- **Theorem 11.8** (`thm:spaces-main`): let `f : Y ⟶ X` be a proper morphism from a regular
algebraic space to a Noetherian one with `𝒪_X ≅ Rf_*𝒪_Y`.  If at each point of the closed subset `Z`
at which `X` is not regular the completion of the étale local ring has property (FF), then `Φ^Z_f`
is fully faithful with dense image, and it is an equivalence if the fibres over the points of `Z`
have index `1`.

Source statement: "Let $X$ be a Noetherian algebraic space. Consider a proper morphism
$f\colon Y \to X$ with $Y$ a regular Noetherian algebraic space and
$\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$. Suppose that $Z \subseteq |X|$ is a closed
subset. Assume further that, for every point $x \in Z$ at which $X$ is not regular,
$\widehat{\mathcal{O}_{X,\overline{x}}}$ has property $(\textrm{FF})$ for some, equivalently every,
geometric point $\overline{x}$ lying over $x$. Then $\Phi^Z_f$ is fully faithful with dense image.
Moreover, if $d(Y \times_X \operatorname{Spec}(\kappa(x))) = 1$ for every $x \in Z$ (e.g. if every
$x \in Z$ satisfies one of the conditions of [Proposition A.11]), then $\Phi^Z_f$ is an
equivalence."

The property is asked for some geometric point over `x`; that it then holds for every one is
`DCAG.DirectImageLocalization.hasFullyFaithfulDirectImagesAt_iff_of_image_eq`.  The examples
for the index are `DCAG.DirectImageLocalization.hasFibreIndexOne_of_isAlgClosed`,
`DCAG.DirectImageLocalization.hasFibreIndexOne_of_dimension_le_two` and
`DCAG.DirectImageLocalization.hasFibreIndexOne_of_isRegularAt`. -/
@[paper Lan26m "thm:spaces-main"]
theorem full_and_faithful_quotientPush_of_etaleLocalRing (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (hY : IsRegularSpace Y) (h : IsStructureUnitIso f) (hZ : IsClosed Z)
    (H : ∀ z ∈ Z, ¬ IsRegularAt B S hS X.1 z →
      ∃ x : GeometricPoint B S hS X.1, x.image = z ∧ HasFullyFaithfulDirectImagesAt x) :
    ((quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful ∧
      (quotientPush f hX hf hZ).HasRetractDenseImage) ∧
      ((∀ z ∈ Z, HasFibreIndexOne f z) → (quotientPush f hX hf hZ).IsEquivalence) :=
  full_and_faithful_quotientPush_of_afterCompletion hX hf hY h hZ fun z hz hr ↦
    have ⟨_, hx, Hx⟩ := H z hz hr
    hx ▸ Hx.exists_isEtale hX

/-- **Theorem 11.14 (1)** (`thm:spaces-singular-ff`): let `f : Y ⟶ X` be a proper morphism of
Noetherian algebraic spaces with `𝒪_X ≅ Rf_*𝒪_Y`, and `g : Y' ⟶ Y` a proper morphism from a regular
algebraic space with `𝒪_Y ≅ Rg_*𝒪_{Y'}`.  Suppose that at each point of `Z` at which `X` is not
regular the completed étale local ring has property (FF).  Then `Φ^Z_f` is fully faithful with dense
image, and an equivalence if the fibres of `f` over the points of `Z` have index `1`, as in
`full_and_faithful_quotientPush_of_etaleLocalRing` for regular `Y`.

Source statement: "Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces with
$\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$. Suppose that there exist a regular Noetherian
algebraic space $Y^\prime$ and a proper morphism $h\colon Y^\prime \to Y$ with
$\mathcal{O}_Y \cong \mathbf{R}h_\ast\mathcal{O}_{Y^\prime}$ (e.g. if $Y$ is regular or a scheme
covered by open subschemes of klt type [...]). Consider a closed subset $Z \subseteq |X|$. [...]
Suppose that, for every point $x \in Z$ at which $X$ is not regular,
$\widehat{\mathcal{O}_{X,\overline{x}}}$ has property $(\textrm{FF})$ for some, equivalently every,
geometric point $\overline{x}$ lying over $x$. Then $\Phi^Z_f$ is fully faithful with dense image.
Moreover, if $d(Y \times_X \operatorname{Spec}(\kappa(x))) = 1$ for every $x \in Z$, then $\Phi^Z_f$
is an equivalence."

This is part (1) of the theorem.  If `Y` is regular, take the identity for `g`
(`DCAG.DirectImageLocalization.isStructureUnitIso_of_isomorphism`). -/
@[paper Lan26m "thm:spaces-singular-ff"]
theorem full_and_faithful_quotientPush_of_etaleLocalRing_of_comp (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (h : IsStructureUnitIso f) {g : Y' ⟶ Y} (hg : IsProperHom g)
    (hY' : IsRegularSpace Y') (hg' : IsStructureUnitIso g) (hZ : IsClosed Z)
    (H : ∀ z ∈ Z, ¬ IsRegularAt B S hS X.1 z →
      ∃ x : GeometricPoint B S hS X.1, x.image = z ∧ HasFullyFaithfulDirectImagesAt x) :
    ((quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful ∧
      (quotientPush f hX hf hZ).HasRetractDenseImage) ∧
      ((∀ z ∈ Z, HasFibreIndexOne f z) → (quotientPush f hX hf hZ).IsEquivalence) := by
  obtain ⟨⟨_, -, hd⟩, -⟩ := full_and_faithful_quotientPush_of_etaleLocalRing hX
    (isProperHom_comp hg hf) hY' ((hg'.comp_iff f).2 h) hZ H
  have : IsIso (structureUnit g) := hg'
  obtain ⟨h₁, h₂⟩ := full_and_faithful_quotientPush_of_comp hX hg hf hZ inferInstance
  exact ⟨⟨h₁, h₂, hasRetractDenseImage_quotientPush_of_comp hX hg hf hZ hd⟩,
    isEquivalence_quotientPush_of_forall_hasFibreIndexOne hX hf hZ⟩

end DCAG.DirectImageLocalization
