/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleLocalRing.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.OverRat.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.SteinFactorization.ConnectedFibres
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexCoverCriterion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.MoreOnAlgebra.Excellent.Basic
public import SchemeTheory.PropertiesOfSchemes.ExcellentOverRat.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleLocalRing.Completion
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.OverRat.Basic
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DualizingComplexCompleteLocalRing
import Preliminaries.Tags.Attribute
import SchemeTheory.MorphismsOfSchemes.Properties.Excellent

/-!
# Completed étale local rings of algebraic spaces over the rational numbers

The completion of the étale local ring of a Noetherian algebraic space over `ℚ` at a geometric point
is an excellent `ℚ`-algebra, and its spectrum has a dualizing complex.

## Main results

* `DCAG.AlgebraicSpace.isExcellent_adicCompletion_etaleLocalRing_of_isOverRat`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Reminder 11.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07QW and 0BFR.

## Tags

excellent ring, dualizing complex, étale local ring, completion, algebraic space
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver
open IsLocalRing DCAG.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- A complete Noetherian local `ℚ`-algebra is excellent, and its spectrum is an excellent scheme
over `ℚ` with a dualizing complex. -/
private theorem isExcellent_and_exists_isDualizingComplex_of_isAdicComplete {A : Type u}
    [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    (q : ℚ →+* A) :
    IsExcellent A ∧ Nonempty (ℚ →+* A) ∧ IsExcellentOverRat (Spec (.of A)) ∧
      ∃ (_ : IsNoetherianRing A) (ω : quasiCoherentDerivedCategory (Spec (.of A))),
        IsDualizingComplex ω.obj :=
  have hA := (isExcellent_of_standard_classes_and_finiteType.{u, u}).2.1 A
  ⟨hA, ⟨q⟩, ⟨isExcellentScheme_spec A hA,
    ⟨Spec.map (CommRingCat.ofHom (q.comp ULift.ringEquiv.toRingHom))⟩⟩, inferInstance,
      exists_isDualizingComplex_spec_of_isAdicComplete A⟩

/-- **Reminder 11.1** (`remind:spaces-local`), spaces over `ℚ`: let `X` be a Noetherian algebraic
space over `ℚ` and `x` a geometric point of `X`.  The completion of the étale local ring of `X` at
`x` is an excellent `ℚ`-algebra with a dualizing complex.

Source statement: "If $X$ is over $\mathbb{Q}$, then $\widehat{\mathcal{O}_{X,\overline{x}}}$ is an
excellent $\mathbb{Q}$-algebra with a dualizing complex […]. Thus, if
$\widehat{\mathcal{O}_{X,\overline{x}}}$ is normal, then [Definition 9.9] applies to its spectrum."

The conclusions are stated for the ring and for its spectrum; those for the spectrum are the
assumptions of Definition 9.9 on a normal Noetherian scheme.  The two theorems used are
`isExcellent_of_standard_classes_and_finiteType` ([Stacks, Tag 07QW]) and
`Dualizing.exists_isDualizingComplex_of_isPrecomplete_maximalIdeal` ([Stacks, Tag 0BFR]). -/
@[paper Lan26m "remind:spaces-local" "(over the rational numbers)"]
theorem isExcellent_adicCompletion_etaleLocalRing_of_isOverRat (hX : IsNoetherianSpace X)
    (hQ : IsOverRat X) (x : GeometricPoint B S hS X.1) :
    letI A := AdicCompletion (maximalIdeal (Space.etaleLocalRing B S hS X.1 x))
      (Space.etaleLocalRing B S hS X.1 x)
    IsExcellent A ∧ Nonempty (ℚ →+* A) ∧ IsExcellentOverRat (Spec (.of A)) ∧
      ∃ (_ : IsNoetherianRing A) (ω : quasiCoherentDerivedCategory (Spec (.of A))),
        IsDualizingComplex ω.obj := by
  obtain ⟨U, b, -, hb, w, hw⟩ := exists_affine_etale_chart_at_point B S hS X.1 X.2 x.image
  let a : yonedaSpace B S hS U ⟶ X := ObjectProperty.homMk b
  have ha : Space.IsEtale B S hS a.hom := (isEtale_iff_presheaf_of_yoneda B S hS _).2 hb
  let u := pointsEquivScheme B S hS U w
  have hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image :=
    (congrArg _ (Equiv.symm_apply_apply _ _)).trans hw
  obtain ⟨φ, _, -, -, _, _, -⟩ :=
    isNoetherianRing_and_isAdicComplete_adicCompletion_etaleLocalRing ha x hu hX
      (SeparableClosure (ResidueField (((toScheme B S hS).obj U).presheaf.stalk u)))
  obtain ⟨ψ⟩ := nonempty_ringHom_rat fun n hn ↦ hQ.isUnit_natCast a (n := n) hn
  let q := (algebraMap (Space.etaleLocalRing B S hS X.1 x) (AdicCompletion (maximalIdeal
    ↑(Space.etaleLocalRing B S hS X.1 x)) ↑(Space.etaleLocalRing B S hS X.1 x))).comp (φ.comp
      ((((toScheme B S hS).obj U).presheaf.germ ⊤ u trivial).hom.comp ψ))
  exact isExcellent_and_exists_isDualizingComplex_of_isAdicComplete q

end DCAG.AlgebraicSpace
