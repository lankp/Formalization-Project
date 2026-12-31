/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.QuasiCompactMonomorphicFieldRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocalRingDimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Residual

/-!
# Points under morphisms and their representatives

The map on points of a morphism of algebraic spaces, on composites and on representatives, and the
monomorphism from the spectrum of the residue field of a point.

## Main definitions

* `Openness.residueRepresentative`: the residue field morphism `t_p : Spec κ(p) ⟶ X` of a point `p`
  of a quasi-separated algebraic space (Stacks 0EMV): a representative of `p` whose morphism `Spec
  κ(p) ⟶ X` is a quasi-compact monomorphism.

## Main results

* `BaseChange.ptsMap_comp_apply`: `|g ∘ f| = |g| ∘ |f|` (AxiomMath's `pointsMap_comp`).
* `BaseChange.ptsMap_hom_eq`: a representative `x : Spec(k) ⟶ X` sends every point of `Spec(k)` to
  `[x]` (Stacks 03BT): a field-valued point `y : Spec(ℓ) ⟶ Spec(k)` composed with `x` is dominated
  by `x` through `y`, so it has the same class.
* `AlgebraicSpace.Representative.exists_represents`: every point of `|X|` has a representative `Spec
  k ⟶ X` (`|X|` is a quotient of the representatives).
* `Openness.point_ofHom_comp`: the composite of a representative `z : Spec k ⟶ T` with `t : T ⟶ S'`
  represents `t([z])` (GL26 Lemma 2.8, `lem:factor_residual_gerbes`).
* `AlgebraicSpace.ptsMap_symm_eq_of_chartPoint`: a chart point over `x` is a point of the
  represented algebraic space with image `x`.
* `Openness.residueRepresentative_represents`: `t_p` represents `p`.

## References

* [GL26] Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*
* [Stacks Project](https://stacks.math.columbia.edu)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace DCAG.BaseChange

open Opposite DCAG.AlgebraicSpace

/-- `|g ∘ f| = |g| ∘ |f|` (AxiomMath's `pointsMap_comp`). -/
theorem ptsMap_comp_apply {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) (q : Pts X) :
    ptsMap (f ≫ g) q = ptsMap g (ptsMap f q) :=
  congrFun (pointsMap_comp B S hS X.1 f.hom g.hom) q

/-- **A representative `x : Spec(k) ⟶ X` sends every point of `Spec(k)` to `[x]`** (Stacks 03BT):
a field-valued point `y : Spec(ℓ) ⟶ Spec(k)` composed with `x` is dominated by `x` through `y`,
so it has the same class. -/
theorem ptsMap_hom_eq {X : AlgebraicSpaces B S hS} (x : Representative X) (q : Pts x.space) :
    ptsMap x.hom q = x.point := by
  obtain ⟨y, rfl⟩ := Quot.exists_rep q
  refine Quot.sound ⟨_, FieldValuedPoint.dominates_refl B S hS X.1 _, ⟨y.value, ?_⟩⟩
  exact (yonedaEquiv_symm_app_apply x.value _ y.value).symm

end DCAG.BaseChange

namespace DCAG.AlgebraicSpace

/-- Every point of `|X|` has a representative `Spec k ⟶ X` (`|X|` is a quotient of the
representatives). -/
theorem Representative.exists_represents {X : AlgebraicSpaces B S hS} (p : Pts X) :
    ∃ x : Representative X, x.Represents p :=
  Quot.exists_rep p

end DCAG.AlgebraicSpace

namespace DCAG.Openness

open DCAG.AlgebraicSpace

/-- The composite of a representative `z : Spec k ⟶ T` with `t : T ⟶ S'` represents `t([z])`
(GL26 Lemma 2.8, `lem:factor_residual_gerbes`). -/
theorem point_ofHom_comp {T S' : AlgebraicSpaces B S hS} (z : Representative T) (t : T ⟶ S') :
    (AlgebraicSpace.ofHom (z.hom ≫ t)).point = ptsMap t z.point := by
  have h := AlgebraicSpace.ptsMap_tautological (z.hom ≫ t)
  have h' : ptsMap (z.hom ≫ t) (AlgebraicSpace.tautological hS z.contained z.toBase).point =
      ptsMap t (ptsMap z.hom (AlgebraicSpace.tautological hS z.contained z.toBase).point) := by
    simp only [ptsMap, ObjectProperty.FullSubcategory.comp_hom, pointsMap_comp,
      Function.comp_apply]
  have h₂ : ptsMap z.hom (AlgebraicSpace.tautological hS z.contained z.toBase).point = z.point :=
    (AlgebraicSpace.ptsMap_tautological z.hom).trans
      (congrArg (fun r : Representative T ↦ r.point) (AlgebraicSpace.ofHom_hom z))
  exact h.symm.trans (h'.trans (congrArg (ptsMap t) h₂))

end DCAG.Openness

namespace DCAG.AlgebraicSpace

/-- A chart point over `x` is a point of the represented algebraic space with image `x`. -/
theorem ptsMap_symm_eq_of_chartPoint {X : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS}
    {a : yonedaSpace B S hS U ⟶ X} {u : (BigFppfOver.toScheme B S hS).obj U} {x : Pts X}
    (hu : ChartPoint B S hS U a.hom u x) :
    ptsMap a ((pointsEquivScheme B S hS U).symm u) = x := by
  obtain ⟨p, rfl, hp⟩ := hu
  exact (congrArg (ptsMap a) ((pointsEquivScheme B S hS U).symm_apply_apply _)).trans hp

end DCAG.AlgebraicSpace

namespace DCAG.Openness

open DCAG.AlgebraicSpace

/-- **The residue field morphism** `t_p : Spec κ(p) ⟶ X` of a point `p` of a quasi-separated
algebraic space (Stacks 0EMV): a representative of `p` whose morphism `Spec κ(p) ⟶ X` is a
quasi-compact monomorphism.  It exists because quasi-separated algebraic spaces are decent
(AxiomMath's `isDecentSpace_of_isAbsolutelyQuasiSeparated`, Stacks 03JX, condition (4) of 03JV);
it is unique up to unique isomorphism (Stacks 0EMV), which is not used here. -/
def residueRepresentative {X : AlgebraicSpaces B S hS}
    (hX : IsQuasiSeparatedSpace X) (p : Pts X) : Representative X :=
  (isDecentSpace_of_isAbsolutelyQuasiSeparated B S hS X.1 X.2 hX p).choose

/-- `t_p` represents `p`. -/
theorem residueRepresentative_represents
    {X : AlgebraicSpaces B S hS} (hX : IsQuasiSeparatedSpace X) (p : Pts X) :
    (residueRepresentative hX p).Represents p :=
  (isDecentSpace_of_isAbsolutelyQuasiSeparated B S hS X.1 X.2 hX p).choose_spec.1

end DCAG.Openness
