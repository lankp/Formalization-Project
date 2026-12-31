/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import SchemeTheory.AlgebraicCurves.SeparableClosedPoint
public import SchemeTheory.Divisors.RelativelyBig.Birational
import SchemeTheory.CohomologyOfSchemes.DegreeZero
import SchemeTheory.Divisors.DivisorSheaf.Multiples
import SchemeTheory.Divisors.RatCartier.LocalEquation
import SchemeTheory.Divisors.RelativelyBig.Basic
import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
import SchemeTheory.MoreOnMorphisms.OverAField
import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceProper
import SchemeTheory.LimitsOfSchemes.ProjectiveSpace
import SchemeTheory.Varieties.AmpleCurve.Basic
import SchemeTheory.Varieties.NormalizationBaseChangeBirational.Basic

/-!
# The zero divisor of the projective line is not relatively big

Let `k` be a field and $h \colon \mathbb{P}^1_k \to \operatorname{Spec}(k)$ the structure morphism.
The multiples of the zero divisor have one section on the fibre, so the zero divisor is not `h`-big.
It is relatively big for the identity of $\mathbb{P}^1_k$.

## Main results

* `DCAG.Examples.isRelativelyBig_id_zero` and
  `DCAG.Examples.not_isRelativelyBig_projectiveLine_zero`.

### Hypotheses shown to hold together

* [Lan26m, Definition 9.4 (2)]: divisors which are and which are not `h`-big.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.4 (2).
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage
  (isIso_appTop_structureMorphism_projectiveSpaceOverRing)

universe u

namespace DCAG.Examples

/-- The zero divisor of a normal Noetherian scheme is relatively big for the identity. -/
theorem isRelativelyBig_id_zero (W : Scheme.{u}) [IsNormal W] [IsNoetherian W] :
    IsRelativelyBig (𝟙 W) (0 : AlgebraicCycle W ℚ) := by
  have : Finite (irreducibleComponents W) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  have h0 : IsRatCartier (0 : AlgebraicCycle W ℚ) :=
    isRatCartier_iff_exists_isLocallyPrincipal.2
      ⟨1, 0, one_pos, by ext; simp, AlgebraicCycle.IsLocallyPrincipal.zero⟩
  exact (isBirational_of_iso (Iso.refl W)).isRelativelyBig h0

/-- Let `X` be a proper scheme over a field `k` with $H^0(X, \mathcal{O}_X) = k$ which is not
affine.  A module isomorphic to $\mathcal{O}_X$ is not big over `k`. -/
private theorem not_isBigOverField_of_iso_unit {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] [IsIso f.appTop] (hX : ¬ IsAffine X) {L : X.Modules}
    [DCAG.Ample.IsInvertibleModule X L] (e : L ≅ SheafOfModules.unit X.ringCatSheaf) :
    ¬ IsBigOverField f L := fun h ↦ by
  have := h.isFinite_of_finrank_eq_one (finrank_globalSections_of_iso_unit f e)
  exact hX (isAffine_of_isAffineHom f)

/-- The fibre of a proper scheme `X` over a field `k` over the point of `Spec k` is `X`. -/
private theorem isIso_fiberι_and_appTop {k : Type u} [Field k] {X : Scheme.{u}}
    (h : X ⟶ Spec (.of k)) [IsProper h] [IsIso h.appTop] (w : Spec (.of k)) :
    IsIso (h.fiberι w) ∧ IsProper (h.fiberToSpecResidueField w) ∧
      IsIso (h.fiberToSpecResidueField w).appTop := by
  have := isIso_fromSpecResidueField_of_field k w
  have hι := isIso_fiberι_of_isIso_fromSpecResidueField h w this
  have hF : h.fiberToSpecResidueField w =
      h.fiberι w ≫ h ≫ inv ((Spec (.of k)).fromSpecResidueField w) := by
    rw [← Category.assoc, IsIso.eq_comp_inv]
    exact (h.fiber_fac w).symm
  refine ⟨hι, by rw [hF]; infer_instance, ?_⟩
  rw [hF, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  have (Y Z : Scheme.{u}) (g : Y ⟶ Z) [IsIso g] : IsIso g.appTop :=
    inferInstanceAs (IsIso (g.app ⊤))
  infer_instance

/-- The zero divisor of the projective line over a field `k` is not relatively big for the structure
morphism to `Spec k`. -/
theorem not_isRelativelyBig_projectiveLine_zero (k : Type u) [Field k] :
    haveI := isNormal_projectiveSpaceOver_one k
    ¬ IsRelativelyBig (projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k)) 0 := by
  have := isNormal_projectiveSpaceOver_one k
  intro ⟨r, E, hr, hE, hl, _, n, hn, H⟩
  let P := projectiveSpaceOver 1 (Spec (.of k))
  let h : P ⟶ Spec (.of k) := P ↘ Spec (.of k)
  let w : Spec (.of k) := IsLocalRing.closedPoint k
  obtain rfl : E = 0 := by
    ext x
    have := congrArg (· x) hE
    simpa using this
  have : IsIso h.appTop := isIso_appTop_structureMorphism_projectiveSpaceOverRing 1 (.of k)
  obtain ⟨_, _, _⟩ := isIso_fiberι_and_appTop h w
  have := isCurve_projectiveSpaceOver_one k
  have hP : ¬ IsAffine P := not_isAffine_of_isCurve k h
  have hP' : ¬ IsAffine (h.fiber w) := fun _ ↦ hP (.of_isIso (inv (h.fiberι w)))
  obtain ⟨e⟩ := hl.nonempty_tensorPower_iso n
  obtain ⟨e'⟩ := nonempty_unit_iso_divisorSheaf_zero P
  let N : P.Modules := DCAG.SheafOfModules.TensorPower.tensorPower P.presheaf P.ringCatSheaf.2
    (divisorSheaf (0 : AlgebraicCycle P ℤ)) (n : ℕ)
  have : DCAG.Ample.IsInvertibleModule P N :=
    DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower P.presheaf P.ringCatSheaf.2 _ _
  have hw : w ∈ genericPoints (Spec (.of k)) := by
    rw [genericPoints_eq_singleton]
    exact Subsingleton.elim _ _
  have : IsIntegral P := isIntegral_projectiveSpace_one k
  have : Nonempty (h.fiber w) := (Scheme.homeoOfIso (asIso (h.fiberι w))).surjective.nonempty
  refine not_isBigOverField_of_iso_unit (k := (Spec (.of k)).residueField w)
    (L := (Scheme.Modules.pullback (h.fiberι w)).obj N)
    (h.fiberToSpecResidueField w) hP' ?_ (H w hw inferInstance)
  exact (Scheme.Modules.pullback (h.fiberι w)).mapIso (e ≪≫
    eqToIso (congrArg divisorSheaf (nsmul_zero n)) ≪≫ e'.symm) ≪≫
    Scheme.Modules.pullbackUnitIso (h.fiberι w)

end DCAG.Examples
