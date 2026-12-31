/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Topology.Sheaves.Flasque
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.IsIsoLocalCriterion
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.SheavesOfModules.PicardGroup.Pullback
public import Preliminaries.SheavesOfModules.SectionOfTop
public import SchemeTheory.Divisors.DivisorSheaf.Operations
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.TensorPowerGenerator

/-!
# Multiples of Cartier divisors

Let `W` be a normal locally Noetherian scheme.  Sums, negatives and multiples of locally principal
Weil divisors are locally principal, the sheaf of the zero divisor is $\mathcal{O}_W$, and
$\mathcal{O}_W(kD)$ is the `k`-th tensor power of $\mathcal{O}_W(D)$ for a locally principal
divisor `D`.

## Main results

* `AlgebraicGeometry.AlgebraicCycle.IsLocallyPrincipal.add`,
  `AlgebraicGeometry.AlgebraicCycle.IsLocallyPrincipal.neg`,
  `AlgebraicGeometry.AlgebraicCycle.IsLocallyPrincipal.nsmul`: sums, negatives and multiples.
* `AlgebraicGeometry.nonempty_unit_iso_divisorSheaf_zero`: $\mathcal{O}_W \cong \mathcal{O}_W(0)$.
* `AlgebraicGeometry.AlgebraicCycle.IsLocallyPrincipal.nonempty_tensorPower_iso`: tensor powers.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definitions 9.2
  and 10.5.

## Tags

Weil divisor, Cartier divisor, invertible sheaf, tensor power
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

variable {W : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W] {D E : AlgebraicCycle W ℤ}

/-- The constant function `1` is an equation of the zero divisor. -/
theorem isLocalEquation_zero_one :
    IsLocalEquation (0 : AlgebraicCycle W ℤ).toRat 1 ⊤ (1 : W.GenericFunctions) :=
  ⟨Scheme.isUnit_iff_forall_ne_zero.1 isUnit_one, fun x _ ↦ by rw [Scheme.orderAt_one]; simp⟩

namespace AlgebraicCycle.IsLocallyPrincipal

/-- A locally principal divisor is a Weil divisor. -/
theorem isWeilDivisor (hD : D.IsLocallyPrincipal) : D.IsWeilDivisor := fun x hx ↦
  IsRatCartier.isWeilDivisor (D := D.toRat) ⟨1, one_pos, hD⟩ (by simpa using hx)

theorem add (hD : D.IsLocallyPrincipal) (hE : E.IsLocallyPrincipal) :
    (D + E).IsLocallyPrincipal := fun x ↦ by
  obtain ⟨U, ψ, hU, h⟩ := hD x
  obtain ⟨V, φ, hV, h'⟩ := hE x
  have e : (D + E).toRat = D.toRat + E.toRat := by
    ext x
    simp
  exact ⟨U ⊓ V, ψ * φ, ⟨hU, hV⟩, e ▸ h.mul h'⟩

theorem zero : (0 : AlgebraicCycle W ℤ).IsLocallyPrincipal :=
  fun _ ↦ ⟨⊤, 1, trivial, isLocalEquation_zero_one⟩

theorem neg (hD : D.IsLocallyPrincipal) : (-D).IsLocallyPrincipal := fun x ↦ by
  obtain ⟨U, ψ, hU, h⟩ := hD x
  obtain ⟨u, rfl⟩ := Scheme.isUnit_iff_forall_ne_zero.2 h.ne_zero
  refine ⟨U, ↑u⁻¹, hU, Scheme.isUnit_iff_forall_ne_zero.1 u⁻¹.isUnit, fun y hy ↦ ?_⟩
  rw [Scheme.orderAt_units_inv, Int.cast_neg, ← h.mul_apply_eq y hy]
  simp

theorem nsmul (hD : D.IsLocallyPrincipal) : ∀ k : ℕ, (k • D).IsLocallyPrincipal
  | 0 => zero_nsmul D ▸ zero
  | k + 1 => succ_nsmul D k ▸ (nsmul hD k).add hD

/-- The sheaf of a locally principal divisor is an invertible module. -/
theorem isInvertible_divisorSheaf (hD : D.IsLocallyPrincipal) :
    DCAG.SheafOfModules.IsInvertible W.presheaf W.ringCatSheaf.2 (divisorSheaf D) :=
  (isInvertibleModule_divisorSheaf_iff hD.isWeilDivisor).2 hD

end AlgebraicCycle.IsLocallyPrincipal

variable (W) in
/-- The sheaf of the zero divisor is the structure sheaf. -/
theorem nonempty_unit_iso_divisorSheaf_zero :
    Nonempty (SheafOfModules.unit W.ringCatSheaf ≅ divisorSheaf (0 : AlgebraicCycle W ℤ)) := by
  let M : W.Modules := divisorSheaf (0 : AlgebraicCycle W ℤ)
  obtain ⟨e, -, he⟩ := isLocalEquation_zero_one.exists_bijective_smul (W := W)
  let g : SheafOfModules.unit W.ringCatSheaf ⟶ M :=
    M.unitHomEquiv.symm (DCAG.PresheafOfModules.sectionOfTop M.val e)
  have hg (V : W.Opens) (r : Γ(W, V)) :
      g.val.app (op V) r = r • M.presheaf.map (homOfLE le_top).op e := by
    let r' : W.ringCatSheaf.obj.obj (op V) := r
    let u : (SheafOfModules.unit W.ringCatSheaf).val.obj (op V) :=
      DCAG.SheafOfModules.unitOne (op V)
    have h2 : r' • u = r := mul_one r
    have h3 : g.val.app (op V) u = M.presheaf.map (homOfLE le_top).op e :=
      DCAG.SheafOfModules.unitHomEquiv_symm_app_unitOne
        (DCAG.PresheafOfModules.sectionOfTop M.val e) (op V)
    exact (congrArg (g.val.app (op V)) h2).symm.trans
      ((map_smul (g.val.app (op V)).hom r' u).trans (congrArg (r' • ·) h3))
  have : IsIso g := SheafOfModules.isIso_of_bijective_app_of_iSup_eq_top
    (fun _ : Unit ↦ (⊤ : W.Opens)) (by simp) g fun _ V hV ↦ (funext (hg V) : _ = _) ▸ he V hV
  exact ⟨asIso g⟩

/-- The `k`-th tensor power of the sheaf of a locally principal divisor `D` is
$\mathcal{O}_W(kD)$. -/
theorem AlgebraicCycle.IsLocallyPrincipal.nonempty_tensorPower_iso (hD : D.IsLocallyPrincipal)
    [DCAG.SheafOfModules.IsInvertible W.presheaf W.ringCatSheaf.2 (divisorSheaf D)] (k : ℕ) :
    Nonempty (DCAG.SheafOfModules.TensorPower.tensorPower W.presheaf W.ringCatSheaf.2
      (divisorSheaf D) (k : ℤ) ≅ divisorSheaf (k • D)) := by
  induction k with
  | zero =>
    obtain ⟨e⟩ := nonempty_unit_iso_divisorSheaf_zero W
    exact ⟨e ≪≫ eqToIso (congrArg divisorSheaf (zero_nsmul D).symm)⟩
  | succ k ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := nonempty_tensor_divisorSheaf_iso (hD.nsmul k) hD
    let T := DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} W.sheaf
    exact ⟨(DCAG.SheafOfModules.TensorPower.tensorPowerSuccIso W.presheaf W.ringCatSheaf.2
      (divisorSheaf D) (k : ℤ)).symm ≪≫ (T.mapIso e).app (divisorSheaf D) ≪≫ e' ≪≫
        eqToIso (congrArg divisorSheaf (succ_nsmul D k).symm)⟩

end AlgebraicGeometry
