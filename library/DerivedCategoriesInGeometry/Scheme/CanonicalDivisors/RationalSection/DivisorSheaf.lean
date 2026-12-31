/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Divisor
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.PicardGroup.Pullback
public import SchemeTheory.Divisors.DivisorSheaf.Operations
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.TensorPowerGenerator
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Basic
import Preliminaries.DerivedCategories.SingleHomology
import SchemeTheory.Divisors.DivisorSheaf.RationalSection
import SchemeTheory.Divisors.ModuleOrder.Basic

/-!
# The canonical sheaf is the sheaf of the canonical divisor

Let `K` be a dualizing complex on a normal locally Noetherian scheme that is a shifted invertible
sheaf, $K \cong L[a]$.  If $K_W$ is the canonical divisor defined by a rational section of `K`, then
$L \cong \mathcal{O}_W(K_W)$.

## Main results

* `AlgebraicGeometry.RationalSection.nonempty_iso_divisorSheaf_divisor`.

## References

* [GW20] U. Görtz, T. Wedhorn, *Algebraic Geometry I: Schemes*, 2nd ed., Chapter 11.
* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9.
-/

public section

open CategoryTheory CategoryTheory.Limits Order
open DCAG.Duality DCAG.ModuleSkyscraper
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

universe w u

namespace AlgebraicGeometry

/-- A nonzero cohomology object of $L[a]$ is isomorphic to `L`. -/
private theorem nonempty_homology_iso_of_not_isZero {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {K : DerivedCategory C} {L : C} {a k : ℤ}
    (e : K ≅ ((DerivedCategory.singleFunctor C 0).obj L)⟦a⟧)
    (hk : ¬IsZero ((DerivedCategory.homologyFunctor C k).obj K)) :
    Nonempty ((DerivedCategory.homologyFunctor C k).obj K ≅ L) := by
  let e' : K ≅ (DerivedCategory.singleFunctor C (-a)).obj L :=
    e ≪≫ ((DerivedCategory.singleFunctors C).shiftIso a (-a) 0 (add_neg_cancel a)).app L
  obtain rfl | h := eq_or_ne (-a) k
  · exact ⟨(DerivedCategory.homologyFunctor C _).mapIso e' ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso C _).app L⟩
  · exact absurd ((DerivedCategory.isZero_homology_singleFunctor_obj_of_ne L h).of_iso
      ((DerivedCategory.homologyFunctor C k).mapIso e')) hk

variable {W : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W]
  [HasDerivedCategory.{w} W.Modules] {K : DerivedCategory W.Modules}

/-- Let `K` be a dualizing complex with $K \cong L[a]$ for an invertible sheaf `L`, and `s` a
rational section of `K` with divisor $K_W$.  Then $L \cong \mathcal{O}_W(K_W)$. -/
theorem RationalSection.nonempty_iso_divisorSheaf_divisor (hK : IsDualizingComplex K)
    (s : RationalSection K) {L : W.Modules} (hL : DCAG.Ample.IsInvertibleModule W L) {a : ℤ}
    (e : K ≅ ((DerivedCategory.singleFunctor W.Modules 0).obj L)⟦a⟧) :
    Nonempty (L ≅ divisorSheaf (s.divisor hK)) := by
  have h0 (η : genericPoints W) : ¬IsZero (cohomologySheaf K (s.degree η)) := fun h ↦ by
    have := ModuleCat.subsingleton_of_isZero ((modulesStalkFunctor W η.1).map_isZero h)
    exact s.ne_zero η (Subsingleton.elim _ _)
  let φ (η : genericPoints W) := (nonempty_homology_iso_of_not_isZero e (h0 η)).some
  refine nonempty_iso_divisorSheaf_of_isOrderAt hL
    (σ := fun η ↦ (modulesStalkFunctor W η.1).map (φ η).hom (s.val η)) (fun η h ↦ s.ne_zero η <|
      LinearEquiv.map_eq_zero_iff ((modulesStalkFunctor W η.1).mapIso (φ η)).toLinearEquiv |>.1 h)
    (s.isWeilDivisor_divisor hK) fun x hx ↦ (s.isOrderAt_divisor hK hx).map _

end AlgebraicGeometry
