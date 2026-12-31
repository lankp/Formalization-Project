/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Dominant
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.Tactic
public import Preliminaries.Topology.Dimension.Codimension
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition
public import SchemeTheory.ChowHomologyAndChernClasses.CohenMacaulay
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.Divisors.GenericFunctions.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineAmbientMinimalPrimes.Basic
public import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.LocalSubring
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import SchemeTheory.MorphismsOfSchemes.RecoveryCatenary.Local
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective
public import SchemeTheory.PropertiesOfSchemes.Ample.Defs
public import SchemeTheory.Schemes.Glueing.ProjectiveLinePoints
public import SchemeTheory.Varieties.AmpleDimensionOne.Basic
public import SchemeTheory.Varieties.CurveLocalRing.Basic
public import SchemeTheory.Varieties.NoetherianDimensionOne.GloballyGenerated
import Mathlib.Algebra.Module.Lattice
import Mathlib.CategoryTheory.Core
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower
import Mathlib.RingTheory.Flat.Domain
import Mathlib.RingTheory.SimpleModule.Rank
import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
import Preliminaries.CommutativeAlgebra.Artinian.Basic
import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.Existence
import Preliminaries.CommutativeAlgebra.KrullDimension.Module
import Preliminaries.CommutativeAlgebra.Support.Finite
import Preliminaries.MoreOnAlgebra.Projective.Invertible
import Preliminaries.SitesAndSheaves.CechComplex
import SchemeTheory.ConstructionsOfSchemes.CompactOpenSuperset
import SchemeTheory.Divisors.IdealSheafSections
import SchemeTheory.Divisors.ReesAlgebra.Proper
import SchemeTheory.Divisors.Transform.GenericPoints
import SchemeTheory.MorphismsOfSchemes.Support.StalkIdeal
import SchemeTheory.Varieties.GeometricFieldChange.QuasiFiniteCodimensionOne

/-!
# The order of a rational function depends only on the local ring

Let `V` and `V'` be normal integral schemes, birational over an integral scheme `X`.  The order of a
rational function on `X` along a prime divisor of `V` is its valuation in the local ring at the
generic point, so it depends only on this subring of the function field of `X`.

## Main results

* `AlgebraicGeometry.Scheme.orderAt_genericPullback_eq_of_localSubring_eq`: the statement above.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 10.9 (2).

## Tags

order, prime divisor, function field, birational morphism
-/

public section

open CategoryTheory Order

universe u

namespace AlgebraicGeometry.Scheme

variable {V V' X : Scheme.{u}} [IsIntegral V] [IsIntegral V'] [IsIntegral X]

/-- On integral schemes the pullback of rational functions is the map of function fields. -/
theorem genericFunctionsEquiv_genericPullback (ρ : V ⟶ X) [IsDominant ρ]
    (hh : IsMaximallyDominating ρ) (f : X.GenericFunctions) :
    V.genericFunctionsEquiv (ρ.genericPullback hh f) =
      ρ.functionFieldMap (X.genericFunctionsEquiv f) := by
  have key : ∀ (z : X) (e : ρ (genericPoint V) = z) (hz : z ∈ genericPoints X),
      ρ.genericPullback hh f ⟨_, genericPoint_mem_genericPoints V⟩ =
        ((X.presheaf.stalkCongr (.of_eq e.symm)).hom ≫ ρ.stalkMap (genericPoint V))
          (f ⟨z, hz⟩) := by
    rintro _ rfl _
    simp
  exact key _ (genericPoint_eq_of_isDominant ρ) (genericPoint_mem_genericPoints X)

/-- If the local rings of `V` at `y` and of `V'` at `y'` are the same subring of the function field
of `X`, then the order of a rational function on `X` is the same at `y` and at `y'`. -/
theorem orderAt_genericPullback_eq_of_localSubring_eq [IsNormal V] [IsLocallyNoetherian V]
    [IsNormal V'] [IsLocallyNoetherian V'] {ρ : V ⟶ X} {ρ' : V' ⟶ X} [IsDominant ρ] [IsDominant ρ']
    (hρ : IsBirational ρ) (hρ' : IsBirational ρ') {y : V} {y' : V'} (hy : coheight y = 1)
    (hy' : coheight y' = 1) (h : ρ.localSubring y = ρ'.localSubring y') (f : X.GenericFunctions) :
    V.orderAt (ρ.genericPullback hρ.isMaximallyDominating f) y =
      V'.orderAt (ρ'.genericPullback hρ'.isMaximallyDominating f) y' := by
  let e : V.presheaf.stalk y ≃+* V'.presheaf.stalk y' :=
    (Hom.stalkEquivLocalSubring hρ y).trans
      ((RingEquiv.subringCongr h).trans (Hom.stalkEquivLocalSubring hρ' y').symm)
  let E : V.functionField ≃+* V'.functionField :=
    (Hom.functionFieldEquiv hρ).symm.trans (Hom.functionFieldEquiv hρ')
  have he (a : V.presheaf.stalk y) :
      Hom.stalkToFunctionField hρ' y' (e a) = Hom.stalkToFunctionField hρ y a :=
    congrArg Subtype.val ((Hom.stalkEquivLocalSubring hρ' y').apply_symm_apply
      (RingEquiv.subringCongr h (Hom.stalkEquivLocalSubring hρ y a)))
  have hE (a : V.presheaf.stalk y) : E (algebraMap _ V.functionField a) =
      algebraMap _ V'.functionField (e a) :=
    (congrArg ρ'.functionFieldMap (he a).symm).trans
      (Hom.functionFieldMap_stalkToFunctionField hρ' y' (e a))
  have hf : E (ρ.functionFieldMap (X.genericFunctionsEquiv f)) =
      ρ'.functionFieldMap (X.genericFunctionsEquiv f) :=
    congrArg ρ'.functionFieldMap ((Hom.functionFieldEquiv hρ).symm_apply_apply _)
  have := krullDimLE_of_coheight_le hy.le
  have := krullDimLE_of_coheight_le hy'.le
  rw [orderAt_eq_ord, orderAt_eq_ord, genericFunctionsEquiv_genericPullback,
    genericFunctionsEquiv_genericPullback, ord_eq_ordHom_of_coheight_eq_one hy,
    ord_eq_ordHom_of_coheight_eq_one hy', ← hf]
  exact congrArg (fun a ↦ Multiplicative.toAdd (WithZero.unzeroD 1 a))
    (Ring.ordFrac_ringEquiv e E hE _).symm

end AlgebraicGeometry.Scheme
