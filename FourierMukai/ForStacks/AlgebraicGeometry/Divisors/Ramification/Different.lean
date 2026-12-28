/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Basic
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Ramification.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Ramification.GenericFibre
public import FourierMukai.ForStacks.AlgebraicGeometry.Properties.ExcellentOverRat.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Trace.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.CodimensionOne
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Ramification.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Properties.ExcellentOverRat.CharZero
import FourierMukai.ForStacks.RingTheory.DiscreteValuationRing.DifferentLocalization
import Mathlib.Tactic.Algebraize
import StacksFrontier.AlgebraicGeometry.Properties.NormalStalkDvr

/-!
# The different of a finite morphism at a prime divisor

## Main results

* `AlgebraicGeometry.exists_forall_trace_preimageGerms_eq`: in residue characteristic zero the trace
  is a generator of the linear forms times a function of order $r - 1$, for the ramification index
  `r`.
-/

public section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry.Scheme
open IsDiscreteValuationRing

universe u

namespace AlgebraicGeometry

variable {V : Scheme.{u}}

/-- The order at `x` of a rational function which comes from an element of the local ring at `x` is
the valuation of this element. -/
theorem orderAt_eq_of_addVal_eq [IsNormal V] [IsLocallyNoetherian V] {x : V} (hx : coheight x = 1)
    [IsDomain (V.presheaf.stalk x)] [IsDiscreteValuationRing (V.presheaf.stalk x)]
    {a : V.presheaf.stalk x} {n : ℕ} (ha : addVal (V.presheaf.stalk x) a = n)
    {f : V.GenericFunctions} (hf : V.presheaf.stalkSpecializes
      (V.componentGenericPoint_specializes x) a = f (V.componentGenericPoint x)) :
    f (V.componentGenericPoint x) ≠ 0 ∧ V.orderAt f x = n := by
  have hs := V.componentGenericPoint_specializes x
  let : Algebra (V.presheaf.stalk x) (V.presheaf.stalk (V.componentGenericPoint x).1) :=
    (V.presheaf.stalkSpecializes hs).hom.toAlgebra
  have := isFractionRing_stalk_of_mem_genericPoints (V.componentGenericPoint x).2 hs
  let : Field (V.presheaf.stalk (V.componentGenericPoint x).1) :=
    IsFractionRing.toField (V.presheaf.stalk x)
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  have h0 : V.presheaf.stalkSpecializes hs a ≠ 0 :=
    (map_ne_zero_iff (algebraMap (V.presheaf.stalk x) _) (IsFractionRing.injective _ _)).2 ha0
  refine ⟨hf ▸ h0, ?_⟩
  rw [orderAt_eq f hx _ hs, ← hf]
  have h : genericOrdHom (V.componentGenericPoint x).2 hs hx (V.presheaf.stalkSpecializes hs a) =
      WithZero.exp (n : ℤ) := by
    exact (Ring.ordFrac_eq_ord _ ha0).trans (Ring.ordMonoidWithZeroHom_eq_coe _
      (mem_nonZeroDivisors_of_ne_zero ha0) ((Ring.ord_eq_addVal _).trans ha))
  rw [h]
  rfl

/-- If the valuation of an element of the local ring at `x` plus one is the integer `r`, then so is
the order at `x` of the rational function which comes from this element, plus one. -/
theorem orderAt_add_one_eq_of_addVal_add_one_eq [IsNormal V] [IsLocallyNoetherian V] {x : V}
    (hx : coheight x = 1) [IsDomain (V.presheaf.stalk x)]
    [IsDiscreteValuationRing (V.presheaf.stalk x)] {a : V.presheaf.stalk x} {r : ℕ}
    (ha : addVal (V.presheaf.stalk x) a + 1 = r) {f : V.GenericFunctions}
    (hf : V.presheaf.stalkSpecializes (V.componentGenericPoint_specializes x) a =
      f (V.componentGenericPoint x)) :
    f (V.componentGenericPoint x) ≠ 0 ∧ V.orderAt f x + 1 = r := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, addVal (V.presheaf.stalk x) a = n := by
    refine (ENat.ne_top_iff_exists.1 fun h ↦ ?_).imp fun _ ↦ Eq.symm
    exact ENat.natCast_ne_top _ (ha.symm.trans ((congrArg (· + 1) h).trans (top_add _)))
  have h := orderAt_eq_of_addVal_eq hx hn hf
  replace ha := (congrArg (· + 1) hn).symm.trans ha
  exact ⟨h.1, h.2 ▸ mod_cast ha⟩

variable {W : Scheme.{u}} [IsIntegral W] [IsNormal W] [IsNoetherian W] [IsNoetherian V] [IsNormal V]
  (g : V ⟶ W) [IsFinite g] (hg : IsMaximallyDominating g)

omit [IsFinite g] [IsNormal W] [IsNoetherian W] [IsNoetherian V] [IsNormal V] in
/-- The two pullbacks of rational functions agree. -/
theorem functionFieldPullback_genericFunctionsEquiv (f : W.GenericFunctions) :
    g.functionFieldPullback hg (W.genericFunctionsEquiv f) = g.genericPullback hg f := by
  funext ζ
  refine congrArg (g.stalkMap ζ.1) ?_
  have key (η : genericPoints W) (h : genericPoint W ⤳ η.1) (h' : η.1 ⤳ genericPoint W) :
      W.presheaf.stalkSpecializes h' (f ⟨genericPoint W, genericPoint_mem_genericPoints W⟩) =
        f η := by
    obtain rfl : η = ⟨genericPoint W, genericPoint_mem_genericPoints W⟩ :=
      Subtype.ext (h.antisymm h').eq.symm
    exact congr($(TopCat.Presheaf.stalkSpecializes_refl W.presheaf _) _)
  exact key ⟨g ζ.1, hg.mapsTo ζ.2⟩ ((genericPoint_spec W).specializes (Set.mem_univ _))
    (apply_specializes_genericPoint g hg ζ)

omit [IsNoetherian W] [IsNoetherian V] [IsNormal W] [IsFinite g] in
include hg in
/-- The functions on $g^{-1}U$ are torsion-free over those on `U`. -/
theorem isTorsionFree_preimage {U : W.Opens} [Nonempty U] (hη : genericPoint W ∈ U) :
    letI : Algebra Γ(W, U) Γ(V, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
    Module.IsTorsionFree Γ(W, U) Γ(V, g ⁻¹ᵁ U) :=
  letI : Algebra Γ(W, U) Γ(V, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  .of_smul_eq_zero fun b c h ↦ by
    refine or_iff_not_imp_left.2 fun hb ↦ preimageGerms_injective g hg ?_
    have h1 : preimageGerms g hg U (g.app U b * c) = 0 := (congrArg _ h).trans (map_zero _)
    rw [map_mul, preimageGerms_app g hg hη] at h1
    exact (((germ_genericPoint_ne_zero hη hb).isUnit.map
      (g.functionFieldPullback hg).hom).mul_right_eq_zero.1 h1).trans (map_zero _).symm

/-- **The different of a finite morphism at a prime divisor.**  Let `x` have codimension one in `V`,
let `U` be an affine neighbourhood of `g x`, and let the linear form `l` on the functions on
$g^{-1}U$ generate the linear forms near `x`.  Up to a unit `u` at `x` the trace of the rational
functions on `V` over those on `W` is `e l`, and the order of `e` at `x` is the ramification index
minus one. -/
theorem exists_forall_trace_preimageGerms_eq (hW : IsExcellentOverRat W) {U : W.Opens} [Nonempty U]
    (hη : genericPoint W ∈ U) (hU : IsAffineOpen U) {x : V} (hx : coheight x = 1)
    (hxU : x ∈ g ⁻¹ᵁ U) :
    letI : Algebra Γ(W, U) Γ(V, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
    letI : Algebra W.functionField V.GenericFunctions := (g.functionFieldPullback hg).hom.toAlgebra
    ∀ l : Γ(V, g ⁻¹ᵁ U) →ₗ[Γ(W, U)] Γ(W, U),
      (∀ f : Γ(V, g ⁻¹ᵁ U) →ₗ[Γ(W, U)] Γ(W, U),
        ∃ v ∉ ((hU.preimage g).primeIdealOf ⟨x, hxU⟩).asIdeal, ∃ b, ∀ c,
          f (v * c) = l (b * c)) →
      ∃ u ∉ ((hU.preimage g).primeIdealOf ⟨x, hxU⟩).asIdeal, ∃ e,
        (∀ c, Algebra.trace W.functionField V.GenericFunctions (preimageGerms g hg U (u * c)) =
          W.presheaf.germ U _ hη (l (e * c))) ∧
        preimageGerms g hg U e (V.componentGenericPoint x) ≠ 0 ∧
        V.orderAt (preimageGerms g hg U e) x + 1 = g.ramificationIndex x := by
  let : Algebra Γ(W, U) Γ(V, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  let : Algebra W.functionField V.GenericFunctions := (g.functionFieldPullback hg).hom.toAlgebra
  intro l hl
  have hgx : coheight (g x) = 1 := (coheight_apply_of_isFinite g hg x).trans hx
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one hx
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one hgx
  have := hW.charZero_residueField (g x)
  have : IsNoetherianRing Γ(W, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hfin : Module.Finite Γ(W, U) Γ(V, g ⁻¹ᵁ U) := IsFinite.finite_app (f := g) U hU
  algebraize [(g.stalkMap x).hom, (W.presheaf.germ U (g x) hxU).hom,
    (V.presheaf.germ (g ⁻¹ᵁ U) x hxU).hom, (W.presheaf.germ U _ hη).hom, preimageGerms g hg U,
    (g.stalkMap x).hom.comp (W.presheaf.germ U (g x) hxU).hom,
    (g.functionFieldPullback hg).hom.comp (W.presheaf.germ U _ hη).hom]
  have : IsScalarTower Γ(W, U) Γ(V, g ⁻¹ᵁ U) (V.presheaf.stalk x) :=
    .of_algebraMap_eq fun b ↦ Scheme.Hom.germ_stalkMap_apply g U x hxU b
  have : IsScalarTower Γ(W, U) Γ(V, g ⁻¹ᵁ U) V.GenericFunctions :=
    .of_algebraMap_eq fun b ↦ (preimageGerms_app g hg hη b).symm
  have : IsLocalization.AtPrime (W.presheaf.stalk (g x)) (hU.primeIdealOf ⟨g x, hxU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨g x, hxU⟩
  have : IsLocalization.AtPrime (V.presheaf.stalk x)
      ((hU.preimage g).primeIdealOf ⟨x, hxU⟩).asIdeal :=
    (hU.preimage g).isLocalization_stalk ⟨x, hxU⟩
  have : FaithfulSMul (W.presheaf.stalk (g x)) (V.presheaf.stalk x) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (injective_stalkMap_of_mapsTo_genericPoints g hg x)
  have : IsLocalHom (algebraMap (W.presheaf.stalk (g x)) (V.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap x).hom)
  have : IsFractionRing Γ(W, U) W.functionField :=
    functionField_isFractionRing_of_isAffineOpen W U hU
  have := isLocalization_preimageGerms g hg hU
  have := isTorsionFree_preimage g hg hη
  obtain ⟨u, hu, e, htr, he⟩ := exists_forall_trace_eq_and_addVal_add_one_eq
    (A := W.presheaf.stalk (g x)) (B' := V.presheaf.stalk x) (K := W.functionField)
    (L := V.GenericFunctions) (hU.primeIdealOf ⟨g x, hxU⟩).asIdeal _ hl
  change _ = (g.ramificationIndex x : ℕ∞) at he
  exact ⟨u, hu, e, htr, orderAt_add_one_eq_of_addVal_add_one_eq hx he
    (TopCat.Presheaf.germ_stalkSpecializes_apply V.presheaf hxU
      (V.componentGenericPoint_specializes x) e)⟩

end AlgebraicGeometry
