/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Divisor
public import FourierMukai.Tags.Attribute
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.CodimensionOne
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.ModuleOrder.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.WeilDivisor.Basic

/-!
# The canonical divisor of a rational section

Two rational sections of a dualizing complex differ by a rational function `f`, and their canonical
divisors differ by $\operatorname{div}(f)$.  Isomorphic data have the same canonical divisor.

## Main results

* `AlgebraicGeometry.RationalSection.isOrderAt_divisor`,
  `AlgebraicGeometry.RationalSection.eq_divisor`: the characterization of the canonical divisor.
* `AlgebraicGeometry.RationalSection.divisor_smul`,
  `AlgebraicGeometry.RationalSection.exists_eq_smul`,
  `AlgebraicGeometry.RationalSection.divisor_map`: the dependence on the choices.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (1).
-/

public section

open CategoryTheory Order
open Stacks.Duality Stacks.ModuleSkyscraper
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

universe w u

namespace AlgebraicGeometry

variable {W : Scheme.{u}} [HasDerivedCategory.{w} W.Modules]
  [IsNormal W] [IsLocallyNoetherian W] {ω ω' : DerivedCategory W.Modules}

namespace RationalSection

/-- The canonical divisor is a Weil divisor. -/
theorem isWeilDivisor_divisor (hω : IsDualizingComplex ω) (s : RationalSection ω) :
    (s.divisor hω).IsWeilDivisor :=
  (existsUnique_divisor hω s).choose_spec.1.1

/-- The coefficient of the canonical divisor is the order of the rational section. -/
theorem isOrderAt_divisor (hω : IsDualizingComplex ω) (s : RationalSection ω) {x : W}
    (hx : coheight x = 1) :
    IsOrderAt _ x (s.val (W.componentGenericPoint x)) (s.divisor hω x) :=
  (existsUnique_divisor hω s).choose_spec.1.2 x hx

/-- A Weil divisor whose coefficients are the orders of `s` is the canonical divisor. -/
theorem eq_divisor (hω : IsDualizingComplex ω) (s : RationalSection ω) {K : AlgebraicCycle W ℤ}
    (hK : K.IsWeilDivisor) (h : ∀ x : W, coheight x = 1 →
      IsOrderAt _ x (s.val (W.componentGenericPoint x)) (K x)) : K = s.divisor hω :=
  (existsUnique_divisor hω s).choose_spec.2 K ⟨hK, h⟩

/-- **Definition 9.9 (1)** (`def:pairs`), the choice of `s`.  Replacing `s` by `f s` changes $K_W$
by $\operatorname{div}(f)$.

Source statement: "For a nonzero rational function $f$ on $W_1$, replacing $s$ by $fs$ changes
$K_{W_1}$ by $\operatorname{div}(f)$." -/
@[paper Lan26m "def:pairs" "(1, change of the section)"]
theorem divisor_smul (hω : IsDualizingComplex ω) (f : W.GenericFunctions) (hf : ∀ η, f η ≠ 0)
    (s : RationalSection ω) : (s.smul f hf).divisor hω = principalCycle f + s.divisor hω := by
  refine ((s.smul f hf).eq_divisor (K := principalCycle f + s.divisor hω) hω (fun x hx ↦ ?_)
    fun x hx ↦ (s.isOrderAt_divisor hω hx).smul (hf _)).symm
  by_contra h
  have h1 : principalCycle f x = 0 := not_not.1 fun h' ↦ h (isWeilDivisor_principalCycle f h')
  have h2 : s.divisor hω x = 0 := not_not.1 fun h' ↦ h (s.isWeilDivisor_divisor hω h')
  exact hx ((congrArg₂ (· + ·) h1 h2).trans (add_zero 0))

/-- Two rational sections of a dualizing complex differ by a rational function. -/
theorem exists_eq_smul (hω : IsDualizingComplex ω) (s s' : RationalSection ω) :
    ∃ f hf, s' = s.smul f hf := by
  have hd (η : genericPoints W) : s'.degree η = s.degree η := by
    by_contra h
    obtain ⟨m, hm⟩ := exists_degree hω η
    have hm := (hm η.1 (coheight_le_one_of_mem_genericPoints η.2)
      (componentGenericPoint_coe η)).2
    rcases eq_or_ne (s'.degree η) m with h' | h'
    · have := hm _ (h' ▸ Ne.symm h)
      exact s.ne_zero η (Subsingleton.elim _ _)
    · have := hm _ h'
      exact s'.ne_zero η (Subsingleton.elim _ _)
  obtain ⟨d, v, hv⟩ := s'
  obtain rfl : d = s.degree := funext hd
  have h (η : genericPoints W) : ∃ a : W.presheaf.stalk η.1, a • s.val η = v η :=
    Submodule.mem_span_singleton.1 (s.span_val_eq_top hω η ▸ Submodule.mem_top)
  choose f hf using h
  refine ⟨f, fun η h0 ↦ hv η (by rw [← hf, h0, zero_smul]), ?_⟩
  simp only [smul, hf]

/-- **Definition 9.9 (1)** (`def:pairs`), transport.  Transported data define the same canonical
divisor.

Source statement: "An isomorphism $\varphi\colon \omega^\bullet_W \to \omega^{\prime\bullet}_W$ of
dualizing complexes transports $(\omega^\bullet_W, s)$ to $(\omega^{\prime\bullet}_W,
\mathcal{H}^m(\varphi)(s))$.  The two pairs define the same canonical divisor." -/
@[paper Lan26m "def:pairs" "(1, transport)"]
theorem divisor_map (hω : IsDualizingComplex ω) (hω' : IsDualizingComplex ω') (φ : ω ≅ ω')
    (s : RationalSection ω) : (s.map φ).divisor hω' = s.divisor hω :=
  ((s.map φ).eq_divisor hω' (s.isWeilDivisor_divisor hω) fun _ hx ↦
    (s.isOrderAt_divisor hω hx).map
      ((DerivedCategory.homologyFunctor W.Modules _).mapIso φ).hom).symm

end RationalSection

end AlgebraicGeometry
