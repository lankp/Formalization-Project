/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.WeilDivisor.Defs
public import FourierMukai.Tags.Attribute
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.FieldTheory.KummerExtension

/-!
# Cyclic charts and normalized cyclic covers

Let `W` be a normal Noetherian scheme and `E` a Weil divisor on `W`.  A cyclic chart of `E` consists
of an affine open subscheme $W_0 = \operatorname{Spec}(B_0)$, an integer $w \geq 1$, a function
$x \in B_0$ whose divisor is $wE$, and a primitive `w`-th root of unity in $B_0$.  Its normalized
cyclic cover is the normalization of $W_0$ in $K[t]/(t^w - x)$, where `K` is the fraction field of
$B_0$.

## Main definitions

* `AlgebraicGeometry.CyclicChart`: the cyclic charts of a divisor.
* `AlgebraicGeometry.CyclicChart.cover`, `AlgebraicGeometry.CyclicChart.coverHom`: the normalized
  cyclic cover and its morphism to $W_0$.
* `AlgebraicGeometry.CyclicChart.coverAut`, `AlgebraicGeometry.CyclicChart.coverAction`: the action
  of the roots of unity.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Setup 9.35.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry

/-- **Setup 9.35** (`setup:cyclic`), a cyclic chart $(W_0, w, x, \zeta)$ of a divisor `E`.

Source statement: "Let $W$ be a normal excellent Noetherian scheme over $\mathbb{Q}$ and $E$ an
effective $\mathbb{Q}$-Cartier Weil divisor on $W$. A \textbf{cyclic chart} of $E$ is a tuple
$(W_0,w,x,\zeta)$ with the following properties: the scheme $W_0 = \operatorname{Spec}(B_0)$ is an
affine open subscheme of $W$, and $B_0$ is a normal domain; the integer $w$ is $\geq 1$; the element
$x \in B_0$ is nonzero, and $wE|_{W_0} = \operatorname{div}(x)$; the element $\zeta \in B_0$ is a
primitive $w$-th root of unity."

The ring $B_0$ is normal because `W` is.  The conditions on `W` and `E` which the definition does
not use are assumed where they are needed. -/
@[paper Lan26m "setup:cyclic" "(cyclic charts)"]
structure CyclicChart (W : Scheme.{u}) [IsNormal W] [IsLocallyNoetherian W]
    (E : AlgebraicCycle W ℤ) where
  /-- The affine open subscheme $W_0$. -/
  opens : W.affineOpens
  /-- $B_0$ is a domain. -/
  isDomain : IsDomain Γ(W, opens)
  /-- The integer `w`. -/
  w : ℕ
  /-- `w` is positive. -/
  one_le : 1 ≤ w
  /-- The function `x`. -/
  x : Γ(W, opens)
  /-- `x` is not zero. -/
  ne_zero : x ≠ 0
  /-- $wE|_{W_0} = \operatorname{div}(x)$: for a rational function `ψ` on `W` which is `x` on $W_0$,
  the order at each prime divisor meeting $W_0$ is `w` times the coefficient of `E`. -/
  eq_orderAt (ψ : W.GenericFunctions) (hψ : ∀ (η : genericPoints W) (hη : η.1 ∈ opens.1),
    ψ η = W.presheaf.germ opens η.1 hη x) (y : W) (hy : y ∈ opens.1) (hy' : coheight y = 1) :
      w * E y = W.orderAt ψ y
  /-- The root of unity `ζ`. -/
  ζ : Γ(W, opens)
  /-- `ζ` is a primitive root of unity of order `w`. -/
  isPrimitiveRoot : IsPrimitiveRoot ζ w

attribute [instance] CyclicChart.isDomain

namespace CyclicChart

variable {W : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W] {E : AlgebraicCycle W ℤ}
  (c : CyclicChart W E)

/-- The fraction field `K` of $B_0$.  An abbreviation, so that it carries the instances of a
fraction ring. -/
abbrev fractionField : Type u := FractionRing Γ(W, c.opens)

/-- The ring $L = K[t]/(t^w - x)$.  An abbreviation, so that Mathlib's results on Kummer extensions
apply. -/
abbrev coverRing : Type u :=
  AdjoinRoot (Polynomial.X ^ c.w - Polynomial.C (algebraMap Γ(W, c.opens) c.fractionField c.x))

/-- The function field of $\operatorname{Spec}(B_0)$ in the ring $L = K[t]/(t^w - x)$. -/
def functionFieldHom : (Spec Γ(W, c.opens)).functionField ⟶ .of c.coverRing :=
  CommRingCat.ofHom ((algebraMap c.fractionField c.coverRing).comp
    (IsLocalization.algEquiv (nonZeroDivisors Γ(W, c.opens)) (Spec Γ(W, c.opens)).functionField
      c.fractionField).toRingEquiv.toRingHom)

/-- **Setup 9.35** (`setup:cyclic`), the normalized cyclic cover `V`.

Source statement: "The \textbf{normalized cyclic cover} of the chart is the normalization
$q\colon V \to W_0$ of $W_0$ in $L$."

It is the spectrum of the integral closure of $B_0$ in `L`, which is the normalization by
`AlgebraicGeometry.CyclicChart.exists_iso_normalizationIn`. -/
@[paper Lan26m "setup:cyclic" "(normalized cyclic cover)"]
def cover : Scheme.{u} := Spec (.of (integralClosure Γ(W, c.opens) c.coverRing))

/-- The morphism $q\colon V \to W_0$ of the normalized cyclic cover ([Lan26m, Setup 9.35]). -/
def coverHom : c.cover ⟶ c.opens.1 :=
  Spec.map (CommRingCat.ofHom
    (algebraMap Γ(W, c.opens) (integralClosure Γ(W, c.opens) c.coverRing))) ≫
      c.opens.2.isoSpec.inv

/-- The action of the `w`-th roots of unity on the integral closure of $B_0$ in `L`, by the
restrictions of the automorphisms $\sigma_\theta$ with $\sigma_\theta(t) = \theta t$
([Lan26m, Setup 9.35]).  The group is the $\mu_w = \{1, \zeta, \dots, \zeta^{w-1}\}$ of the
source: in the field `K` the powers of the primitive root $\zeta$ are all the `w`-th roots of
unity. -/
def coverAut : _root_.rootsOfUnity c.w c.fractionField →*
    (integralClosure Γ(W, c.opens) c.coverRing ≃ₐ[Γ(W, c.opens)]
      integralClosure Γ(W, c.opens) c.coverRing) where
  toFun θ := ((autAdjoinRootXPowSubC c.w _ θ).restrictScalars Γ(W, c.opens)).mapIntegralClosure
  map_one' := AlgEquiv.ext fun f ↦ Subtype.ext
    (DFunLike.congr_fun (map_one (autAdjoinRootXPowSubC c.w _)) f.1)
  map_mul' θ θ' := AlgEquiv.ext fun f ↦ Subtype.ext
    (DFunLike.congr_fun (map_mul (autAdjoinRootXPowSubC c.w _) θ θ') f.1)

/-- The morphism $V \to V$ given by a `w`-th root of unity `θ` ([Lan26m, Setup 9.35]). -/
def coverAction (θ : _root_.rootsOfUnity c.w c.fractionField) : c.cover ⟶ c.cover :=
  Spec.map (CommRingCat.ofHom (c.coverAut θ).toRingHom)

end CyclicChart

end AlgebraicGeometry
