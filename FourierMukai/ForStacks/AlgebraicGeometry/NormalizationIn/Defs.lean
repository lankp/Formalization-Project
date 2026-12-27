/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Defs
public import FourierMukai.Tags.Attribute
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Normalization

/-!
# The normalization of an integral scheme in an algebra over its function field

Let `W` be an integral scheme with function field `K` and `K ⟶ L` a homomorphism to a commutative
ring.  The normalization of `W` in `L` is Mathlib's relative normalization of `W` in the morphism
$\operatorname{Spec}(L) \to \operatorname{Spec}(K) \to W$: over an affine open subscheme
$\operatorname{Spec}(B_0)$ of `W` it is the spectrum of the integral closure of $B_0$ in `L`.

## Main definitions

* `AlgebraicGeometry.Scheme.specOfFunctionField`: the morphism $\operatorname{Spec}(L) \to W$.
* `AlgebraicGeometry.Scheme.normalizationIn`: the normalization of `W` in `L`.
* `AlgebraicGeometry.Scheme.fromNormalizationIn`: its morphism to `W`.
* `AlgebraicGeometry.Scheme.Hom.functionFieldPullback`: the function field of `W` in the rational
  functions on a scheme over `W`.
* `AlgebraicGeometry.Scheme.fromSpecGenericFunctions`: the morphism to a scheme from the spectrum of
  its ring of rational functions.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Setup 9.15.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 035H.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {W : Scheme.{u}} [IsIntegral W] {L : CommRingCat.{u}} (φ : W.functionField ⟶ L)

/-- The morphism $\operatorname{Spec}(L) \to W$ given by a homomorphism `φ : K ⟶ L` from the
function field `K` of `W`. -/
def specOfFunctionField : Spec L ⟶ W := Spec.map φ ≫ W.fromSpecStalk (genericPoint W)

instance : QuasiCompact (specOfFunctionField φ) := by
  let : Field W.functionField := inferInstance
  unfold specOfFunctionField
  infer_instance

instance : QuasiSeparated (specOfFunctionField φ) := by
  unfold specOfFunctionField
  infer_instance

/-- **Setup 9.15** (`setup:vanishing-finite`), the scheme `V`: the normalization of `W` in `L`.

Source statement: "Fix a finite product $L$ of finite field extensions $L_1, \ldots, L_e$ of $K$.
Denote by $g\colon V \to W$ the normalization of $W$ in $L$, i.e. the disjoint union of the
normalizations $V_i \to W$ of $W$ in the fields $L_i$ [...]. Over an affine open
$\operatorname{Spec}(B_0) \subseteq W$, it is the spectrum of the integral closure of $B_0$ in $L$."

The results assume that `L` is reduced and finite over `K`, which is the same as a finite product of
finite field extensions.  It is an abbreviation so that Mathlib's results on the relative
normalization apply; the description over affine open subschemes is Mathlib's
`AlgebraicGeometry.Scheme.Hom.normalizationOpenCover`.  That `V` is the disjoint union of the
$V_i$ is `AlgebraicGeometry.Scheme.exists_iso_normalizationIn_connectedComponent`. -/
@[paper Lan26m "setup:vanishing-finite"]
abbrev normalizationIn : Scheme.{u} := (specOfFunctionField φ).normalization

/-- **Setup 9.15** (`setup:vanishing-finite`), the morphism $g\colon V \to W$. -/
abbrev fromNormalizationIn : normalizationIn φ ⟶ W := (specOfFunctionField φ).fromNormalization

/-- The morphism $\operatorname{Spec}(L) \to V$ to the normalization of `W` in `L`. -/
abbrev toNormalizationIn : Spec L ⟶ normalizationIn φ := (specOfFunctionField φ).toNormalization

/-- The function field of `W` in the ring of rational functions on a scheme `V`, along a morphism
`g : V ⟶ W` which maps generic points to generic points: at a generic point `η` of `V` it is the map
of local rings $K = \mathcal{O}_{W, g(\eta)} \to \mathcal{O}_{V, \eta}$. -/
def Hom.functionFieldPullback {V : Scheme.{u}} (g : V ⟶ W)
    (hg : Set.MapsTo g (genericPoints V) (genericPoints W)) :
    W.functionField ⟶ .of V.GenericFunctions :=
  CommRingCat.ofHom (RingHom.pi fun η : genericPoints V ↦
    (W.presheaf.stalkSpecializes (x := g η.1) (y := genericPoint W)
      (specializes_of_eq (by simpa [genericPoints_eq_singleton] using hg η.2)) ≫
        g.stalkMap η.1).hom)

open Limits in
/-- The morphism to a scheme `V` with finitely many generic points from the spectrum of its ring of
rational functions, the disjoint union of the spectra of the local rings at the generic points. -/
def fromSpecGenericFunctions (V : Scheme.{u}) [Finite (genericPoints V)] :
    Spec (.of V.GenericFunctions) ⟶ V :=
  inv (sigmaSpec fun η : genericPoints V ↦ V.presheaf.stalk η.1) ≫
    Sigma.desc fun η : genericPoints V ↦ V.fromSpecStalk η.1

end AlgebraicGeometry.Scheme
