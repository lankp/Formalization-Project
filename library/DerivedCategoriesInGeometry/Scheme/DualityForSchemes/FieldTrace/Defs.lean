/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Defs
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GenericTrace.Defs
public import Mathlib.RingTheory.Trace.Defs

/-!
# The trace of function fields as a rational section

## Main definitions

* `AlgebraicGeometry.IsFieldTraceSection`: the rational section
  $\operatorname{Tr}_{L/K} \otimes s$ of $g^!\omega$, for a finite morphism `g`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.16 (3).
-/

public section

open CategoryTheory TopologicalSpace DCAG.ModuleSkyscraper
open DCAG.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W V : Scheme.{u}} [IsIntegral W]

/-- **Lemma 9.16 (3)** (`lem:vanishing-hurwitz`), the rational section
$\operatorname{Tr}_{L/K} \otimes s$ of $g^!\omega$.

Source statement: "This is a free $L$-module of rank one with generator
$\operatorname{Tr}_{L/K} \otimes s$."

A rational section `s'` of $g^!\omega$ is $\operatorname{Tr}_{L/K} \otimes s$ if it lies in the
degree of `s` at every generic point of `V` and corresponds, by `AlgebraicGeometry.IsTraceFamily`,
to the `K`-linear map $l \mapsto \operatorname{Tr}_{L/K}(l)s$ from `L` to the stalk of
$H^m(\omega)$ at the generic point of `W`. -/
@[expose] def IsFieldTraceSection [CompactSpace W] [QuasiSeparatedSpace W] [CompactSpace V]
    [QuasiSeparatedSpace V] {ω : quasiCoherentDerivedCategory W} (g : V ⟶ W)
    (hg : IsMaximallyDominating g) (s : RationalSection ω.obj)
    (s' : RationalSection ((properShriek g).obj ω).obj) : Prop :=
  letI : Algebra W.functionField V.GenericFunctions := (g.functionFieldPullback hg).hom.toAlgebra
  ∃ h : ∀ ζ, s'.degree ζ = s.degree ⟨genericPoint W, genericPoint_mem_genericPoints W⟩,
    IsTraceFamily g hg _ (fun ζ ↦ h ζ ▸ s'.val ζ)
      ((Algebra.trace W.functionField V.GenericFunctions).smulRight
        (s.val ⟨genericPoint W, genericPoint_mem_genericPoints W⟩))

end AlgebraicGeometry
