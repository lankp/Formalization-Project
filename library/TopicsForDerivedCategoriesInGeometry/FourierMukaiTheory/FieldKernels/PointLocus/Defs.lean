/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedSupport
public import SchemeTheory.MorphismsOfSchemes.FiniteFibreLocus
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.Defs

/-!
# The locus where a Fourier–Mukai equivalence maps points to points

## Main definitions

* `DCAG.FieldKernels.IsPartnerKernel.pointLocusFst` and
  `DCAG.FieldKernels.IsPartnerKernel.pointLocusSnd`: the open subschemes $U_1$ and $U_2$.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open DCAG.CategoricalPreliminaries
open DCAG.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels.IsPartnerKernel

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)

/-- **Proposition 3.15 (1, first open set)** (`prop:locus`).

Source statement: "The sets $U_1$ and $U_2$ are open in $Y_1$ and $Y_2$."

The open subscheme $U_1$ of the points of $Y_1$ over which $\operatorname{Supp}(E)$ has finite
fibre. -/
@[paper Lan26n "prop:locus" "(1, first open set)"]
def pointLocusFst : Y₁.Opens :=
  ⟨(pullback.fst f₁ f₂).finiteFibreLocus (Scheme.Modules.derivedSupp E),
    (pullback.fst f₁ f₂).isOpen_finiteFibreLocus
      (Scheme.Modules.isClosed_derivedSupp hE.mem_boundedCoherentDerived)⟩

/-- **Proposition 3.15 (1, second open set)** (`prop:locus`).

Source statement: "The sets $U_1$ and $U_2$ are open in $Y_1$ and $Y_2$."

The open subscheme $U_2$ of the points of $Y_2$ over which $\operatorname{Supp}(E)$ has finite
fibre. -/
@[paper Lan26n "prop:locus" "(1, second open set)"]
def pointLocusSnd : Y₂.Opens :=
  ⟨(pullback.snd f₁ f₂).finiteFibreLocus (Scheme.Modules.derivedSupp E),
    (pullback.snd f₁ f₂).isOpen_finiteFibreLocus
      (Scheme.Modules.isClosed_derivedSupp hE.mem_boundedCoherentDerived)⟩

end DCAG.FieldKernels.IsPartnerKernel
