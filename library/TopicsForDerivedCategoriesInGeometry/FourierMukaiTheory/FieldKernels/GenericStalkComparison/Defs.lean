/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk
public import Preliminaries.Tags.Attribute
public import SchemeTheory.MorphismsOfSchemes.Dominant.FunctionFieldMap
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GraphStalk.Defs

/-!
# The local rings and the residue field at the generic point of a graph

## Main definitions

* `DCAG.FieldKernels.functionFieldEquiv`: the isomorphism from $\mathcal{O}_{Y_2, \xi_2}$ to
  $k(Y_1)$.
* `DCAG.FieldKernels.genericGraphPoint`: the morphism from $\operatorname{Spec}(k(Y_1))$ to
  $Y_1 \times_k Y_2$ with image $v_0$.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

universe u

namespace DCAG.FieldKernels

section FunctionField

variable {U Y₁ Y₂ : Scheme.{u}} [AlgebraicGeometry.IsIntegral U] [AlgebraicGeometry.IsIntegral Y₁]
  (i : U ⟶ Y₁) (φ : U ⟶ Y₂) [IsOpenImmersion i] [IsOpenImmersion φ]

/-- **Notation 4.12** (`not:partner`), the first identification: the isomorphism from the local ring
of $Y_2$ at $\xi_2 = \phi(\xi)$ to $k(Y_1)$.  Both are the local ring of $U$ at $\xi$.

Source statement: "As in Lemma 4.11 (4), we identify $\mathcal{O}_{Y_2,\xi_2}$ and $\kappa(v_0)$
with $k(Y_1)$." -/
@[paper Lan26n "not:partner" "the local ring"]
def functionFieldEquiv : Y₂.presheaf.stalk (φ (genericPoint U)) ≃+* Y₁.functionField :=
  (asIso (φ.stalkMap (genericPoint U)) ≪≫
    (asIso i.functionFieldMap).symm).commRingCatIsoToRingEquiv

variable {S : Scheme.{u}} {f₁ : Y₁ ⟶ S} {f₂ : Y₂ ⟶ S} {i φ} (w : φ ≫ f₂ = i ≫ f₁)

/-- **Notation 4.12** (`not:partner`), the second identification: the morphism from
$\operatorname{Spec}(k(Y_1))$ to $Y_1 \times_S Y_2$ with image the generic point $v_0$ of the graph
$(i, \phi)$.

Source statement: "As in Lemma 4.11 (4), we identify $\mathcal{O}_{Y_2,\xi_2}$ and $\kappa(v_0)$
with $k(Y_1)$. By Lemma 4.11 (3), the homomorphisms from $k(Y_1)$ and $\mathcal{O}_{Y_2,\xi_2}$ to
$\kappa(v_0)$ induced by $p_1$ and $p_2$ are then the identity of $k(Y_1)$."

The identification of $\kappa(v_0)$ with $k(Y_1)$ is given by this morphism; its projections are
`genericGraphPoint_fst` and `genericGraphPoint_snd`. -/
@[paper Lan26n "not:partner" "the residue field"]
def genericGraphPoint : Spec Y₁.functionField ⟶ pullback f₁ f₂ :=
  Spec.map (inv i.functionFieldMap) ≫ U.fromSpecStalk (genericPoint U) ≫ graphMap w

end FunctionField

end DCAG.FieldKernels
