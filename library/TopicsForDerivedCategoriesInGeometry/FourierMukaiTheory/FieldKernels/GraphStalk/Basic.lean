/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import SchemeTheory.Schemes.GraphSection.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GraphStalk.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TransformOfPoint.Defs
import SchemeTheory.Schemes.GraphSection

/-!
# The projections of the graph
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace DCAG.FieldKernels

variable {S U Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ S} {f₂ : Y₂ ⟶ S} {i : U ⟶ Y₁} {φ : U ⟶ Y₂}
  (w : φ ≫ f₂ = i ≫ f₁)

/-- The first component of the graph $(i, \phi)$ is $i$. -/
@[reassoc (attr := simp)]
theorem graphMap_fst : graphMap w ≫ pullback.fst f₁ f₂ = i := pullback.lift_fst _ _ _

/-- The second component of the graph $(i, \phi)$ is $\phi$. -/
@[reassoc (attr := simp)]
theorem graphMap_snd : graphMap w ≫ pullback.snd f₁ f₂ = φ := pullback.lift_snd _ _ _

/-- **Lemma 4.11** (`lem:partner`), (3): the first projection of $\gamma(u)$ is $i(u)$.

Source statement: "We have $p_1(v_0) = \xi_1$ and $p_2(v_0) = \xi_2$."

Here $u$ is any point of $U$; the generic point of $U$ gives the first equation, since $i$ maps it
to the generic point of $Y_1$. -/
@[paper Lan26n "lem:partner" "(3), the first projection", simp]
theorem fst_graphMap_apply (u : U) : pullback.fst f₁ f₂ (graphMap w u) = i u := by
  rw [← Scheme.Hom.comp_apply, graphMap_fst]

/-- **Lemma 4.11** (`lem:partner`), (3): the second projection of $\gamma(u)$ is $\phi(u)$.

Source statement: "We have $p_1(v_0) = \xi_1$ and $p_2(v_0) = \xi_2$."

Here $u$ is any point of $U$; the generic point of $U$ gives the second equation. -/
@[paper Lan26n "lem:partner" "(3), the second projection", simp]
theorem snd_graphMap_apply (u : U) : pullback.snd f₁ f₂ (graphMap w u) = φ u := by
  rw [← Scheme.Hom.comp_apply, graphMap_snd]

/-- The graph is the section followed by the open immersion of $U \times_S Y_2$. -/
@[reassoc (attr := simp)]
theorem graphSection_baseChangeInclusion :
    φ.graphSection f₂ w ≫ baseChangeInclusion f₁ f₂ i = graphMap w := by
  apply pullback.hom_ext <;> simp [baseChangeInclusion]

section Stalks

variable [IsOpenImmersion i] [IsOpenImmersion φ] (u : U)

omit [IsOpenImmersion i] [IsOpenImmersion φ] in
/-- The isomorphism from the local ring of $Y_1$ is the one induced by $i$, for the equality of the
first projection of $\gamma(u)$ and $i(u)$. -/
theorem stalkMap_fst_comp_stalkMap_graphMap :
    (pullback.fst f₁ f₂).stalkMap (graphMap w u) ≫ (graphMap w).stalkMap u =
      (Y₁.presheaf.stalkCongr (.of_eq (fst_graphMap_apply w u))).hom ≫ i.stalkMap u :=
  (Scheme.Hom.stalkMap_comp _ _ u).symm.trans
    (Scheme.Hom.stalkMap_congr_hom _ _ (graphMap_fst w) u)

omit [IsOpenImmersion i] [IsOpenImmersion φ] in
/-- The isomorphism from the local ring of $Y_2$ is the one induced by $\phi$, for the equality of
the second projection of $\gamma(u)$ and $\phi(u)$. -/
theorem stalkMap_snd_comp_stalkMap_graphMap :
    (pullback.snd f₁ f₂).stalkMap (graphMap w u) ≫ (graphMap w).stalkMap u =
      (Y₂.presheaf.stalkCongr (.of_eq (snd_graphMap_apply w u))).hom ≫ φ.stalkMap u :=
  (Scheme.Hom.stalkMap_comp _ _ u).symm.trans
    (Scheme.Hom.stalkMap_congr_hom _ _ (graphMap_snd w) u)

omit [IsOpenImmersion φ] in
instance : IsIso ((pullback.fst f₁ f₂).stalkMap (graphMap w u) ≫ (graphMap w).stalkMap u) := by
  rw [stalkMap_fst_comp_stalkMap_graphMap]
  infer_instance

omit [IsOpenImmersion i] in
instance : IsIso ((pullback.snd f₁ f₂).stalkMap (graphMap w u) ≫ (graphMap w).stalkMap u) := by
  rw [stalkMap_snd_comp_stalkMap_graphMap]
  infer_instance

end Stalks

end DCAG.FieldKernels
