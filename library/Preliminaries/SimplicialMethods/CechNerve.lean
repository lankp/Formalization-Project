/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicTopology/CechNerve.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.IntervalCases

/-!
# Augmentations and morphisms into Čech nerves

Augmentations of simplicial objects, morphisms into the Čech nerve of a morphism, and the canonical
morphism from an augmented simplicial object to a Čech nerve.
-/

/-!
## Augmentations of a simplicial object are morphisms out of degree zero

Let `C` be a category, `X` an object of `C` and `U` a simplicial object of `C`. An augmentation
`ε : U ⟶ X` of `U` towards `X` is a morphism from `U` into the constant simplicial object on
`X` ([Stacks, Tag 018G]). Such an ε is the same thing as a single morphism
`ε₀ : U_0 ⟶ X` satisfying the one equation `ε₀ ∘ d^1_0 = ε₀ ∘ d^1_1`: every augmentation
restricts to such an `ε₀` in degree `0`, and conversely every such `ε₀` is the degree `0`
component of exactly one augmentation, namely the one with `ε_n = ε₀ ∘ U(α)` for any
`α : ⦋0⦌ ⟶ ⦋n⦌`.

Uniqueness holds without that equation: naturality of an augmentation `ε` at
`(SimplexCategory.const ⦋0⦌ i 0).op` expresses `ε.app (op i)` as
`U(const ⦋0⦌ i 0) ≫ ε.app (op ⦋0⦌)`, because every face and degeneracy of the constant
simplicial object is `𝟙 X`. The same naturality at `(SimplexCategory.δ 0).op` and
`(SimplexCategory.δ 1).op` identifies both `U.δ 0 ≫ ε₀` and `U.δ 1 ≫ ε₀` with `ε.app (op ⦋1⦌)`,
which gives the equation. Conversely the equation propagates from the two face maps `U_1 ⟶ U_0`
to all pairs of vertices: any `a : Fin (i.len + 1)` is the image of `1` under
`SimplexCategory.mkOfLe 0 a : ⦋1⦌ ⟶ i`, whose composites with `δ 1` and `δ 0` are the constant
maps at `0` and at `a`.

### Main results

* `CategoryTheory.SimplicialObject.existsUnique_hom_const_app_zero_eq_iff`: a morphism
  `ε₀ : U_0 ⟶ X` is the degree `0` component of a unique morphism `U ⟶ (const C).obj X` if and
  only if `U.δ 0 ≫ ε₀ = U.δ 1 ≫ ε₀`.

### References

* [Stacks, Tag 018H](https://stacks.math.columbia.edu/tag/018H)
-/

/-!
## Morphisms into the Čech nerve of a morphism

Let `C` be a category with fibred products and let `f : Y ⟶ X` be a morphism of `C`. Let `U` be
the Čech nerve `f.cechNerve` of `f` (Mathlib's `Arrow.cechNerve`), the simplicial object whose
`n`-th term is the `(n + 1)`-fold fibred product `Y ×_X Y ×_X ⋯ ×_X Y`. For every simplicial
object `V` of `C` there are bijections
`Mor(V, U) = Mor(sk₁ V, sk₁ U) = {g₀ : V₀ ⟶ Y | f ∘ g₀ ∘ d¹₀ = f ∘ g₀ ∘ d¹₁}`, and in particular
`U = cosk₁ sk₁ U`.

Here `sk₁` is `SimplicialObject.truncation 1`, restriction along `Δ_{≤1} ↪ Δ`; `cosk₁` is
`SimplicialObject.cosk 1`, the right Kan extension along that inclusion; and `d¹₀, d¹₁ : V₁ ⟶ V₀`
are `V.δ (0 : Fin 2)` and `V.δ (1 : Fin 2)`.

### Main definitions

* `HasCechPullbacks`: the wide pullbacks `Y ×_X ⋯ ×_X Y` of `Fin (n + 1)` copies of `f`, that is
  the terms of the Čech nerve of `f`, all exist.
* `HasCosk₁`: every `1`-truncated simplicial object of `C` has a right Kan extension along
  `(SimplexCategory.Truncated.inclusion 1).op`.
* `π₀`: the projection `U₀ ⟶ Y` out of the degree-`0` term of the Čech nerve.
* `tr0`: the object `[0]` of `SimplexCategory.Truncated 1`.
* `truncationHomEquiv`: morphisms `sk₁ V ⟶ sk₁ W` as natural transformations between the
  restrictions of `V` and `W` along `(SimplexCategory.Truncated.inclusion 1).op`.
* `deg0Component`: the degree-`0` component `V₀ ⟶ Y` of a morphism `sk₁ V ⟶ sk₁ U`.
* `cechNerveIsPointwiseRanAt`: at each object `op [m]` of `Δᵒᵖ`, the canonical cone with apex
  `U_m` over the `1`-truncated comma diagram is a limit cone.
* `cechNerveIsoCosk`: the isomorphism `U ≅ cosk₁ (sk₁ U)` given by the adjunction unit.

### Main results

* `cechNerve_isRightKanExtension`: `U` is the right Kan extension of its own `1`-truncation
  along `(SimplexCategory.Truncated.inclusion 1).op`, with the identity comparison map.
* `truncation_bijective_into_cechNerve`: `g ↦ sk₁ g` is a bijection
  `Mor(V, U) → Mor(sk₁ V, sk₁ U)`.
* `truncated_mor_equiv_setOf`: taking the degree-`0` component is a bijection from
  `Mor(sk₁ V, sk₁ U)` onto the morphisms `g₀ : V₀ ⟶ Y` with
  `V.δ 0 ≫ g₀ ≫ f = V.δ 1 ≫ g₀ ≫ f`.
* `cechNerve_isCoskeletal`: the unit `U ⟶ cosk₁ (sk₁ U)` is an isomorphism.

### References

* [Stacks, Tag 018I](https://stacks.math.columbia.edu/tag/018I)
-/

section

@[expose] public section

open CategoryTheory SimplicialObject Limits Opposite

namespace CategoryTheory.Arrow

universe v u

variable {C : Type u} [Category.{v} C]

/-- The functor `(SimplexCategory.Truncated.inclusion 1).op : Δ_{≤1}ᵒᵖ ⥤ Δᵒᵖ`. -/
local notation "L₁" => Functor.op (SimplexCategory.Truncated.inclusion 1)

end CategoryTheory.Arrow

end

end

/-!
## The canonical morphism from an augmented simplicial object to a Čech nerve

Let `C` be a category with fibre products, let `V` be a simplicial object of `C` and let
`ε : V ⟶ X` be an augmentation of `V` towards an object `X` of `C` ([Stacks, Tag 018G]), with
degree `0` component `ε₀ : V_0 ⟶ X`. Let `U` be the simplicial object whose `n`th term is the
`(n + 1)`-fold fibre product `V_0 ×_X ⋯ ×_X V_0`, i.e. the Čech nerve of `ε₀`
([Stacks, Example 016E]). Then there is a canonical morphism `V ⟶ U`: its `n`th component is
`(V(α_0), …, V(α_n)) : V_n ⟶ V_0 ×_X ⋯ ×_X V_0`, where `α_i : ⦋0⦌ ⟶ ⦋n⦌` picks out the vertex `i`,
the required compatibility over `X` holding because `ε` is an augmentation ([Stacks, Tag 018H]),
and it is the unique morphism `V ⟶ U` which is the identity of `V_0` in degree `0`
([Stacks, Tag 018I]).

### References

* [Stacks, Tag 018J](https://stacks.math.columbia.edu/tag/018J)
-/
