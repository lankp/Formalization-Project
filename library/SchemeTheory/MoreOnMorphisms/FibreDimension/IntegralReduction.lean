/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FibreDimension/IntegralReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Defs
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.GenericFibre
public import SchemeTheory.MoreOnMorphisms.SourceMap
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.Schemes.Reduction

/-!
# Reduction of Stacks 053R to the case of integral schemes

The first paragraph of the proof of Stacks 053R replaces `f : X ⟶ S` by the induced morphism
`X_red ⟶ S_red` of reductions: the inverse image of a locally principal closed subscheme is
locally principal (Stacks 053P), a morphism from a reduced scheme factors through the reduction
of its target (Stacks 0356), and an irreducible reduced scheme is integral (Stacks 01ON, in
Mathlib as `AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced`). This file carries
out that replacement.

Both `X_red ⟶ X` and `S_red ⟶ S` are surjective closed immersions, hence homeomorphisms on
points, so every hypothesis of Stacks 053R and its conclusion transport across the square

```
X_red ⟶ X
  |        |
  v        v
S_red ⟶ S
```

The transport of the conclusion is an *equivalence*, not merely an implication: the two fibres
are homeomorphic by a homeomorphism matching the two supports, so the reduction step neither
weakens nor strengthens the assertion. That is
`DCAG.Divisors.fiber_support_eq_union_irreducibleComponents_reduction_iff`, and it is what
makes `DCAG.Divisors.fiber_support_eq_union_irreducibleComponents_of_isIntegral` a genuine
reduction rather than a vacuous implication.

## Main definitions

* `AlgebraicGeometry.Scheme.reductionHomeo`: the homeomorphism `X_red ≃ₜ X`.
* `AlgebraicGeometry.Scheme.reductionMap`: the morphism `X_red ⟶ S_red` induced by `f : X ⟶ S`.

## Main results

* `AlgebraicGeometry.Scheme.isHomeomorph_reductionι`: `X_red ⟶ X` is a homeomorphism on points.
* `AlgebraicGeometry.Scheme.isIntegral_reduction`: the reduction of an irreducible scheme is
  integral.
* `AlgebraicGeometry.Scheme.reductionMap_apply`, and the instances
  `AlgebraicGeometry.Scheme.isDominant_reductionMap` and
  `AlgebraicGeometry.Scheme.locallyOfFiniteType_reductionMap`: dominance and local finite type
  pass to the morphism of reductions.

## Implementation notes

No declaration in this file carries a `@[stacks 053R]` attribute: the main result is a
*conditional* statement — it assumes the conclusion of Stacks 053R for integral source and target
— and a conditional statement is not a proof of the tag, however much of the source's argument it
reproduces. Its hypothesis is discharged in
`StacksFrontier.AlgebraicGeometry.FibreDimension.GeneralCase`, where the two combine into
`DCAG.Divisors.fiber_support_eq_union_irreducibleComponents_general`, the general case of the
tag.

`AlgebraicGeometry.fiberHomeoOfSquare` takes the left-hand map of the square as a `Homeomorph`
rather than as a morphism of schemes together with `IsHomeomorph`, because that is what
`Homeomorph.subtype` consumes; the morphism of schemes enters only through the commutativity
hypothesis, which is stated pointwise. The right-hand map is only required to be injective,
which is all that identifies the two set-theoretic fibres.

The point `s` of `S` over which the fibre is taken is *not* an argument of the reduction theorem's
transport step: instead `AlgebraicGeometry.Scheme.surjective_reductionι` produces a point of
`S_red` above it and the equation is substituted away, so that the fibre comparison can be used
at the type it has rather than transported along an equality of base points.

## References

* [Stacks Project, Tag 053R](https://stacks.math.columbia.edu/tag/053R)
* [Stacks Project, Tag 053P](https://stacks.math.columbia.edu/tag/053P)
* [Stacks Project, Tag 0356](https://stacks.math.columbia.edu/tag/0356)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

/-- The preimage of a dense set under a homeomorphism is dense. -/
public theorem Homeomorph.dense_preimage {α : Type*} {β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (e : α ≃ₜ β) {s : Set β} (hs : Dense s) : Dense (e ⁻¹' s) := by
  rw [dense_iff_closure_eq, ← e.preimage_closure, hs.closure_eq, Set.preimage_univ]

namespace AlgebraicGeometry

/-! ### Fibres across a square of schemes with homeomorphic sources -/

namespace Scheme

/-! ### The reduction as a homeomorphism -/

/-- `X_red ⟶ X` is a homeomorphism on points: it is a closed immersion, hence a closed
embedding, and it is surjective. -/
public theorem isHomeomorph_reductionι (X : Scheme.{u}) : IsHomeomorph X.reductionι.base :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨(Scheme.Hom.isClosedEmbedding X.reductionι).isEmbedding, X.surjective_reductionι⟩

/-- The homeomorphism `X_red ≃ₜ X` underlying the closed immersion `X_red ⟶ X`. -/
public noncomputable def reductionHomeo (X : Scheme.{u}) : X.reduction ≃ₜ X :=
  (isHomeomorph_reductionι X).homeomorph

/-- The homeomorphism `X_red ≃ₜ X` acts on points as the closed immersion `X_red ⟶ X`. -/
@[simp]
public theorem reductionHomeo_apply (X : Scheme.{u}) (x : X.reduction) :
    reductionHomeo X x = X.reductionι x := rfl

/-- The closed immersion `X_red ⟶ X` is injective on points. -/
public theorem injective_reductionι (X : Scheme.{u}) : Function.Injective X.reductionι.base :=
  (isHomeomorph_reductionι X).bijective.injective

/-- The closed immersion `X_red ⟶ X` is dominant, being surjective on points. -/
public instance isDominant_reductionι (X : Scheme.{u}) : IsDominant X.reductionι :=
  (isDominant_iff X.reductionι).mpr X.surjective_reductionι.denseRange

/-- The reduction of an irreducible scheme is irreducible, being homeomorphic to it. -/
public instance irreducibleSpace_reduction (X : Scheme.{u}) [IrreducibleSpace X] :
    IrreducibleSpace X.reduction :=
  (reductionHomeo X).irreducibleSpace_iff.mpr ‹_›

/-- **Stacks 01ON for the reduction.** The reduction of an irreducible scheme is integral: it is
reduced by construction and irreducible because `X_red ⟶ X` is a homeomorphism. -/
public instance isIntegral_reduction (X : Scheme.{u}) [IrreducibleSpace X] :
    IsIntegral X.reduction :=
  isIntegral_of_irreducibleSpace_of_isReduced X.reduction

/-! ### The morphism of reductions induced by a morphism -/

/-- The morphism `X_red ⟶ S_red` induced by `f : X ⟶ S`: the composite `X_red ⟶ X ⟶ S` has
reduced source, so it factors uniquely through `S_red` by Stacks 0356. -/
@[ega "I 5.1.5"]
public noncomputable def reductionMap {X S : Scheme.{u}} (f : X ⟶ S) :
    X.reduction ⟶ S.reduction :=
  (Scheme.existsUnique_lift_nilradical_subschemeι (X.reductionι ≫ f)).exists.choose

/-- The defining square of the morphism of reductions. -/
@[reassoc]
public theorem reductionMap_comp_reductionι {X S : Scheme.{u}} (f : X ⟶ S) :
    reductionMap f ≫ S.reductionι = X.reductionι ≫ f :=
  (Scheme.existsUnique_lift_nilradical_subschemeι (X.reductionι ≫ f)).exists.choose_spec

/-- On points, the morphism of reductions is `f` transported along `X_red ⟶ X` and `S_red ⟶ S`. -/
public theorem reductionMap_apply {X S : Scheme.{u}} (f : X ⟶ S) (x : X.reduction) :
    S.reductionι (reductionMap f x) = f (X.reductionι x) := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, reductionMap_comp_reductionι]

/-- The morphism of reductions induced by a morphism locally of finite type is locally of finite
type. -/
public instance locallyOfFiniteType_reductionMap {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] : LocallyOfFiniteType (reductionMap f) :=
  have : LocallyOfFiniteType (reductionMap f ≫ S.reductionι) := by
    rw [reductionMap_comp_reductionι]; infer_instance
  locallyOfFiniteType_of_comp (reductionMap f) S.reductionι

/-- The morphism of reductions induced by a dominant morphism is dominant. -/
public instance isDominant_reductionMap {X S : Scheme.{u}} (f : X ⟶ S) [IsDominant f] :
    IsDominant (reductionMap f) := by
  rw [isDominant_iff, DenseRange]
  have hrange : Set.range (reductionMap f).base = reductionHomeo S ⁻¹' Set.range f.base := by
    ext t
    simp only [Set.mem_range, Set.mem_preimage, reductionHomeo_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨X.reductionι x, (reductionMap_apply f x).symm⟩
    · rintro ⟨x, hx⟩
      obtain ⟨x', rfl⟩ := X.surjective_reductionι x
      exact ⟨x', S.injective_reductionι ((reductionMap_apply f x').trans hx)⟩
  rw [hrange]
  exact (reductionHomeo S).dense_preimage ((isDominant_iff f).mp ‹_›)

end Scheme

end AlgebraicGeometry

end
