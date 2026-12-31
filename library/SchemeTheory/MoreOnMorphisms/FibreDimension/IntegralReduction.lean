/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FibreDimension/IntegralReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MoreOnMorphisms.SourceMap
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.GenericFibre
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.Schemes.Reduction
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The morphism of reductions

## Main definitions

* `AlgebraicGeometry.Scheme.reductionHomeo`: the homeomorphism from the reduction of `X` to `X`.
* `AlgebraicGeometry.Scheme.reductionMap`: the morphism of reductions induced by a morphism `f`.

## Main results

* `AlgebraicGeometry.Scheme.isIntegral_reduction`: the reduction of an irreducible scheme is
  integral.
* `AlgebraicGeometry.Scheme.isDominant_reductionMap`,
  `AlgebraicGeometry.Scheme.locallyOfFiniteType_reductionMap`: if `f` is dominant, or locally of
  finite type, then so is the morphism of reductions.

## References

* [Stacks Project, Tag 0356](https://stacks.math.columbia.edu/tag/0356)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

/-- The inverse image of a dense subset under a homeomorphism is dense. -/
public theorem Homeomorph.dense_preimage {α : Type*} {β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (e : α ≃ₜ β) {s : Set β} (hs : Dense s) : Dense (e ⁻¹' s) := by
  rw [dense_iff_closure_eq, ← e.preimage_closure, hs.closure_eq, Set.preimage_univ]

namespace AlgebraicGeometry

namespace Scheme

/-- The inclusion of the reduction is a homeomorphism. -/
public theorem isHomeomorph_reductionι (X : Scheme.{u}) : IsHomeomorph X.reductionι.base :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨(Scheme.Hom.isClosedEmbedding X.reductionι).isEmbedding, X.surjective_reductionι⟩

/-- The homeomorphism from the reduction of `X` to `X`. -/
public noncomputable def reductionHomeo (X : Scheme.{u}) : X.reduction ≃ₜ X :=
  (isHomeomorph_reductionι X).homeomorph

/-- The homeomorphism `reductionHomeo X` is the inclusion of the reduction. -/
@[simp]
public theorem reductionHomeo_apply (X : Scheme.{u}) (x : X.reduction) :
    reductionHomeo X x = X.reductionι x := rfl

/-- The inclusion of the reduction is dominant. -/
public instance isDominant_reductionι (X : Scheme.{u}) : IsDominant X.reductionι :=
  (isDominant_iff X.reductionι).mpr X.surjective_reductionι.denseRange

/-- The reduction of an irreducible scheme is irreducible. -/
public instance irreducibleSpace_reduction (X : Scheme.{u}) [IrreducibleSpace X] :
    IrreducibleSpace X.reduction :=
  (reductionHomeo X).irreducibleSpace_iff.mpr ‹_›

/-- The reduction of an irreducible scheme is integral. -/
public instance isIntegral_reduction (X : Scheme.{u}) [IrreducibleSpace X] :
    IsIntegral X.reduction :=
  isIntegral_of_irreducibleSpace_of_isReduced X.reduction

/-- The morphism of reductions induced by a morphism `f : X ⟶ S`. -/
@[ega "I 5.1.5"]
public noncomputable def reductionMap {X S : Scheme.{u}} (f : X ⟶ S) :
    X.reduction ⟶ S.reduction :=
  (Scheme.existsUnique_lift_nilradical_subschemeι (X.reductionι ≫ f)).exists.choose

/-- The morphism of reductions commutes with `f` and the inclusions of the reductions. -/
@[reassoc]
public theorem reductionMap_comp_reductionι {X S : Scheme.{u}} (f : X ⟶ S) :
    reductionMap f ≫ S.reductionι = X.reductionι ≫ f :=
  (Scheme.existsUnique_lift_nilradical_subschemeι (X.reductionι ≫ f)).exists.choose_spec

/-- The morphism of reductions commutes with `f` and the inclusions of the reductions, on points. -/
public theorem reductionMap_apply {X S : Scheme.{u}} (f : X ⟶ S) (x : X.reduction) :
    S.reductionι (reductionMap f x) = f (X.reductionι x) := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, reductionMap_comp_reductionι]

/-- If `f` is locally of finite type, then so is the morphism of reductions. -/
public instance locallyOfFiniteType_reductionMap {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] : LocallyOfFiniteType (reductionMap f) :=
  have : LocallyOfFiniteType (reductionMap f ≫ S.reductionι) := by
    rw [reductionMap_comp_reductionι]; infer_instance
  locallyOfFiniteType_of_comp (reductionMap f) S.reductionι

/-- If `f` is dominant, then so is the morphism of reductions. -/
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
      exact ⟨x', (reductionHomeo S).injective ((reductionMap_apply f x').trans hx)⟩
  rw [hrange]
  exact (reductionHomeo S).dense_preimage ((isDominant_iff f).mp ‹_›)

end Scheme

end AlgebraicGeometry
