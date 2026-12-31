/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Automorphisms/IntegralCurveReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Order.Cover
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.KrullDimension
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import SchemeTheory.Varieties.Defs.Dimension.ClosedPoint
public import SchemeTheory.Varieties.Defs.Dimension.ImmediateSpecialization
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced
public import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen

/-!
# Reducing a pointwise trivial endomorphism to integral curves

Let `X` be a reduced scheme locally of finite type over a field `k` and let `f : X ⟶ X` be an
automorphism over `k` fixing every point of the underlying topological space. This file provides
the two devissage steps which cut the verification of `f = 𝟙 X` down to one-dimensional integral
affine pieces.

The first step restricts `f` to the reduced induced structure on each irreducible component:
those closed subschemes are integral, they are stable under `f`, their union is all of `X`, and
an endomorphism of a reduced scheme which is the identity on a dense set of points of a cover is
the identity. The second step, for `X` itself integral, restricts `f` to the reduced induced
structure on integral closed subsets of dimension one through each closed point: the closed
points are dense, and in positive dimension every closed point is covered by such a curve by
taking an irreducible closed subset covering it in the specialization order.

## Main results

* `AlgebraicGeometry.exists_integral_closed_curve`: through every closed point of an integral
  Noetherian scheme of positive dimension locally of finite type over a field there is an
  integral closed subscheme of dimension one.

## Implementation notes

The reduced induced closed subscheme structure on a closed subset `Z` is the subscheme cut out by
`AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal Z`; its reducedness and its underlying
set are `AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal` and
`AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι_vanishingIdeal`. A curve is recorded by
the equation `topologicalKrullDim = 1` rather than by a bundled structure, and dimension one at a
closed point is read off from the local ring through the dimension formula.

The two reductions take the case they reduce to as a universally quantified hypothesis, so they
are statements about *all* integral schemes (resp. all integral affine curves) over `k` rather
than about a fixed one; this is what lets them be applied to the subschemes produced along the
way.

## References

* [Stacks Project, Tag 0G05](https://stacks.math.columbia.edu/tag/0G05)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The reduced induced closed subscheme on an irreducible closed subset is integral. -/
private lemma isIntegral_vanishingIdeal_subscheme {X : Scheme.{u}} {Z : Closeds X}
    (hZ : IsIrreducible (Z : Set X)) :
    IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  have : IrreducibleSpace (Scheme.IdealSheafData.vanishingIdeal Z).subscheme :=
    Scheme.IdealSheafData.irreducibleSpace_subscheme X _
      ((Scheme.IdealSheafData.range_subschemeι_vanishingIdeal Z).symm ▸ hZ)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- In a Noetherian irreducible space of positive dimension, every closed point is covered, in the
order on irreducible closed subsets, by some irreducible closed subset. -/
private lemma exists_covBy_singleton {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    [IrreducibleSpace X] (x : X) (hx : IsClosed ({x} : Set X))
    (hdim : 0 < topologicalKrullDim X) :
    ∃ Z : IrreducibleCloseds X,
      (⟨{x}, isIrreducible_singleton, hx⟩ : IrreducibleCloseds X) ⋖ Z := by
  have : WellFoundedLT (IrreducibleCloseds X) :=
    InvImage.wf (fun Z : IrreducibleCloseds X ↦ (⟨Z, Z.isClosed⟩ : Closeds X)) wellFounded_lt
  apply exists_covBy_of_wellFoundedLT
  intro hmax
  have hsubset : (Set.univ : Set X) ⊆ {x} :=
    hmax (show _ ≤ (⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩ :
      IrreducibleCloseds X) from Set.subset_univ _)
  have : Subsingleton X :=
    ⟨fun y z ↦ (hsubset (Set.mem_univ y)).trans (hsubset (Set.mem_univ z)).symm⟩
  exact (not_le_of_gt hdim) (topologicalKrullDim_zero_of_discreteTopology X)

/-- If a sober irreducible space embeds as a closed subset `Z` covering the closure of a point `x`
of it, then `x` is an immediate specialization of the generic point. -/
private lemma isImmediateSpecialization_of_covBy {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T0Space Y] [QuasiSober Y] [IrreducibleSpace Y] (i : Y → X)
    (hi : Topology.IsClosedEmbedding i) (Z : IrreducibleCloseds X) (hrange : Set.range i = Z)
    (x : Y) (hx : IsClosed ({i x} : Set X))
    (hcov : (⟨{i x}, isIrreducible_singleton, hx⟩ : IrreducibleCloseds X) ⋖ Z) :
    IsImmediateSpecialization (genericPoint Y) x := by
  have hgeneric : closure ({i (genericPoint Y)} : Set X) = Z := by
    simpa only [Set.image_univ, hrange, Z.isClosed.closure_eq] using
      ((genericPoint_spec Y).image hi.continuous).def
  refine ⟨(genericPoint_spec Y).specializes trivial, ?_, ?_⟩
  · intro heq
    apply hcov.ne
    apply IrreducibleCloseds.ext
    simpa only [heq, hx.closure_eq, IrreducibleCloseds.coe_mk] using hgeneric
  · intro y _ hyx
    let W : IrreducibleCloseds X :=
      ⟨closure {i y}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hle : (⟨{i x}, isIrreducible_singleton, hx⟩ : IrreducibleCloseds X) ≤ W :=
      Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp (hyx.map hi.continuous))
    have hleZ : W ≤ Z :=
      closure_minimal (Set.singleton_subset_iff.mpr (hrange ▸ Set.mem_range_self y)) Z.isClosed
    rcases hcov.eq_or_eq hle hleZ with hW | hW
    · right
      apply hi.injective
      have hm : i y ∈ W := subset_closure (Set.mem_singleton _)
      rwa [hW] at hm
    · left
      apply IsGenericPoint.eq _ (genericPoint_spec Y)
      rw [isGenericPoint_def, hi.isEmbedding.closure_eq_preimage_closure_image,
        Set.image_singleton]
      change i ⁻¹' (W : Set X) = Set.univ
      rw [hW, ← hrange]
      simp

/-- Through every closed point of an integral Noetherian scheme of positive dimension locally of
finite type over a field there is a closed subset whose reduced induced structure is an integral
scheme of dimension one. -/
theorem exists_integral_closed_curve {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    [IsNoetherian X] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (x : X)
    (hx : IsClosed ({x} : Set X)) (hdim : 0 < topologicalKrullDim X) :
    ∃ Z : Closeds X,
      IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z).subscheme ∧
      topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal Z).subscheme = 1 ∧ x ∈ Z := by
  obtain ⟨Z, hZ⟩ := exists_covBy_singleton x hx hdim
  let Zc : Closeds X := ⟨Z, Z.isClosed⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Zc
  have : IsIntegral I.subscheme := isIntegral_vanishingIdeal_subscheme Z.isIrreducible
  have hrange : Set.range I.subschemeι = Z :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal Zc
  obtain ⟨y, hy⟩ : x ∈ Set.range I.subschemeι := hrange ▸ hZ.le (Set.mem_singleton _)
  have hyclosed : IsClosed ({y} : Set I.subscheme) := by
    convert hx.preimage I.subschemeι.continuous using 1
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ← hy,
      I.subschemeι.isClosedEmbedding.injective.eq_iff]
  have himmediate : IsImmediateSpecialization (genericPoint I.subscheme) y :=
    isImmediateSpecialization_of_covBy I.subschemeι I.subschemeι.isClosedEmbedding Z hrange y
      (by simpa only [hy] using hx) (by simpa only [hy] using hZ)
  refine ⟨Zc, inferInstance, ?_, hZ.le (Set.mem_singleton _)⟩
  rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k I.subscheme
      (I.subschemeι ≫ p) y,
    topologicalKrullDimAt_eq_krullDimOfRing_stalk k I.subscheme (I.subschemeι ≫ p) y hyclosed,
    krullDimOfRing_stalk_eq_add_one_of_isImmediateSpecialization k I.subscheme
      (I.subschemeι ≫ p) _ y himmediate (Or.inl inferInstance)]
  change ringKrullDim I.subscheme.functionField + 1 = 1
  rw [ringKrullDim_eq_zero_of_isField (Field.toIsField _), zero_add]

end AlgebraicGeometry

end
