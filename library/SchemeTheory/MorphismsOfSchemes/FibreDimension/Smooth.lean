/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/SmoothCurveLocalDimension.lean
StacksFrontier/AlgebraicGeometry/Curves/UniformizerDifferential.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; parts of the files; one statement
for all dimensions; texts, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CommutativeAlgebra.Smooth.StandardSmoothProperties
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import SchemeTheory.MorphismsOfSchemes.Syntomic.FiberDimension
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The dimension of the fibres of a smooth morphism

The fibres of a morphism smooth of relative dimension $n$ have dimension $n$ at each of their
points.

## Main results

* `AlgebraicGeometry.fiberDimensionAt_eq_of_smoothOfRelativeDimension`: the dimension at `x` of the
  fibre through `x`.
* `AlgebraicGeometry.topologicalKrullDimAt_eq_of_smoothOfRelativeDimension`: the dimension at `x` of
  a scheme smooth of relative dimension `n` over a field.
* `AlgebraicGeometry.fiberDimension_eq_of_smoothOfRelativeDimension`: the dimension of a nonempty
  fibre.

## References

* [Stacks Project, Tag 0B9D](https://stacks.math.columbia.edu/tag/0B9D)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- If `f : X ⟶ S` is smooth of relative dimension `n`, then the fibre of `f` through a point `x`
of `X` has dimension `n` at `x`. -/
@[sga "3 VIB 4.4" "special case"]
theorem fiberDimensionAt_eq_of_smoothOfRelativeDimension {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ)
    [SmoothOfRelativeDimension n f] (x : X) :
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = (n : WithBot ℕ∞) := by
  obtain ⟨U, hU, V, hV, hxV, hVU, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := f) x
  let : Algebra Γ(S, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension n Γ(S, U) Γ(X, V) := hstd.toAlgebra
  obtain ⟨ι, σ, _, _, P, hPn⟩ := this.out
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype σ := Fintype.ofFinite σ
  let g : Spec (.of Γ(X, V)) ⟶ Spec (.of Γ(S, U)) :=
    Spec.map (CommRingCat.ofHom (f.appLE U V hVU).hom)
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hcomp : hV.fromSpec ≫ f = g ≫ hU.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU).symm
  let q : Spec (.of Γ(X, V)) := hV.primeIdealOf ⟨x, hxV⟩
  have hq : hV.fromSpec q = x := hV.fromSpec_primeIdealOf ⟨x, hxV⟩
  have : P.toPresentation.IsRelativeGlobalCompleteIntersection :=
    P.isRelativeGlobalCompleteIntersection
  have hdim := fiberDimensionAt_eq_card_sub_card P.toPresentation q
  change _ = ((Nat.card ι - Nat.card σ : ℕ) : WithBot ℕ∞) at hdim
  rw [← hq, ← fiberDimensionAt_eq_of_open_square hV.fromSpec f g hU.fromSpec hcomp q, ← hPn]
  exact hdim

/-- For a morphism to the spectrum of a field, the fibre through `x` and the source have the same
dimension at `x`. -/
theorem topologicalKrullDimAt_fiber_eq {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (x : X) :
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = topologicalKrullDimAt X x := by
  let e : (f ⁻¹' {f x}) ≃ₜ X :=
    (Homeomorph.setCongr (by ext z; simp [Subsingleton.elim (f z) (f x)])).trans
      (Homeomorph.Set.univ X)
  have he : e ((f.fiberHomeo (f x)) (f.asFiber x)) = x := f.fiberι_asFiber x
  simpa only [Homeomorph.trans_apply, he] using topologicalKrullDimAt_eq_of_homeomorph
    ((f.fiberHomeo (f x)).trans e) (f.asFiber x)

/-- A scheme smooth of relative dimension `n` over a field has dimension `n` at every point. -/
theorem topologicalKrullDimAt_eq_of_smoothOfRelativeDimension {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (n : ℕ) [SmoothOfRelativeDimension n f] (x : X) :
    topologicalKrullDimAt X x = (n : WithBot ℕ∞) :=
  (topologicalKrullDimAt_fiber_eq f x).symm.trans
    (fiberDimensionAt_eq_of_smoothOfRelativeDimension f n x)

/-- The fibre of a morphism smooth of relative dimension `n` over a point is smooth of relative
dimension `n` over the residue field. -/
instance smoothOfRelativeDimension_fiberToSpecResidueField {n : ℕ} {X S : Scheme.{u}} (f : X ⟶ S)
    [SmoothOfRelativeDimension n f] (s : S) :
    SmoothOfRelativeDimension n (f.fiberToSpecResidueField s) :=
  (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback
    (IsPullback.of_hasPullback f (S.fromSpecResidueField s)) inferInstance

/-- The fibres of a morphism smooth of relative dimension `n` have dimension `n` at every point. -/
theorem topologicalKrullDimAt_fiber_eq_of_smoothOfRelativeDimension {X S : Scheme.{u}} (f : X ⟶ S)
    (n : ℕ) [SmoothOfRelativeDimension n f] (t : S) (z : f.fiber t) :
    topologicalKrullDimAt (f.fiber t) z = (n : WithBot ℕ∞) :=
  topologicalKrullDimAt_eq_of_smoothOfRelativeDimension (k := S.residueField t)
    (f.fiberToSpecResidueField t) n z

/-- A nonempty fibre of a morphism smooth of relative dimension `n` has dimension `n`. -/
theorem fiberDimension_eq_of_smoothOfRelativeDimension {X S : Scheme.{u}} (n : ℕ) (f : X ⟶ S)
    [SmoothOfRelativeDimension n f] (t : S) [Nonempty (f.fiber t)] :
    topologicalKrullDim (f.fiber t) = (n : WithBot ℕ∞) := by
  rw [TopologicalSpace.topologicalKrullDim_eq_iSup_topologicalKrullDimAt,
    iSup_congr (topologicalKrullDimAt_fiber_eq_of_smoothOfRelativeDimension f n t), iSup_const]

end AlgebraicGeometry

end
