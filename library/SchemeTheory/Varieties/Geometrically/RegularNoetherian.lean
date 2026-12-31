/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/RegularNoetherian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.CommutativeAlgebra.Noetherian.TensorProduct
public import Preliminaries.Tags.StacksAttribute

/-!
# Locally Noetherian schemes after a field extension

A scheme over a field is locally Noetherian if and only if its base change along a finitely
generated field extension is.

## Main results

* `AlgebraicGeometry.isLocallyNoetherian_baseChange_iff`: the statement above.

## References

* [Stacks Project, Tag 038R](https://stacks.math.columbia.edu/tag/038R)
-/

@[expose] public section

open CategoryTheory Limits CommRingCat

namespace AlgebraicGeometry

open scoped TensorProduct

universe u

/-- An affine scheme over `k` is locally Noetherian if and only if its base change along a finitely
generated field extension is. -/
private lemma isLocallyNoetherian_Spec_baseChange_iff
    (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [Algebra.EssFiniteType k k']
    (U : CommRingCat.{u}) (f : Spec U ⟶ Spec (.of k)) :
    IsLocallyNoetherian (Spec U) ↔
      IsLocallyNoetherian (pullback f (Spec.map (ofHom (algebraMap k k')))) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  algebraize [φ.hom]
  let e := pullbackSpecIso k U k'
  refine isLocallyNoetherian_Spec.trans ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have : IsNoetherianRing (k' ⊗[k] U) :=
      isNoetherianRing_tensorProduct_of_fg
        k U k' (IntermediateField.fg_top k k')
    have : IsNoetherianRing (U ⊗[k] k') :=
      isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm k k' U).toRingEquiv
    exact isLocallyNoetherian_of_isOpenImmersion e.hom
  · have h : IsLocallyNoetherian (Spec (.of (U ⊗[k] k'))) :=
      isLocallyNoetherian_of_isOpenImmersion e.inv
    exact RingHom.FaithfullyFlat.isNoetherianRing (algebraMap U (U ⊗[k] k'))
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance) (isLocallyNoetherian_Spec.mp h)

/-- A scheme over a field is locally Noetherian if and only if its base change along a finitely
generated field extension is. -/
@[stacks 038R, ega "IV 4.7.3" "(i)", ega "IV 6.7.1" "k'/k finitely generated"]
theorem isLocallyNoetherian_baseChange_iff
    (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    [Algebra.EssFiniteType k k']
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) :
    IsLocallyNoetherian X ↔
      IsLocallyNoetherian
        (pullback f (Spec.map (ofHom (algebraMap k k')))) := by
  rw [isLocallyNoetherian_iff_openCover X.affineOpenCover.openCover,
    isLocallyNoetherian_iff_openCover (X.affineOpenCover.openCover.pullbackCoverOfLeft f _)]
  exact forall_congr' fun i ↦ isLocallyNoetherian_Spec_baseChange_iff k k' _
    (X.affineOpenCover.openCover.f i ≫ f)

end AlgebraicGeometry
