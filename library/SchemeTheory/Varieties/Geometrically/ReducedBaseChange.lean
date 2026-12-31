/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ReducedBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Preliminaries.Fields.Flat.FaithfullyFlat.Basic
public import SchemeTheory.Varieties.Geometrically.BaseChange
public import SchemeTheory.Varieties.Geometrically.ReducedPurelyInseparable
import Preliminaries.Tags.EgaSgaAttribute
import SchemeTheory.Divisors.InvertiblePullbackFlat.Stalks

/-!
# Geometric reducedness after a field extension

A scheme over a field is geometrically reduced, at a point or everywhere, if and only if its base
change along a field extension is.

## Main results

* `AlgebraicGeometry.isGeometricallyReducedAt_iff_baseChange_fieldExtension`: the statement at a
  point.
* `AlgebraicGeometry.geometricallyReduced_iff_baseChange_fieldExtension`: the global statement.

## References

* [Stacks Project, Tag 0384](https://stacks.math.columbia.edu/tag/0384)
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- If `p` is flat and the local ring at `x` is reduced, then so is the local ring at `p x`. -/
private lemma isReduced_stalk_of_flat {X Y : Scheme.{u}} (p : X ⟶ Y)
    [Flat p] (x : X) (y : Y) (hxy : p x = y) [_root_.IsReduced (X.presheaf.stalk x)] :
    _root_.IsReduced (Y.presheaf.stalk y) := by
  subst hxy
  exact isReduced_of_injective _ (Flat.faithfullyFlat_stalkMap p x).injective

/-- The local ring at a point where a scheme is geometrically reduced is reduced. -/
private lemma isReduced_stalk_of_isGeometricallyReducedAt
    (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (x : X)
    (h : IsGeometricallyReducedAt f x) :
    _root_.IsReduced (X.presheaf.stalk x) := by
  let g : Spec (.of k) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k k))
  obtain ⟨z, hz⟩ := (pullback.fst f g).surjective x
  have : _root_.IsReduced ((pullback f g).presheaf.stalk z) := h k z hz
  exact isReduced_stalk_of_flat (pullback.fst f g) z x hz

/-- If a scheme is geometrically reduced at `x`, then its base change along a field extension is
geometrically reduced at every point above `x`. -/
private lemma isGeometricallyReducedAt_baseChange_of_isGeometricallyReducedAt
    (k k' : Type u) [Field k] [Field k'] [Algebra k k'] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (x : X)
    (x' : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k k'))) : Scheme))
    (hx' : pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k k'))) x' = x)
    (h : IsGeometricallyReducedAt f x) :
    IsGeometricallyReducedAt
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k k')))) x' := by
  let φ : Spec (.of k') ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k k'))
  intro K _ _ _ z hz
  let : Algebra k K := ((algebraMap k' K).comp (algebraMap k k')).toAlgebra
  have : IsScalarTower k k' K := .of_algebraMap_eq' rfl
  let χ : Spec (.of K) ⟶ Spec (.of k') :=
    Spec.map (CommRingCat.ofHom (algebraMap k' K))
  let μ : Spec (.of K) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hcomp : χ ≫ φ = μ := specMap_algebraMap_comp k k' K
  let e := iteratedBaseChangeIso f φ χ μ hcomp
  have : _root_.IsReduced ((pullback f μ).presheaf.stalk (e.hom z)) := by
    apply h K (e.hom z)
    rw [← hx', ← hz]
    exact congrArg (fun g ↦ g.base.hom z) (iteratedBaseChangeIso_fst f φ χ μ hcomp)
  exact isReduced_of_injective _
    (asIso (e.hom.stalkMap z)).commRingCatIsoToRingEquiv.symm.injective

/-- Let `k` be perfect. If the base change along `k → k'` is geometrically reduced at a point above
`x`, then the scheme is geometrically reduced at `x`. -/
private lemma isGeometricallyReducedAt_of_baseChange_of_perfectField
    (k k' : Type u) [Field k] [PerfectField k] [Field k'] [Algebra k k'] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (x : X)
    (x' : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k k'))) : Scheme))
    (hx' : pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k k'))) x' = x)
    (h : IsGeometricallyReducedAt
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k k')))) x') :
    IsGeometricallyReducedAt f x := by
  let φ : Spec (.of k') ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k k'))
  have : _root_.IsReduced ((pullback f φ).presheaf.stalk x') :=
    isReduced_stalk_of_isGeometricallyReducedAt k' (pullback.snd f φ) x' h
  have : _root_.IsReduced (X.presheaf.stalk x) :=
    isReduced_stalk_of_flat (pullback.fst f φ) x' x hx'
  exact isGeometricallyReducedAt_of_isReduced f x

/-- Let `k` have positive characteristic. If the base change along `k → k'` is geometrically
reduced at a point above `x`, then the scheme is geometrically reduced at `x`. -/
private lemma isGeometricallyReducedAt_of_baseChange_of_charP
    (k k' : Type u) [Field k] [Field k'] [Algebra k k'] (p : ℕ) [CharP k p] (hp : p ≠ 0)
    {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (x : X)
    (x' : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k k'))) : Scheme))
    (hx' : pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k k'))) x' = x)
    (h : IsGeometricallyReducedAt
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k k')))) x') :
    IsGeometricallyReducedAt f x := by
  apply ((isGeometricallyReducedAt_tfae p hp f x).out 2 1).mp
  intro K _ _ _ _ ψ y hy
  have : UniversallyInjective ψ := universallyInjective_specMap_of_isPurelyInseparable k K
  obtain ⟨M, _, _, _, _, _, _⟩ := exists_common_extension k k' K
  let χ : Spec (.of M) ⟶ Spec (.of k') := Spec.map (CommRingCat.ofHom (algebraMap k' M))
  let χ' : Spec (.of M) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K M))
  have hχ := specMap_algebraMap_comp k k' M
  have hχ' := specMap_algebraMap_comp k K M
  obtain ⟨z, hz, hzy⟩ :=
    exists_iteratedBaseChangeComparison_eq f _ ψ χ χ' _ hχ hχ' x' y (hx'.trans hy.symm)
  have := flat_iteratedBaseChangeComparison f _ ψ χ χ' _ hχ hχ'
  have := h M z hz
  exact isReduced_stalk_of_flat (iteratedBaseChangeComparison f _ ψ χ χ' _ hχ hχ') z y hzy

/-- Let `x'` be a point above `x` in the base change of a scheme along a field extension. The scheme
is geometrically reduced at `x` if and only if the base change is so at `x'`. -/
@[stacks 0384 "pointwise equivalence", ega "IV 4.6.10"]
theorem isGeometricallyReducedAt_iff_baseChange_fieldExtension
    (k k' : Type u) [Field k] [Field k'] [Algebra k k'] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (x : X)
    (x' : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k k'))) : Scheme))
    (hx' : pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k k'))) x' = x) :
    IsGeometricallyReducedAt f x ↔
      IsGeometricallyReducedAt
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k k')))) x' := by
  refine ⟨isGeometricallyReducedAt_baseChange_of_isGeometricallyReducedAt k k' f x x' hx',
    fun h ↦ ?_⟩
  by_cases hp : ringChar k = 0
  · have : CharZero k := (CharP.ringChar_zero_iff_CharZero k).mp hp
    exact isGeometricallyReducedAt_of_baseChange_of_perfectField k k' f x x' hx' h
  · have : CharP k (ringChar k) := ringChar.charP k
    exact isGeometricallyReducedAt_of_baseChange_of_charP k k' (ringChar k) hp f x x' hx' h

/-- A scheme over a field is geometrically reduced if and only if its base change along a field
extension is geometrically reduced. -/
@[stacks 0384 "global equivalence"]
theorem geometricallyReduced_iff_baseChange_fieldExtension
    (k k' : Type u) [Field k] [Field k'] [Algebra k k'] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) :
    GeometricallyReduced f ↔
      GeometricallyReduced
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k k')))) := by
  rw [geometricallyReduced_iff_forall_isGeometricallyReducedAt,
    geometricallyReduced_iff_forall_isGeometricallyReducedAt]
  refine ⟨fun h x' ↦ (isGeometricallyReducedAt_iff_baseChange_fieldExtension k k' f _ x' rfl).mp
    (h _), fun h x ↦ ?_⟩
  obtain ⟨x', hx'⟩ :=
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k k')))).surjective x
  exact (isGeometricallyReducedAt_iff_baseChange_fieldExtension k k' f x x' hx').mpr (h x')

end AlgebraicGeometry
