/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/Reduced.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Data.List.TFAE
public import Mathlib.FieldTheory.PurelyInseparable.AdjoinPthRoots
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.SeparablyGenerated
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TFAE
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TensorProduct
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import SchemeTheory.Varieties.Geometrically.PullbackStalk

/-!
# Geometrically reduced schemes

A scheme over a field is geometrically reduced at a point if, after every field extension, the
local rings at the points above it are reduced. This is a property of the local ring at the point,
and over a perfect field it holds as soon as that local ring is reduced.

## Main definitions

* `AlgebraicGeometry.IsGeometricallyReducedAt`: geometric reducedness at a point.

## Main results

* `AlgebraicGeometry.geometricallyReduced_iff_forall_isGeometricallyReducedAt`: a scheme is
  geometrically reduced if and only if it is so at every point.
* `AlgebraicGeometry.isGeometricallyReducedAt_iff_isGeometricallyReduced_stalk`: a scheme is
  geometrically reduced at a point if and only if its local ring there is.
* `AlgebraicGeometry.isGeometricallyReducedAt_of_isReduced` and
  `AlgebraicGeometry.geometricallyReduced_of_isReduced`: the case of a perfect field.

## References

* [Stacks Project, Tag 020I](https://stacks.math.columbia.edu/tag/020I)
* [Stacks Project, Tag 035V](https://stacks.math.columbia.edu/tag/035V)
* [Stacks Project, Tag 035W](https://stacks.math.columbia.edu/tag/035W)
-/

@[expose] public section

open CategoryTheory Limits CommRingCat

namespace AlgebraicGeometry

open scoped TensorProduct

universe u

/-- A scheme `X` over a field `k` is geometrically reduced at `x` if, for every extension field
`k'` of `k`, the local rings of `X ×ₖ Spec k'` at the points above `x` are reduced. -/
@[ega "IV 4.6.12"]
abbrev IsGeometricallyReducedAt {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (x : X) : Prop :=
  ∀ (k' : Type u) [Field k'] [Algebra k k'],
    let g : Spec (.of k') ⟶ Spec (.of k) :=
      Spec.map (CommRingCat.ofHom (algebraMap k k'))
    ∀ x' : (pullback f g : Scheme),
      pullback.fst f g x' = x →
        _root_.IsReduced ((pullback f g).presheaf.stalk x')

/-- A scheme over a field is geometrically reduced if and only if it is geometrically reduced at
every point. -/
theorem geometricallyReduced_iff_forall_isGeometricallyReducedAt
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    GeometricallyReduced f ↔ ∀ x : X, IsGeometricallyReducedAt f x := by
  rw [geometricallyReduced_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  refine ⟨fun h x K _ _ x' _ ↦ have := h K; inferInstance, fun h K _ _ ↦ ?_⟩
  have (x' : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme)) :
      _root_.IsReduced ((pullback f _).presheaf.stalk x') := h _ K x' rfl
  exact isReduced_of_isReduced_stalk _

/-- Reducedness of the tensor product of an extension field `K` with the local ring at a point
implies reducedness of the local rings above that point after base change to `K`. -/
private lemma isReduced_stalk_of_isReduced_tensorProduct
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (t : (pullback f (Spec.map (ofHom (algebraMap k K))) : Scheme)) :
    let x := pullback.fst f (Spec.map (ofHom (algebraMap k K))) t
    let : Algebra k (X.presheaf.stalk x) :=
      let : Algebra k ((Spec (.of k)).presheaf.stalk (f.base x)) :=
        StructureSheaf.stalkAlgebra k (f.base x)
      ((f.stalkMap x).hom.comp
        (algebraMap k ((Spec (.of k)).presheaf.stalk (f.base x)))).toAlgebra
    _root_.IsReduced (K ⊗[k] X.presheaf.stalk x) →
      _root_.IsReduced ((pullback f (Spec.map (ofHom (algebraMap k K)))).presheaf.stalk t) := by
  intro x _ _
  obtain ⟨φ, M, -, hM⟩ := exists_isLocalization_stalk_baseChange f t
  let := φ.toAlgebra
  have : IsLocalization M ((pullback f (Spec.map (ofHom (algebraMap k K)))).presheaf.stalk t) := hM
  exact isReduced_localizationPreserves M _ (isReduced_of_injective
    (Algebra.TensorProduct.comm k (X.presheaf.stalk x) K)
    (Algebra.TensorProduct.comm k (X.presheaf.stalk x) K).injective)

/-- Let `K/k` be purely inseparable. If the local rings above `x` after base change to `K` are
reduced, then so is the tensor product of `K` with the local ring at `x`. -/
lemma isReduced_tensorProduct_of_forall_isReduced_stalk
    {k K : Type u} [Field k] [Field K] [Algebra k K] [IsPurelyInseparable k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X)
    (hred : ∀ t : (pullback f (Spec.map (ofHom (algebraMap k K))) : Scheme),
      pullback.fst f (Spec.map (ofHom (algebraMap k K))) t = x →
      _root_.IsReduced ((pullback f (Spec.map (ofHom (algebraMap k K)))).presheaf.stalk t)) :
    let : Algebra k (X.presheaf.stalk x) :=
      let : Algebra k ((Spec (.of k)).presheaf.stalk (f.base x)) :=
        StructureSheaf.stalkAlgebra k (f.base x)
      ((f.stalkMap x).hom.comp
        (algebraMap k ((Spec (.of k)).presheaf.stalk (f.base x)))).toAlgebra
    _root_.IsReduced (K ⊗[k] X.presheaf.stalk x) := by
  obtain ⟨t, rfl⟩ := (pullback.fst f (Spec.map (ofHom (algebraMap k K)))).surjective x
  intro _
  obtain ⟨e⟩ := nonempty_ringEquiv_stalk_baseChange f t
  have := hred t rfl
  let e' := (Algebra.TensorProduct.comm k K (X.presheaf.stalk _)).toRingEquiv.trans e
  exact isReduced_of_injective e' e'.injective

/-- A scheme over a field is geometrically reduced at a point if and only if its local ring at
that point is geometrically reduced over the field. -/
@[stacks 035W]
lemma isGeometricallyReducedAt_iff_isGeometricallyReduced_stalk
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X) :
    IsGeometricallyReducedAt f x ↔
      let : Algebra k (X.presheaf.stalk x) :=
        let : Algebra k ((Spec (.of k)).presheaf.stalk (f.base x)) :=
          StructureSheaf.stalkAlgebra k (f.base x)
        ((f.stalkMap x).hom.comp
          (algebraMap k ((Spec (.of k)).presheaf.stalk (f.base x)))).toAlgebra
      Algebra.IsGeometricallyReduced k (X.presheaf.stalk x) := by
  let : Algebra k (X.presheaf.stalk x) :=
    let : Algebra k ((Spec (.of k)).presheaf.stalk (f.base x)) :=
      StructureSheaf.stalkAlgebra k (f.base x)
    ((f.stalkMap x).hom.comp
      (algebraMap k ((Spec (.of k)).presheaf.stalk (f.base x)))).toAlgebra
  have hring := Algebra.isGeometricallyReduced_tfae k (ringExpChar k) (X.presheaf.stalk x)
    (perfectClosure k (AlgebraicClosure k)) (AlgebraicClosure k)
  refine ⟨fun hpoint ↦ ?_, fun hgeom K _ _ ↦ ?_⟩
  · apply (hring.out 1 6).mp
    intro K _ _ _ _
    exact isReduced_tensorProduct_of_forall_isReduced_stalk f x (hpoint K)
  · have hK : ∀ (L : Type u) [Field L] [Algebra k L],
        _root_.IsReduced (L ⊗[k] X.presheaf.stalk x) := (hring.out 6 5).mp hgeom
    rintro _ t rfl
    exact isReduced_stalk_of_isReduced_tensorProduct f t (hK K)

/-- A scheme over a perfect field is geometrically reduced at a point whose local ring is
reduced. -/
@[stacks 020I "part (1)", ega "IV 4.6.11" "partial", ega "IV 4.6.12" "special case"]
theorem isGeometricallyReducedAt_of_isReduced
    {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (x : X) [_root_.IsReduced (X.presheaf.stalk x)] :
    IsGeometricallyReducedAt f x := by
  let : Algebra k (X.presheaf.stalk x) :=
    let : Algebra k ((Spec (.of k)).presheaf.stalk (f.base x)) :=
      StructureSheaf.stalkAlgebra k (f.base x)
    ((f.stalkMap x).hom.comp (algebraMap k _)).toAlgebra
  rw [isGeometricallyReducedAt_iff_isGeometricallyReduced_stalk,
    Algebra.isGeometricallyReduced_field_iff]
  exact Algebra.isReduced_tensorProduct_of_isSeparableExtension_or_isSeparablyGenerated
    (.inl ⟨fun K' _ ↦
      let ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K'
      ⟨(s : Set K'), hs, hsep⟩⟩)

/-- A reduced scheme over a perfect field is geometrically reduced over that field. -/
@[stacks 020I "part (2)",
  instance,
  ega "IV 4.6.1" "(c) ⇒ (b), special case",
  ega "IV 4.6.12" "(b) ⇒ (a), special case"]
theorem geometricallyReduced_of_isReduced
    {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsReduced X] :
    GeometricallyReduced f :=
  (geometricallyReduced_iff_forall_isGeometricallyReducedAt f).mpr
    (fun x ↦ isGeometricallyReducedAt_of_isReduced f x)

end AlgebraicGeometry
