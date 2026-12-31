/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ReducedProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TensorProduct
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import SchemeTheory.Varieties.Geometrically.ReducedBaseChange
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Products of geometrically reduced schemes

The fibre product over a field of a geometrically reduced scheme and a reduced scheme is reduced.
The product of two geometrically reduced schemes is geometrically reduced, and over a perfect field
the product of two reduced schemes is reduced.

## Main results

* `AlgebraicGeometry.isReduced_stalk_pullback_of_isGeometricallyReducedAt`: the local rings of the
  product above a point where one factor is geometrically reduced are reduced.
* `AlgebraicGeometry.isReduced_pullback`: the product of a geometrically reduced scheme and a
  reduced scheme is reduced.
* `AlgebraicGeometry.geometricallyReduced_pullback_over_field`: the product of two geometrically
  reduced schemes is geometrically reduced.
* `AlgebraicGeometry.isReduced_pullback_over_perfectField`: the product of two reduced schemes over
  a perfect field is reduced.

## References

* [Stacks Project, Tag 035Z](https://stacks.math.columbia.edu/tag/035Z)
-/

@[expose] public section

open CategoryTheory Limits CommRingCat

namespace AlgebraicGeometry

universe u

/-- Let `X` be a scheme over a field `k`, geometrically reduced at `x`, and `Y` a reduced scheme
over `k`. The local rings of `X ×ₖ Y` at the points above `x` are reduced. -/
@[stacks 035Z "reduced_at_points_over_x", ega "IV 4.6.1" "more general", ega "IV 4.6.12" "partial"]
theorem isReduced_stalk_pullback_of_isGeometricallyReducedAt
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k)) (x : X)
    (hX : IsGeometricallyReducedAt f x) [IsReduced Y]
    (z : (pullback f g : Scheme)) (hz : pullback.fst f g z = x) :
    _root_.IsReduced ((pullback f g).presheaf.stalk z) := by
  subst x
  let A := X.presheaf.stalk (pullback.fst f g z)
  let B := Y.presheaf.stalk (pullback.snd f g z)
  let : Algebra k A :=
    let : Algebra k ((Spec (.of k)).presheaf.stalk (f (pullback.fst f g z))) :=
      StructureSheaf.stalkAlgebra k _
    ((f.stalkMap _).hom.comp
      (algebraMap k ((Spec (.of k)).presheaf.stalk (f (pullback.fst f g z))))).toAlgebra
  let : Algebra k B :=
    let : Algebra k ((Spec (.of k)).presheaf.stalk (g (pullback.snd f g z))) :=
      StructureSheaf.stalkAlgebra k _
    ((g.stalkMap _).hom.comp
      (algebraMap k ((Spec (.of k)).presheaf.stalk (g (pullback.snd f g z))))).toAlgebra
  have : Algebra.IsGeometricallyReduced k A :=
    (isGeometricallyReducedAt_iff_isGeometricallyReduced_stalk f _).mp hX
  have : _root_.IsReduced (TensorProduct k A B) := isReduced_of_injective
    (Algebra.TensorProduct.comm k A B) (Algebra.TensorProduct.comm k A B).injective
  obtain ⟨φ, M, -, hM⟩ := exists_isLocalization_stalk_pullback f g z
  let := φ.toAlgebra
  have : IsLocalization M ((pullback f g).presheaf.stalk z) := hM
  exact isReduced_localizationPreserves M _ ‹_›

/-- The fibre product of a geometrically reduced scheme and a reduced scheme over a field is
reduced. -/
@[stacks 035Z "reduced_product", ega "IV 4.6.1" "(b) ⇒ (a)"]
theorem isReduced_pullback
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [GeometricallyReduced f] [IsReduced Y] :
    IsReduced (pullback f g) := by
  have (z : (pullback f g : Scheme)) : _root_.IsReduced ((pullback f g).presheaf.stalk z) :=
    isReduced_stalk_pullback_of_isGeometricallyReducedAt f g _
      ((geometricallyReduced_iff_forall_isGeometricallyReducedAt f).mp inferInstance _) z rfl
  exact isReduced_of_isReduced_stalk _

/-- The product of the base changes of `X` and `Y` along `T ⟶ S` is the base change of `X ×ₛ Y`. -/
private noncomputable def baseChangeProductIso {S X Y T : Scheme.{u}}
    (f : X ⟶ S) (g : Y ⟶ S) (h : T ⟶ S) :
    pullback (pullback.snd f h) (pullback.snd g h) ≅
      pullback (pullback.fst f g ≫ f) h :=
  (pullbackLeftPullbackSndIso f h (pullback.snd g h)) ≪≫
    pullback.congrHom rfl pullback.condition.symm ≪≫
    (pullbackAssoc f g g h).symm ≪≫
    pullback.congrHom pullback.condition.symm rfl

/-- The fibre product over a field of two geometrically reduced schemes is geometrically
reduced. -/
@[stacks 035Z "geometrically_reduced_product", ega "IV 4.6.5"]
theorem geometricallyReduced_pullback_over_field
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [GeometricallyReduced f] [GeometricallyReduced g] :
    GeometricallyReduced (pullback.fst f g ≫ f) := by
  rw [geometricallyReduced_iff,
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  let h : Spec (.of K) ⟶ Spec (.of k) := Spec.map (ofHom (algebraMap k K))
  have : GeometricallyReduced (pullback.snd f h) :=
    (geometricallyReduced_iff_baseChange_fieldExtension k K f).mp inferInstance
  have : GeometricallyReduced (pullback.snd g h) :=
    (geometricallyReduced_iff_baseChange_fieldExtension k K g).mp inferInstance
  have : IsReduced (pullback g h) := inferInstance
  exact ObjectProperty.prop_of_iso _ (baseChangeProductIso f g h)
    (isReduced_pullback (pullback.snd f h) (pullback.snd g h))

/-- The fibre product of two reduced schemes over a perfect field is reduced. -/
@[stacks 035Z "perfect_field_reduced_product",
  ega "IV 4.6.1" "special case",
  sga "3 VIA 0.2" "partial"]
theorem isReduced_pullback_over_perfectField
    {k : Type u} [Field k] [PerfectField k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [IsReduced X] [IsReduced Y] :
    IsReduced (pullback f g) :=
  isReduced_pullback f g

end AlgebraicGeometry
