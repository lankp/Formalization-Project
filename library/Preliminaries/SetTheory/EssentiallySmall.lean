/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Size/EssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
public import Mathlib.CategoryTheory.Comma.CardinalArrow
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsCardinalClosure
public import Preliminaries.SetTheory.Topologies.Etale

/-!
# Schemes of bounded size form an essentially small category

## Main results

* `CommRingCat.essentiallySmall_cardinalMk_lt`: the commutative rings of cardinality below `κ` form
  an essentially small class.
* `AlgebraicGeometry.essentiallySmall_schemeSizeBelow`: the schemes of size below `κ` form an
  essentially small class.
* `AlgebraicGeometry.essentiallySmall_schemeBelow`: their category is essentially small.

## References

* [Stacks Project, Tag 000J](https://stacks.math.columbia.edu/tag/000J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

/-- The commutative rings of cardinality below `κ` form an essentially small class. -/
theorem CommRingCat.essentiallySmall_cardinalMk_lt (κ : Cardinal.{u}) :
    ObjectProperty.EssentiallySmall.{u}
      (fun R : CommRingCat.{u} ↦ Cardinal.mk R < κ) := by
  classical
  let model (p : Σ T : Set κ.out, CommRing T) : CommRingCat.{u} := @CommRingCat.of p.1 p.2
  refine ⟨ObjectProperty.ofObj model, inferInstance, fun R hR ↦ ?_⟩
  obtain ⟨f⟩ : Nonempty (R ↪ κ.out) := hR.le.trans_eq (Cardinal.mk_out κ).symm
  let e := Equiv.ofInjective f f.injective
  let _ : CommRing (Set.range f) := e.symm.commRing
  exact ⟨model ⟨Set.range f, inferInstance⟩,
    ObjectProperty.ofObj_apply model ⟨Set.range f, inferInstance⟩,
    ⟨e.symm.ringEquiv.symm.toCommRingCatIso⟩⟩

namespace AlgebraicGeometry

/-- The schemes of size below an infinite cardinal form an essentially small class. -/
@[stacks 000I "for size below a cardinal"]
theorem essentiallySmall_schemeSizeBelow (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) :
    ObjectProperty.EssentiallySmall.{u} (schemeSizeBelow κ) := by
  let P : ObjectProperty CommRingCat.{u} := fun R ↦ Cardinal.mk R < κ
  have : ObjectProperty.EssentiallySmall.{u} P := CommRingCat.essentiallySmall_cardinalMk_lt κ
  let Q := P.op.map Scheme.Spec
  refine ObjectProperty.EssentiallySmall.of_le (Q := Q.colimitsCardinalClosure κ) fun X hX ↦ ?_
  have hI : HasCardinalLT (Arrow X.AffineZariskiSite) κ := by
    rw [hasCardinalLT_arrow_iff_of_isThin _ _ hκ, hasCardinalLT_iff_cardinal_mk_lt]
    exact X.mk_affineOpens_le_size.trans_lt hX
  have := Q.isClosedUnderColimitsOfShape_colimitsCardinalClosure κ X.AffineZariskiSite hI
  exact (Q.colimitsCardinalClosure κ).prop_of_isColimit
    (Scheme.AffineZariskiSite.isColimitCocone X) fun U ↦ Q.le_colimitsCardinalClosure κ _
      ⟨Opposite.op Γ(X, U.1), X.mk_sections_le_size U |>.trans_lt hX, ⟨Iso.refl _⟩⟩

/-- The category of schemes of size below a cardinal is essentially small. -/
theorem essentiallySmall_schemeBelow (κ : Cardinal.{u}) :
    EssentiallySmall.{u} (SchemeBelow κ) :=
  have hκμ : κ ≤ Order.succ (max κ Cardinal.aleph0) := (le_max_left _ _).trans (Order.le_succ _)
  have _ : ObjectProperty.EssentiallySmall.{u} (schemeSizeBelow (Order.succ
      (max κ Cardinal.aleph0))) :=
    essentiallySmall_schemeSizeBelow _ ((le_max_right _ _).trans (Order.le_succ _))
  have _ : ObjectProperty.EssentiallySmall.{u} (schemeSizeBelow κ) :=
    ObjectProperty.EssentiallySmall.of_le fun _ hX ↦ hX.trans_le hκμ
  inferInstance

end AlgebraicGeometry
