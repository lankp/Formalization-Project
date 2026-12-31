/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Defs/Dimension/SpecializationTrdeg.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Topology.Sets.Closeds
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen
public import SchemeTheory.Varieties.Defs.Dimension.ResidueField
public import SchemeTheory.Varieties.Defs.Dimension.Specialization
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg

/-!
# Transcendence degree along a specialization

Let `x` specialize to `x'` on a scheme locally of finite type over a field. The transcendence
degrees of the residue fields at `x` and `x'` differ by the codimension of `x'` in the closure of
`x`. In particular, the transcendence degree at `x'` is smaller than that at `x` if `x' ≠ x`.

## Main results

* `AlgebraicGeometry.toENat_trdeg_residueField_eq_add_coheight`: the difference of the transcendence
  degrees is the codimension of `x'` in the closure of `x`.
* `AlgebraicGeometry.trdeg_residueField_lt_of_specialization`: a nontrivial specialization strictly
  decreases the transcendence degree.

## References

* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

@[expose] public section

open CategoryTheory
open CommRingCat TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Let `x` specialize to `x'` on a scheme locally of finite type over a field. The transcendence
degree at `x` is that at `x'` plus the codimension of `x'` in the closure of `x`, that is, the
coheight of `x'` among the specializations of `x`. -/
theorem toENat_trdeg_residueField_eq_add_coheight
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {x x' : X} (hxx' : x' ≤ x) :
    letI : Algebra k (X.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
    letI : Algebra k (X.residueField x') :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x').hom.toAlgebra
    Cardinal.toENat (Algebra.trdeg k (X.residueField x)) =
      Cardinal.toENat (Algebra.trdeg k (X.residueField x')) +
        Order.coheight (⟨x', hxx'⟩ : Set.Iic x) := by
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set X))
  have : IrreducibleSpace I.subscheme :=
    Subtype.irreducibleSpace (isIrreducible_singleton (x := x)).closure
  let e : I.subscheme ≃o Set.Iic x :=
    { toFun z := ⟨z.1, specializes_iff_mem_closure.mpr z.2⟩
      invFun z := ⟨z.1, specializes_iff_mem_closure.mp z.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' {a b} :=
        show b.1 ⤳ a.1 ↔ b ⤳ a from Topology.IsInducing.subtypeVal.specializes_iff }
  let y : I.subscheme := e.symm ⟨x', hxx'⟩
  have hdim : topologicalKrullDim (closure ({x} : Set X)) = topologicalKrullDimAt I.subscheme y :=
    topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k _ (I.subschemeι ≫ f) y
  rw [topologicalKrullDim_closure_singleton_eq_trdeg k X f x,
    topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k _ (I.subschemeι ≫ f) y,
    ← trdeg_residueField_of_surjectiveOnStalks k f I.subschemeι y,
    ringKrullDim_stalk_eq_coheight, ← Order.coheight_orderIso e] at hdim
  exact_mod_cast hdim

/-- If `x` specializes to `x' ≠ x` on a scheme locally of finite type over a field, then the residue
field at `x'` has smaller transcendence degree than the residue field at `x`. -/
@[stacks 0A21 "specialization_trdeg"]
theorem trdeg_residueField_lt_of_specialization
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {x x' : X} (hxx' : x ⤳ x') (hne : x ≠ x') :
    letI : Algebra k (X.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
    letI : Algebra k (X.residueField x') :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x').hom.toAlgebra
    Algebra.trdeg k (X.residueField x') < Algebra.trdeg k (X.residueField x) := by
  let : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
  let : Algebra k (X.residueField x') :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x').hom.toAlgebra
  have hfin : Algebra.trdeg k (X.residueField x) < Cardinal.aleph0 :=
    finTrdeg_iff_trdeg.mp (residueField_finTrdeg k f x)
  have h := toENat_trdeg_residueField_eq_add_coheight k X f (Scheme.le_iff_specializes.mpr hxx')
  have hpos : Order.coheight (⟨x', hxx'⟩ : Set.Iic x) ≠ 0 := fun h0 ↦ hne
    (hxx'.antisymm (Order.coheight_eq_zero.mp h0
      (show (⟨x', hxx'⟩ : Set.Iic x) ≤ ⟨x, Set.self_mem_Iic⟩ from hxx'))).eq
  have hfin' : Cardinal.toENat (Algebra.trdeg k (X.residueField x')) ≠ ⊤ :=
    ne_top_of_le_ne_top (Cardinal.toENat_ne_top.mpr hfin) (h ▸ le_self_add)
  rw [← not_le, ← Cardinal.toENat_le_iff_of_lt_aleph0 (not_le.mp fun h' ↦ hfin' (by simpa)), h,
    not_le]
  simpa using (ENat.add_lt_add_iff_left hfin').mpr (pos_iff_ne_zero.mpr hpos)

end AlgebraicGeometry

end
