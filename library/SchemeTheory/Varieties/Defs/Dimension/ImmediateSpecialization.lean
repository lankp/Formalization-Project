/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Defs/Dimension/ImmediateSpecialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.RingTheory.Ideal.Height
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.DimensionFunction
public import Preliminaries.Topology.Dimension.Equidimensional
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import SchemeTheory.Varieties.Defs.Dimension.SpecializationTrdeg
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg

/-!
# Dimension along an immediate specialization

On a scheme locally of finite type over a field, the transcendence degree of the residue field drops
by one along an immediate specialization. If the scheme is irreducible or equidimensional, then the
dimension of the local ring increases by one.

## Main results

* `AlgebraicGeometry.trdeg_residueField_eq_add_one_of_isImmediateSpecialization`: the change of the
  transcendence degree along an immediate specialization.
* `AlgebraicGeometry.krullDimOfRing_stalk_eq_add_one_of_isImmediateSpecialization`: the change of
  the dimension of the local ring along an immediate specialization.

## References

* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open CommRingCat

universe u

namespace AlgebraicGeometry

/-- If `x'` is an immediate specialization of `x` on a scheme, then `x'` has coheight one among the
specializations of `x`. -/
private lemma coheight_Iic_eq_one {X : Scheme.{u}} {x x' : X} (h : IsImmediateSpecialization x x') :
    Order.coheight (⟨x', h.1⟩ : Set.Iic x) = 1 := by
  apply le_antisymm
  · rw [Order.coheight_eq_iSup_gt_coheight]
    refine iSup₂_le fun z hz ↦ ?_
    have hzx : z.1 = x := (h.2.2 z.1 z.2 hz.le).resolve_right fun he ↦ hz.not_ge he.le
    have hmax : IsMax z := fun w _ ↦ show w.1 ≤ z.1 from le_trans w.2 hzx.ge
    rw [Order.coheight_eq_zero.mpr hmax, zero_add]
  · refine Order.one_le_iff_pos.mpr (Order.coheight_pos.mpr fun hmax ↦ h.2.1 ?_)
    exact (h.1.antisymm (hmax (show (⟨x', h.1⟩ : Set.Iic x) ≤ ⟨x, Set.self_mem_Iic⟩ from h.1))).eq

/-- For an immediate specialization on a scheme locally of finite type over a field, the
transcendence degree of the residue field at the more general point is one more than that at the
more special point. -/
@[stacks 0A21 "immediate_specialization_trdeg"]
theorem trdeg_residueField_eq_add_one_of_isImmediateSpecialization
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] {x x' : X} (h : IsImmediateSpecialization x x') :
    letI : Algebra k (X.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
    letI : Algebra k (X.residueField x') :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x').hom.toAlgebra
    Algebra.trdeg k (X.residueField x) = Algebra.trdeg k (X.residueField x') + 1 := by
  let : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
  let : Algebra k (X.residueField x') :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x').hom.toAlgebra
  have hfin (z : X) : letI : Algebra k (X.residueField z) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation z).hom.toAlgebra
      Algebra.trdeg k (X.residueField z) < Cardinal.aleph0 := by
    let _ : Algebra k (X.residueField z) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation z).hom.toAlgebra
    exact finTrdeg_iff_trdeg.mp (residueField_finTrdeg k f z)
  apply (Cardinal.toENat_eq_iff_of_le_aleph0 (hfin x).le
    (Cardinal.add_lt_aleph0_iff.mpr ⟨hfin x', Cardinal.one_lt_aleph0⟩).le).mp
  rw [map_add, map_one, ← coheight_Iic_eq_one h]
  exact toENat_trdeg_residueField_eq_add_coheight k X f h.1

/-- On an irreducible or equidimensional scheme locally of finite type over a field, the dimension
of the local ring increases by one along an immediate specialization. -/
@[stacks 0A21 "immediate_specialization_local_ring"]
theorem krullDimOfRing_stalk_eq_add_one_of_isImmediateSpecialization
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (x x' : X) (hxx' : IsImmediateSpecialization x x')
    (hX : IrreducibleSpace X ∨ TopologicalSpace.Equidimensional X) :
    ringKrullDim (X.presheaf.stalk x') =
      ringKrullDim (X.presheaf.stalk x) + 1 := by
  have hX' : Equidimensional X := hX.elim (fun _ ↦ .of_preirreducibleSpace X) id
  have hdim : topologicalKrullDimAt X x = topologicalKrullDimAt X x' := by
    rw [topologicalKrullDimAt_eq_topologicalKrullDim_of_equidimensional k X f hX',
      topologicalKrullDimAt_eq_topologicalKrullDim_of_equidimensional k X f hX']
  let : Algebra k (X.residueField x') :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x').hom.toAlgebra
  have hfin : Cardinal.toENat (Algebra.trdeg k (X.residueField x')) ≠ ⊤ :=
    Cardinal.toENat_ne_top.mpr (finTrdeg_iff_trdeg.mp (residueField_finTrdeg k f x'))
  rw [topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X f x,
    topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X f x',
    trdeg_residueField_eq_add_one_of_isImmediateSpecialization k X f hxx', map_add, map_one,
    WithBot.coe_add, add_assoc] at hdim
  rw [add_comm _ (1 : WithBot ℕ∞)]
  have hreg : IsAddLeftRegular (Cardinal.toENat (Algebra.trdeg k (X.residueField x'))) :=
    ENat.add_right_injective_of_ne_top hfin
  exact (hreg.withBot hdim).symm

end AlgebraicGeometry

end
