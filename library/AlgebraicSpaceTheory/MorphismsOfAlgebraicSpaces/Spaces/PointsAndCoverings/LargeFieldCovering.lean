/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointsAndCoverings/LargeFieldCovering.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import Mathlib.FieldTheory.MvRatFunc.Rank
public import Mathlib.RingTheory.Localization.Cardinality

/-!
# Geometric points over large algebraically closed fields

## Main definitions

* `AlgebraicGeometry.Scheme.lambdaCard`: the smallest infinite cardinal that bounds the
  cardinalities of the residue fields of a scheme.

## Main results

* `AlgebraicGeometry.Space.exists_geometricPoint_liesOver_of_lambdaCard`: every point of an
  algebraic space has a geometric representative over a large algebraically closed field.

## References

* [Stacks Project, Tag 0488](https://stacks.math.columbia.edu/tag/0488)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The cardinal $\lambda(T) = \sup\{\aleph_0, |\kappa(t)| : t \in T\}$ of a scheme `T`. -/
noncomputable def Scheme.lambdaCard (T : Scheme.{u}) : Cardinal.{u} :=
  Cardinal.aleph0 ⊔ ⨆ t : T, Cardinal.mk (T.residueField t)

/-- The cardinal $\lambda(T)$ is at most the size of `T`. -/
theorem Scheme.lambdaCard_le_size (T : Scheme.{u}) : T.lambdaCard ≤ T.size :=
  sup_le T.aleph0_le_size <| ciSup_le' fun t ↦
    (Cardinal.mk_le_of_surjective (T.residue_surjective t)).trans (T.mk_stalk_le_size t)

namespace Space

/-- A field of cardinality at most an infinite cardinal `κ` has an algebraically closed extension
whose cardinality is the successor of `κ`. -/
private theorem mk_algebraicClosure_eq_succ (K : Type u) [Field K] {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hK : Cardinal.mk K ≤ κ) :
    Cardinal.mk (AlgebraicClosure (FractionRing
      (MvPolynomial (Order.succ κ).ord.ToType K))) = Order.succ κ := by
  let R := MvPolynomial (Order.succ κ).ord.ToType K
  have hν : Cardinal.aleph0 ≤ Order.succ κ := hκ.trans (Order.le_succ κ)
  refine le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max (FractionRing R) _).trans
    (max_le ?_ hν)) ?_
  · rw [FractionRing.cardinalMk]
    refine MvPolynomial.cardinalMk_le_max.trans ?_
    rw [Cardinal.mk_ord_toType]
    exact max_le (max_le (hK.trans (Order.le_succ κ)) le_rfl) hν
  · have hX : Function.Injective fun i : (Order.succ κ).ord.ToType ↦
        algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))
          (algebraMap R (FractionRing R) (MvPolynomial.X i)) := fun i j hij ↦
      MvPolynomial.X_injective (IsFractionRing.injective R (FractionRing R)
        ((algebraMap _ (AlgebraicClosure (FractionRing R))).injective hij))
    simpa using Cardinal.mk_le_of_injective hX

/-- Every point of a presheaf has a geometric representative whose field is larger than a cardinal
below the cutoff of the site. -/
private theorem exists_geometricPoint_above_cardinal
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) {α : Cardinal.{u}} (hα : α < B.cutoff)
    (y : points B S hS F) :
    ∃ p : GeometricPoint B S hS F, p.LiesOver y ∧ α < Cardinal.mk p.val.carrier := by
  obtain ⟨p, hp⟩ := exists_geometricRepresentative B S hS F y
  let κ := max (max Cardinal.aleph0 α) (Cardinal.mk p.val.carrier)
  let L := AlgebraicClosure (FractionRing (MvPolynomial (Order.succ κ).ord.ToType p.val.carrier))
  have hκ₀ : Cardinal.aleph0 ≤ κ := by simp [κ]
  have hL : Cardinal.mk L = Order.succ κ := mk_algebraicClosure_eq_succ _ hκ₀ (le_max_right _ _)
  have hp' : Cardinal.mk p.val.carrier < B.cutoff := by
    have h : (Spec (.of p.val.carrier)).size < B.cutoff := p.val.contained
    rw [Scheme.size_Spec] at h
    exact (le_max_right _ _).trans_lt h
  have hκ : κ < B.cutoff := max_lt (max_lt B.aleph0_lt_cutoff hα) hp'
  have hLsite : B.Contains (Spec (.of L)) := by
    refine lt_of_eq_of_lt (Scheme.size_Spec _) (max_lt B.aleph0_lt_cutoff (hL.trans_lt ?_))
    exact (Order.succ_le_of_lt (Cardinal.cantor κ)).trans_lt (B.cutoff_isStrongPrelimit hκ)
  let g : Spec (.of L) ⟶ Spec (.of p.val.carrier) :=
    Spec.map (CommRingCat.ofHom (algebraMap p.val.carrier L))
  let e : Over.mk (⟨g ≫ p.val.toBase⟩ : B.obj hLsite ⟶ B.obj hS) ⟶ p.val.siteObject :=
    Over.homMk (⟨g⟩ : B.obj hLsite ⟶ B.obj p.val.contained) (B.inclusion.map_injective rfl)
  let q : FieldValuedPoint B S hS F :=
    { carrier := L
      contained := hLsite
      toBase := g ≫ p.val.toBase
      value := F.map e.op p.val.value }
  refine ⟨⟨q, inferInstance⟩, (FieldValuedPoint.class_eq_class_of_hasCommonExtension B S hS F
    ⟨q, FieldValuedPoint.dominates_refl B S hS F q, ⟨e, rfl⟩⟩).trans hp, ?_⟩
  exact (((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ κ)).trans_eq hL.symm

/-- Let `UX` and `UY` be atlases of `X` and `Y`. Every point of `Y` has a geometric representative
over an algebraically closed field whose cardinality is greater than $\lambda(UX)$ and at least
$\lambda(UY)$ [Stacks Project, Tag 0488]. -/
theorem exists_geometricPoint_liesOver_of_lambdaCard
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (_hX : IsAlgebraicSpace B S hS X) (_hY : IsAlgebraicSpace B S hS Y)
    (UX UY : BigFppfOver B S hS)
    (fX : yoneda.obj UX ⟶ X) (fY : yoneda.obj UY ⟶ Y)
    (_hfX_surjective : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) fX)
    (_hfX_etale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) fX)
    (_hfY_surjective : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) fY)
    (_hfY_etale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) fY)
    (y : points B S hS Y) :
    ∃ p : GeometricPoint B S hS Y, p.LiesOver y ∧
      ((BigFppfOver.toScheme B S hS).obj UY).lambdaCard ≤ Cardinal.mk p.val.carrier ∧
      ((BigFppfOver.toScheme B S hS).obj UX).lambdaCard < Cardinal.mk p.val.carrier := by
  obtain ⟨p, hp, h⟩ := exists_geometricPoint_above_cardinal B S hS Y (max_lt
    ((Scheme.lambdaCard_le_size _).trans_lt UX.left.property)
    ((Scheme.lambdaCard_le_size _).trans_lt UY.left.property)) y
  exact ⟨p, hp, (le_max_right _ _).trans h.le, (le_max_left _ _).trans_lt h⟩

end Space

end AlgebraicGeometry

end
