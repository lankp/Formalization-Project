/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/BoundedPointFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.UniversallyBoundedFibres
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FibreCardinality
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange

/-!
# Point fibres of a morphism with universally bounded fibres

If the fibres of a morphism `f : h_U ⟶ X` to a presheaf on the big fppf site are universally
bounded, then one natural number bounds the number of points of `|h_U|` above each point of `|X|`.

## Main results

* `AlgebraicGeometry.Space.cardinalMk_pointFiber_le_of_hasUniversallyBoundedFibers`: the uniform
  bound
* `AlgebraicGeometry.Space.finite_pointFiber_of_hasUniversallyBoundedFibers`: every fibre is finite

## References

* [Stacks Project, Tag 03JQ](https://stacks.math.columbia.edu/tag/03JQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (U : BigFppfOver B S hS) (f : yoneda.obj U ⟶ X)

/-- A scheme finite locally free of rank `r` over the spectrum of a field has at most `r`
points. -/
private theorem cardinalMk_le_of_isFiniteLocallyFreeOfRank {Y T : Scheme.{u}} (g : Y ⟶ T) (r : ℕ)
    [DCAG.Morphisms.IsFiniteLocallyFreeOfRank g r] {k : Type u} [Field k]
    (e : T ≅ Spec (CommRingCat.of k)) : Cardinal.mk Y ≤ (r : Cardinal.{u}) := by
  have hdeg : ∀ (k' : Type u) [Field k'] (g' : Spec (CommRingCat.of k') ⟶ T),
      ∃ s ≤ r, DCAG.Morphisms.IsFiniteLocallyFreeOfRank (pullback.fst g' g) s := fun _ _ g' ↦
    ⟨r, le_rfl, DCAG.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback
      (IsPullback.of_hasPullback g' g).flip⟩
  have : IsIso (pullback.snd e.inv g) := (IsPullback.of_hasPullback e.inv g).isIso_snd_of_isIso
  exact (Cardinal.mk_congr (Scheme.homeoOfIso (asIso (pullback.snd e.inv g)).symm).toEquiv).trans_le
    (cardinalMk_pullback_le_of_degree_le g r hdeg k e.inv)

/-- If the fibres of a morphism `f : h_U ⟶ X` are universally bounded, then one natural number
bounds the number of points of `|h_U|` above each point of `|X|` ([Stacks, Tag 03JQ]). The presheaf
`X` need not be an algebraic space. -/
@[stacks 03JQ]
theorem cardinalMk_pointFiber_le_of_hasUniversallyBoundedFibers
    (hf : HasUniversallyBoundedFibers B S hS U f) :
    ∃ n : ℕ, ∀ x : points B S hS X,
      Cardinal.mk (pointsMap B S hS (yoneda.obj U) f ⁻¹' {x}) ≤ (n : Cardinal) := by
  obtain ⟨N, hN⟩ := hf
  refine ⟨N.toNat, fun x ↦ ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q : FieldValuedPoint B S hS X, q.class B S hS X = x := Quot.exists_rep x
  have hT : (BigFppfOver.toScheme B S hS).obj (q.siteObject B S hS X) ≅
      Spec (CommRingCat.of q.carrier) := Iso.refl _
  obtain ⟨P, p, i, r, hr, hrank, hpb⟩ :=
    hN q.carrier (q.siteObject B S hS X) hT (fieldMorphism B S hS X q)
  have hfib : pointsMap B S hS (yoneda.obj U) f ⁻¹' {q.class B S hS X} =
      Set.range (pointsMap B S hS (yoneda.obj P) i) :=
    (range_pointsMap_of_isPullback B S hS hpb).symm
  rw [hfib]
  calc Cardinal.mk (Set.range (pointsMap B S hS (yoneda.obj P) i))
      ≤ Cardinal.mk (points B S hS (yoneda.obj P)) := Cardinal.mk_range_le
    _ = Cardinal.lift.{u + 1, u}
          (Cardinal.mk ((BigFppfOver.toScheme B S hS).obj P)) := by
        rw [← Cardinal.mk_uLift]
        exact Cardinal.mk_congr ((pointsEquivScheme B S hS P).trans Equiv.ulift.symm)
    _ ≤ Cardinal.lift.{u + 1, u} (r : Cardinal.{u}) :=
        Cardinal.lift_le.2
          (cardinalMk_le_of_isFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map p) r hT)
    _ = (r : Cardinal.{u + 1}) := by simp
    _ ≤ (N.toNat : Cardinal.{u + 1}) := Nat.cast_le.2 (by lia)

/-- If the fibres of a morphism `f : h_U ⟶ X` from a represented presheaf are universally
bounded, then the fibre of `|h_U| → |X|` above every point is finite. -/
theorem finite_pointFiber_of_hasUniversallyBoundedFibers
    (hf : HasUniversallyBoundedFibers B S hS U f) (x : points B S hS X) :
    (pointsMap B S hS (yoneda.obj U) f ⁻¹' {x}).Finite := by
  obtain ⟨n, hn⟩ := cardinalMk_pointFiber_le_of_hasUniversallyBoundedFibers B S hS U f hf
  exact Cardinal.lt_aleph0_iff_set_finite.mp ((hn x).trans_lt Cardinal.natCast_lt_aleph0)

end AlgebraicGeometry.Space

end
