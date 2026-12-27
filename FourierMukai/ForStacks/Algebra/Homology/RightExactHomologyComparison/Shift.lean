/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import StacksFrontier.Algebra.Homology.RightExactHomologyComparison

/-!
# The comparison of cohomology for a right exact functor and shifts

For a right exact functor `G` and a complex `X` AxiomMath has the canonical map
$G(H^n(X)) \to H^n(G(X))$.  It is compatible with the shift of complexes.

## Main results

* `CategoryTheory.Functor.homologyComparison_shift`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (3).
-/

public section

open CategoryTheory CategoryTheory.Limits

/-- The isomorphism of $H^a(Y[n])$ with $H^{n + a}(Y)$ comes from a map of cycles. -/
private theorem exists_cycles_shiftIso {C : Type*} [Category C] [Abelian C]
    (Y : CochainComplex C ℤ) {n a a' : ℤ} (h : n + a = a') :
    ∃ z : (Y⟦n⟧).cycles a ⟶ Y.cycles a',
      z ≫ Y.iCycles a' = (Y⟦n⟧).iCycles a ≫
        (HomologicalComplex.XIsoOfEq Y (show a + n = a' by lia)).hom ∧
      (Y⟦n⟧).homologyπ a ≫ (show (Y⟦n⟧).homology a ⟶ Y.homology a' from
        ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso
          n a a' h).hom.app Y) = z ≫ Y.homologyπ a' :=
  ⟨ShortComplex.cyclesMap ((CochainComplex.shiftShortComplexFunctorIso C n a a' h).hom.app Y),
    ShortComplex.cyclesMap_i _,
    (congrArg _ (CochainComplex.ShiftSequence.shiftIso_hom_app n a a' h Y)).trans
      (ShortComplex.homologyπ_naturality _)⟩

namespace CategoryTheory.Functor

section Diagrams

variable {D : Type*} [Category D]

/-- The diagram of `CategoryTheory.Functor.homologyComparison_shift`. -/
private theorem comp_eq_of_homology {A B E F B' Z K L M N : D}
    {p : A ⟶ B} {w : B ⟶ E} {q : E ⟶ F} {r : B ⟶ B'}
    {s : B' ⟶ Z} {w' : Z ⟶ F} {z : A ⟶ K} {p' : K ⟶ E} {c : K ⟶ L} {π' : L ⟶ F} {c₀ : A ⟶ M}
    {π₀ : M ⟶ B'} {cy : M ⟶ N} {π₁ : N ⟶ Z} {z' : N ⟶ L} (e₁ : p ≫ w = z ≫ p')
    (e₂ : p' ≫ q = c ≫ π') (e₃ : p ≫ r = c₀ ≫ π₀) (e₄ : π₀ ≫ s = cy ≫ π₁)
    (e₅ : π₁ ≫ w' = z' ≫ π') (key : z ≫ c = c₀ ≫ cy ≫ z') :
    p ≫ w ≫ q = p ≫ r ≫ s ≫ w' := by
  rw [reassoc_of% e₁, e₂, reassoc_of% e₃, reassoc_of% e₄, e₅, reassoc_of% key]

/-- The diagram of cycles in `CategoryTheory.Functor.homologyComparison_shift`. -/
private theorem comp_eq_of_cycles {A B E F K M N : D}
    {z : A ⟶ B} {c : B ⟶ E} {i : E ⟶ F} {c₀ : A ⟶ M}
    {c₁ : M ⟶ N} {z' : N ⟶ E} {j : B ⟶ F} {j' : A ⟶ K} {e e' : K ⟶ F} {k : N ⟶ K} {k' : M ⟶ K}
    (e₁ : z ≫ j = j' ≫ e) (e₂ : c ≫ i = j) (e₃ : c₀ ≫ k' = j') (e₄ : c₁ ≫ k = k')
    (e₅ : z' ≫ i = k ≫ e') (h : e = e') : (z ≫ c) ≫ i = (c₀ ≫ c₁ ≫ z') ≫ i := by
  simp only [Category.assoc]
  rw [e₂, e₁, e₅, reassoc_of% e₄, reassoc_of% e₃, h]

end Diagrams

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  (G : C ⥤ D) [G.Additive] (X : CochainComplex C ℤ)

/-- The comparison on cycles followed by the inclusion of the cycles. -/
private theorem cyclesComparison_iCycles (n : ℤ) :
    G.cyclesComparisonRightExactHomologyComparison X n ≫
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj X).iCycles n = G.map (X.iCycles n) :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

variable [PreservesFiniteColimits G]

/-- The comparison $G(H^m(X)) \to H^m(G(X))$ is compatible with the isomorphisms $H^a(X[n]) \cong
H^{n + a}(X)$ and with the isomorphism $G(X[n]) \cong G(X)[n]$. -/
theorem homologyComparison_shift {n a a' : ℤ} (h : n + a = a') :
    G.map (((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso
        n a a' h).hom.app X) ≫ G.homologyComparisonRightExactHomologyComparison X a' =
    G.homologyComparisonRightExactHomologyComparison (X⟦n⟧) a ≫
      HomologicalComplex.homologyMap
        (((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app X) a ≫
      ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) 0).shiftIso n a a' h).hom.app
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) := by
  obtain ⟨z, hz, hw⟩ := exists_cycles_shiftIso X h
  obtain ⟨z', hz', hw'⟩ :=
    exists_cycles_shiftIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) h
  have h3 := map_homologyπ_comp_homologyComparison_rightExactHomologyComparison G X a'
  have h4 := map_homologyπ_comp_homologyComparison_rightExactHomologyComparison G (X⟦n⟧) a
  have hi := cyclesComparison_iCycles G X a'
  have hi' := cyclesComparison_iCycles G (X⟦n⟧) a
  have hc := HomologicalComplex.homologyπ_naturality
    (((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app X) a
  have hc' : HomologicalComplex.cyclesMap
      (((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app X) a ≫
        (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj X)⟦n⟧).iCycles a =
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (X⟦n⟧)).iCycles a :=
    (HomologicalComplex.cyclesMap_i _ _).trans (Category.comp_id _)
  have key : G.map z ≫ G.cyclesComparisonRightExactHomologyComparison X a' =
      G.cyclesComparisonRightExactHomologyComparison (X⟦n⟧) a ≫ HomologicalComplex.cyclesMap
      (((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app X) a ≫ z' := by
    refine (cancel_mono (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj X).iCycles a')).1 ?_
    exact comp_eq_of_cycles ((G.map_comp _ _).symm.trans ((G.congr_map hz).trans (G.map_comp _ _)))
      hi hi' hc' hz' (eqToHom_map G (congrArg X.X (show a + n = a' by lia)))
  refine G.homologyComparison_hom_ext_rightExactHomologyComparison (X⟦n⟧) a ?_
  exact comp_eq_of_homology ((G.map_comp _ _).symm.trans ((G.congr_map hw).trans (G.map_comp _ _)))
    h3 h4 hc hw' key

end CategoryTheory.Functor
