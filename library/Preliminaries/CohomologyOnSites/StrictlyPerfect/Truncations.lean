/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherentSites/TruncatingApproximationsGeneral.lean,
StacksFrontier/AlgebraicGeometry/PseudoCoherentSites/SingleApproximationGeneral.lean,
StacksFrontier/AlgebraicGeometry/PseudoCoherentSites/BottomCoverDescent.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/DistinguishedTriangles.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statements on strictly perfect
complexes of four files, from one criterion; docstrings.
-/
module

public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectComplexes
public import Preliminaries.DerivedCategories.CoverOfTheLowestTerm
public import Preliminaries.DerivedCategories.DerivedCategory.Approximation

/-!
# Truncations of a strictly perfect complex

Let `P` be a strictly perfect complex of modules over a sheaf of rings. Its stupid truncations are
strictly perfect. Its canonical truncation in the degrees `≤ r` is strictly perfect if the cycles in
the degree `r` are a direct summand of a finite free module.

## Main results

* `IsStrictlyPerfect.of_ne`: a complex whose terms, but for one, are zero or terms of a strictly
  perfect complex.
* `isStrictlyPerfect_single`: a direct summand of a finite free module in one degree.
* `IsStrictlyPerfect.stupidTrunc`, `IsStrictlyPerfect.truncLE`: the truncations.
* `IsStrictlyPerfect.exists_isApproximation_truncLE`: an approximation of a complex without
  cohomology above `r` by a complex without terms above `r`.
* `exists_isStrictlyPerfect_isApproximation_of_epi`: the cover of the lowest term.

## References

* [Stacks Project, Tag 08FL](https://stacks.math.columbia.edu/tag/08FL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CochainComplex
open scoped ZeroObject

universe v u w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A zero module is a direct summand of a finite free module. -/
theorem IsDirectSummandOfFiniteFree.of_isZero {F : SheafOfModules.{w} R} (hF : IsZero F) :
    IsDirectSummandOfFiniteFree R F :=
  (isDirectSummandOfFiniteFree_iff_free R F).2 ⟨0, 0, 0, hF.eq_of_src _ _⟩

/-- The free module on a finite set is a direct summand of a finite free module. -/
theorem IsDirectSummandOfFiniteFree.free (I : Type w) [Finite I] :
    IsDirectSummandOfFiniteFree R (SheafOfModules.free (R := R) I) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  let i := (SheafOfModules.freeFunctor (R := R)).mapIso (e.trans Equiv.ulift.symm).toIso
  exact (isDirectSummandOfFiniteFree_iff_free R _).2 ⟨n, i.hom, i.inv, i.hom_inv_id⟩

/-- A retract of a direct summand of a finite free module is one. -/
theorem IsDirectSummandOfFiniteFree.of_retract {F G : SheafOfModules.{w} R} (ρ : Retract F G)
    (hG : IsDirectSummandOfFiniteFree R G) : IsDirectSummandOfFiniteFree R F := by
  obtain ⟨n, i, r, h⟩ := (isDirectSummandOfFiniteFree_iff_free R G).1 hG
  exact (isDirectSummandOfFiniteFree_iff_free R F).2 ⟨n, ρ.i ≫ i, r ≫ ρ.r, by simp [reassoc_of% h]⟩

variable {P K : CochainComplex (SheafOfModules.{w} R) ℤ}

/-- A complex with zero terms is strictly perfect. -/
theorem isStrictlyPerfect_of_isZero_X (hK : ∀ i, IsZero (K.X i)) : IsStrictlyPerfect R K :=
  ⟨by simp [hK], fun i ↦ .of_isZero (hK i)⟩

/-- Let `P` be strictly perfect. Let `K` be a complex whose term in the degree `n` is a direct
summand of a finite free module, and whose other terms are zero or isomorphic to those of `P`. Then
`K` is strictly perfect. -/
theorem IsStrictlyPerfect.of_ne (hP : IsStrictlyPerfect R P) (n : ℤ)
    (hn : IsDirectSummandOfFiniteFree R (K.X n))
    (h : ∀ i, i ≠ n → IsZero (K.X i) ∨ Nonempty (K.X i ≅ P.X i)) : IsStrictlyPerfect R K where
  bounded := (hP.bounded.union (Set.finite_singleton n)).subset fun i hi ↦ by
    by_cases hin : i = n
    · exact .inr hin
    · exact .inl fun hz ↦ (h i hin).elim hi fun ⟨e⟩ ↦ hi (hz.of_iso e)
  termDirectSummand i := by
    by_cases hin : i = n
    · exact hin ▸ hn
    · exact (h i hin).elim .of_isZero fun ⟨e⟩ ↦ .of_iso R e (hP.termDirectSummand i)

/-- A direct summand of a finite free module, placed in one degree, is a strictly perfect complex.
-/
theorem isStrictlyPerfect_single {A : SheafOfModules.{w} R} (hA : IsDirectSummandOfFiniteFree R A)
    (p : ℤ) : IsStrictlyPerfect R ((HomologicalComplex.single _ (ComplexShape.up ℤ) p).obj A) :=
  (isStrictlyPerfect_of_isZero_X (K := 0)
    fun i ↦ (HomologicalComplex.eval _ _ i).map_isZero (isZero_zero _)).of_ne p
    (.of_iso R (HomologicalComplex.singleObjXSelf _ p A) hA)
    fun i hi ↦ .inl (HomologicalComplex.isZero_single_obj_X _ p A i hi)

namespace IsStrictlyPerfect

/-- The terms of a strictly perfect complex vanish below some degree and above some degree. -/
theorem exists_isZero_X (hP : IsStrictlyPerfect R P) :
    ∃ a b : ℤ, ∀ j : ℤ, j < a ∨ b < j → IsZero (P.X j) := by
  obtain ⟨a, ha⟩ := hP.bounded.bddBelow
  obtain ⟨b, hb⟩ := hP.bounded.bddAbove
  refine ⟨a, b, fun j hj ↦ ?_⟩
  by_contra h
  exact hj.elim (ha h).not_gt (hb h).not_gt

/-- The stupid truncation of a strictly perfect complex in the degrees `≥ a` is strictly perfect. -/
theorem stupidTrunc (hP : IsStrictlyPerfect R P) (a : ℤ) :
    IsStrictlyPerfect R (P.stupidTrunc (ComplexShape.embeddingUpIntGE a)) := by
  have h (i : ℤ) (hi : a ≤ i) := P.stupidTruncXIso (ComplexShape.embeddingUpIntGE a)
    (i := (i - a).toNat) (i' := i) (by simp; lia)
  refine hP.of_ne a (.of_iso R (h a le_rfl) (hP.termDirectSummand a)) fun i _ ↦ ?_
  by_cases hi : a ≤ i
  · exact .inr ⟨h i hi⟩
  · exact .inl (P.isZero_stupidTrunc_X _ i fun j ↦ by simp; lia)

/-- If the cokernel of `P^{r-1} ⟶ P^r` is a direct summand of a finite free module, then `τ_{≥r} P`
is strictly perfect. -/
theorem truncGE (hP : IsStrictlyPerfect R P) (r : ℤ)
    (hr : IsDirectSummandOfFiniteFree R (P.opcycles r)) : IsStrictlyPerfect R (P.truncGE r) :=
  hP.of_ne r (.of_iso R (P.truncGEXIsoOpcycles r) hr) fun i hi ↦ by
    obtain h | h := lt_or_gt_of_ne hi
    · exact .inl ((P.truncGE r).isZero_of_isStrictlyGE r i h)
    · exact .inr ⟨P.truncGEXIso r i h⟩

/-- The canonical truncation of a strictly perfect complex `P` in the degrees `≤ r` is strictly
perfect if `Z^r(P)` is a direct summand of a finite free module. -/
theorem truncLE (hP : IsStrictlyPerfect R P) (r : ℤ)
    (hr : IsDirectSummandOfFiniteFree R (P.cycles r)) : IsStrictlyPerfect R (P.truncLE r) :=
  hP.of_ne r (.of_iso R (P.truncLEXIsoCycles r) hr) fun i hi ↦ (lt_or_gt_of_ne hi).elim
    (fun hi ↦ .inr ⟨P.truncLEXIso r i hi⟩) fun hi ↦ .inl
      ((P.truncLE r).isZero_of_isStrictlyLE r i hi)

/-- Let `α : P ⟶ L` be an approximation in the degrees `≥ m` by a strictly perfect complex. Suppose
that `L` has no cohomology above `r ≥ m` and that `Z^r(P)` is a direct summand of a finite free
module. Then `L` has an approximation in the degrees `≥ m` by a strictly perfect complex without
terms above `r`. -/
theorem exists_isApproximation_truncLE {L : CochainComplex (SheafOfModules.{w} R) ℤ}
    (hP : IsStrictlyPerfect R P) {m r : ℤ} (hmr : m ≤ r) (hL : ∀ i, r < i → IsZero (L.homology i))
    {α : P ⟶ L} (hα : IsApproximation α m) (hr : IsDirectSummandOfFiniteFree R (P.cycles r)) :
    ∃ Q : CochainComplex (SheafOfModules.{w} R) ℤ, IsStrictlyPerfect R Q ∧
      (∀ i, r < i → IsZero (Q.X i)) ∧ ∃ β : Q ⟶ L, IsApproximation β m := by
  have : P.IsLE r := (isLE_iff P r).2 fun i hi ↦ by
    have := hα.1 i (by lia)
    exact (P.exactAt_iff_isZero_homology i).2
      ((hL i hi).of_iso (asIso (HomologicalComplex.homologyMap α i)))
  exact ⟨P.truncLE r, hP.truncLE r hr, fun i hi ↦ (P.truncLE r).isZero_of_isStrictlyLE r i hi,
      P.ιTruncLE r ≫ α,
    (isApproximation_of_quasiIso _ m).comp hα⟩

end IsStrictlyPerfect

/-! ### The cover of the lowest term -/

/-- Let `K` be a bounded complex without terms below `n` whose terms above `n` are direct summands
of finite free modules, and `q : A ⟶ K^n` an epimorphism from such a summand. If `K ⟶ L` is an
approximation in the degrees `≥ n`, then `L` has one by a strictly perfect complex. -/
theorem exists_isStrictlyPerfect_isApproximation_of_epi
    {L : CochainComplex (SheafOfModules.{w} R) ℤ}
    (n : ℤ) (h0 : ∀ i, i < n → IsZero (K.X i)) (hb : {i : ℤ | ¬ IsZero (K.X i)}.Finite)
    (hK : ∀ i, n < i → IsDirectSummandOfFiniteFree R (K.X i)) {A : SheafOfModules.{w} R}
    (hA : IsDirectSummandOfFiniteFree R A) (q : A ⟶ K.X n) (hq : Epi q) (α : K ⟶ L)
    (hα : IsApproximation α n) : ∃ P : CochainComplex (SheafOfModules.{w} R) ℤ,
      IsStrictlyPerfect R P ∧ ∃ β : P ⟶ L, IsApproximation β n := by
  have hd (i : ℤ) (hi : (ComplexShape.up ℤ).Rel i n) : K.d i n = 0 :=
    (h0 i (by simp only [ComplexShape.up_Rel] at hi; lia)).eq_of_src _ _
  have hι : IsApproximation (K.bottomCoverι n hd q) n :=
    ⟨fun j hj ↦ HomologicalComplex.isIso_homologyMap_bottomCoverι K n hd q j (by lia)
      (by simp only [CochainComplex.next]; lia),
    HomologicalComplex.epi_homologyMap_bottomCoverι K n hd q n
        (by simp only [CochainComplex.next]; lia)⟩
  refine ⟨K.bottomCover n hd q, ⟨(hb.union (Set.finite_singleton n)).subset fun i hi ↦ ?_, fun i ↦
      ?_⟩,
    _, hι.comp hα⟩
  · by_cases hin : i = n
    · exact .inr hin
    · exact .inl fun hz ↦ hi (hz.of_iso (K.bottomCoverXIsoOfNe n hd q i hin))
  · by_cases hin : i = n
    · exact .of_iso R ((K.bottomCover n hd q).XIsoOfEq hin ≪≫ K.bottomCoverXIsoSelf n hd q) hA
    · refine .of_iso R (K.bottomCoverXIsoOfNe n hd q i hin) ?_
      exact (lt_or_gt_of_ne hin).elim (fun h ↦ .of_isZero (h0 i h)) (hK i)

end
