/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/CohomologyBoundedAbove.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; shorter proofs; docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CohomologyOnSites.PseudoCoherent.BoundedAboveApproximations
public import Preliminaries.CohomologyOnSites.PseudoCoherent.DistinguishedTriangles
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherenceAlongAnExactFunctor
public import Preliminaries.CohomologyOnSites.PseudoCoherent.TriangulatedSubcategory
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.DerivedCategories.OperationsOnFullSubcategories
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact

/-!
# Pseudo-coherence from the cohomology

Let `(C, O)` be a ringed site and `E` an object of `D(O)` whose cohomology is bounded above. If the
module `H^i(E)`, placed in the degree `0`, is `(m - i)`-pseudo-coherent for all `i ≥ m`, then `E` is
`m`-pseudo-coherent (compare Tag 09V8).

## Main results

* `AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_singleFunctor`: a module placed in another
  degree.
* `AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_of_homology_of_boundedAbove`

## References

* [Stacks Project, Tag 09V8](https://stacks.math.columbia.edu/tag/09V8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DerivedCategory (singleFunctor homologyFunctor)
open DerivedCategory.TStructure (t)

universe u v w d

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w})
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasDerivedCategory.{d} (SheafOfModules.{w} (ringSheaf X.O))]

/-- If the module `M`, placed in the degree `0`, is `(m - j)`-pseudo-coherent, then `M`, placed in
the degree `j`, is `m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_singleFunctor (M : SheafOfModules.{w} (ringSheaf X.O)) (m j : ℤ)
    (h : X.IsPseudoCoherentFrom ((singleFunctor _ 0).obj M) (m - j)) :
    X.IsPseudoCoherentFrom ((singleFunctor _ j).obj M) m := by
  refine X.isPseudoCoherentFrom_of_iso m ?_
    (((DerivedCategory.singleFunctors _).shiftIso (-j) j 0 (by lia)).symm.app M)
  simpa using (X.isPseudoCoherentFrom_shift_iff (m - j) (-j) _).2 h

variable {X} in
/-- Let `E` be an object without cohomology above `a`.  If `H^a(E)`, placed in the degree `0`, is
`(m - a)`-pseudo-coherent, then `τ_{≥ a}(E)` is `m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_truncGE (E : DerivedCategory (SheafOfModules.{w} (ringSheaf X.O)))
    (a m : ℤ) [E.IsLE a]
    (h : X.IsPseudoCoherentFrom ((singleFunctor _ 0).obj ((homologyFunctor _ a).obj E)) (m - a)) :
    X.IsPseudoCoherentFrom ((t.truncGE a).obj E) m := by
  obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
      ((t.truncGE a).obj E) a
  have := DerivedCategory.isIso_homologyMap_truncGEπ_app a a le_rfl E
  let i := asIso ((homologyFunctor _ a).map ((t.truncGEπ a).app E)) ≪≫
    (homologyFunctor _ a).mapIso e ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ a).app
      Y
  exact X.isPseudoCoherentFrom_of_iso m (X.isPseudoCoherentFrom_singleFunctor _ m a h)
    (e ≪≫ (singleFunctor _ a).mapIso i.symm)

/-- Let `E` be an object of `D(O)` without cohomology above `b`. If `H^i(E)`, placed in the degree
`0`, is `(m - i)`-pseudo-coherent for all `i ≥ m`, then `E` is `m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_of_homology_of_boundedAbove
    (E : DerivedCategory (SheafOfModules.{w} (ringSheaf X.O))) (m b : ℤ)
    (hb : ∀ i, b < i → IsZero ((homologyFunctor _ i).obj E))
    (h : ∀ i, m ≤ i →
      X.IsPseudoCoherentFrom ((singleFunctor _ 0).obj ((homologyFunctor _ i).obj E)) (m - i)) :
    X.IsPseudoCoherentFrom E m := by
  suffices H : ∀ (n : ℕ) (E : DerivedCategory (SheafOfModules.{w} (ringSheaf X.O))),
      E.IsLE (m - 1 + n) → (∀ i, m ≤ i → X.IsPseudoCoherentFrom
        ((singleFunctor _ 0).obj ((homologyFunctor _ i).obj E)) (m - i)) →
      X.IsPseudoCoherentFrom E m from
    H (b - m + 1).toNat E ((DerivedCategory.isLE_iff E _).2 fun i hi ↦ hb i (by lia)) h
  intro n
  induction n with
  | zero =>
    intro E hE _
    have : E.IsLE (m - 1) := by simpa using hE
    simpa using X.isPseudoCoherentFrom_of_isLE E (m - 1)
  | succ n ih =>
    intro E hE h
    let a := m + n
    have : E.IsLE a := by convert hE using 1; push_cast; lia
    have hlt : ((t.truncLT a).obj E).IsLE (m - 1 + n) := t.isLE_truncLT_obj E a _ (by lia)
    refine X.isPseudoCoherentFrom_of_distinguished_two m _ (t.triangleLTGE_distinguished a E)
      (ih _ hlt fun i hi ↦ ?_) (isPseudoCoherentFrom_truncGE E a m (h a (by lia)))
    by_cases hia : i < a
    · have : IsIso ((homologyFunctor _ i).map ((t.truncLTι a).app E)) :=
        DerivedCategory.isIso_homologyMap_truncLTι_app a i hia E
      let e := asIso ((homologyFunctor _ i).map ((t.truncLTι a).app E))
      exact X.isPseudoCoherentFrom_of_iso _ (h i hi) ((singleFunctor _ 0).mapIso e)
    · exact X.isPseudoCoherentFrom_of_isZero _ _ (Functor.map_isZero _
        (DerivedCategory.isZero_of_isLE _ (m - 1 + n) i (by lia) (hX := hlt)))

end AlgebraicGeometry.RingedSite

end
