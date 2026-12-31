/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/BoundedComplex.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/BoundedAboveCohomology.lean and
StacksFrontier/Topology/Sheaves/Cohomology/PseudoCoherent/CohomologyBoundedAbove.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
import Mathlib.Data.Int.Interval
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Triangle
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
import Preliminaries.DerivedCategories.DerivedCategory.BoundedComplexInduction
import Preliminaries.DerivedCategories.OperationsOnFullSubcategories

/-!
# Pseudo-coherence from the terms and from the cohomology of a complex

Let `X` be a ringed space. A bounded complex of `O_X`-modules `K` is `m`-pseudo-coherent if `Kⁱ` is
`(m - i)`-pseudo-coherent for all `i`. An object `E` of the derived category whose cohomology is
bounded above is `m`-pseudo-coherent if `Hⁱ(E)` is `(m - i)`-pseudo-coherent for all `i ≥ m`.

## Main results

* `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_Q_of_bounded`: the terms.
* `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_isLE_homology`: the cohomology.

## References

* [Stacks Project, Tag 09V7](https://stacks.math.columbia.edu/tag/09V7)
* [Stacks Project, Tag 09V8](https://stacks.math.columbia.edu/tag/09V8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated StrictlyPerfect
open DerivedCategory (singleFunctor homologyFunctor)

universe d u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u, u}} [HasDerivedCategory.{d} (OXMod.{u, u} X)]

/-- If a module `M` placed in degree `0` is `(m - j)`-pseudo-coherent, then `M` placed in degree `j`
is `m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_singleFunctor_of_singleFunctor_zero (M : OXMod.{u, u} X)
    (m j : ℤ) (h : IsPseudoCoherentFrom ((singleFunctor (OXMod.{u, u} X) 0).obj M) (m - j)) :
    IsPseudoCoherentFrom ((singleFunctor (OXMod.{u, u} X) j).obj M) m := by
  have h' : IsPseudoCoherentFrom
      (((singleFunctor (OXMod.{u, u} X) 0).obj M)⟦(-j : ℤ)⟧) m := by
    simpa using h.shift (-j)
  exact h'.of_iso
    (((DerivedCategory.singleFunctors (OXMod.{u, u} X)).shiftIso (-j) j 0 (by lia)).app M)

/-- A bounded complex `K` is `m`-pseudo-coherent if for all `i` the term `Kⁱ`, placed in degree `i`,
is `m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_Q_of_bounded (m : ℤ) (K : CochainComplex (OXMod.{u, u} X) ℤ)
    (hbdd : ∃ a b : ℤ, (∀ p : ℤ, p < a → IsZero (K.X p)) ∧ ∀ p : ℤ, b < p → IsZero (K.X p))
    (hK : ∀ i : ℤ, IsPseudoCoherentFrom ((singleFunctor (OXMod.{u, u} X) i).obj (K.X i)) m) :
    IsPseudoCoherentFrom (DerivedCategory.Q.obj K) m := by
  obtain ⟨a, b, ha, hb⟩ := hbdd
  exact DCAG.DerivedCategory.BoundedInduction.property_of_bounded_complex
    (fun E : DerivedCategory (OXMod.{u, u} X) ↦ IsPseudoCoherentFrom E m) (fun e h ↦ h.of_iso e)
    (fun _ h ↦ (isPseudoCoherent_of_isZero h).isPseudoCoherentFrom m)
    (fun _ hS h₁ h₃ ↦ isPseudoCoherentFrom_obj₂_of_distinguished m _
      (DerivedCategory.triangleOfSES_distinguished hS) h₁ h₃) K
    ((Set.finite_Icc a b).subset fun i hi ↦
      ⟨not_lt.1 fun h ↦ hi (ha i h), not_lt.1 fun h ↦ hi (hb i h)⟩) hK

/-- Let `E` be an object whose cohomology is concentrated in degree `a`. If `Hᵃ(E)` is
`(m - a)`-pseudo-coherent, then `E` is `m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_of_isGE_of_isLE (E : DerivedCategory (OXMod.{u, u} X))
    (a m : ℤ) [E.IsGE a] [E.IsLE a]
    (h : IsPseudoCoherentFrom ((singleFunctor (OXMod.{u, u} X) 0).obj
      ((homologyFunctor (OXMod.{u, u} X) a).obj E)) (m - a)) :
    IsPseudoCoherentFrom E m := by
  obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE E a
  exact (isPseudoCoherentFrom_singleFunctor_of_singleFunctor_zero _ m a h).of_iso
    ((singleFunctor (OXMod.{u, u} X) a).mapIso ((homologyFunctor (OXMod.{u, u} X) a).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (OXMod.{u, u} X) a).app Y) ≪≫ e.symm)

/-- Let `E` be an object with cohomology in degrees `≤ d` only. If `Hᵈ(E)` is
`(m - d)`-pseudo-coherent, then `τ^{≥ d} E` is `m`-pseudo-coherent. -/
private theorem isPseudoCoherentFrom_truncGE_obj (E : DerivedCategory (OXMod.{u, u} X))
    (d m : ℤ) [E.IsLE d]
    (h : IsPseudoCoherentFrom ((singleFunctor (OXMod.{u, u} X) 0).obj
      ((homologyFunctor (OXMod.{u, u} X) d).obj E)) (m - d)) :
    IsPseudoCoherentFrom ((DerivedCategory.TStructure.t.truncGE d).obj E) m := by
  have := DerivedCategory.isIso_homologyMap_truncGEπ_app d d le_rfl E
  exact isPseudoCoherentFrom_of_isGE_of_isLE _ d m
    (h.of_iso ((singleFunctor (OXMod.{u, u} X) 0).mapIso
      (asIso ((homologyFunctor (OXMod.{u, u} X) d).map
        ((DerivedCategory.TStructure.t.truncGEπ d).app E)))))

/-- The case of `isPseudoCoherentFrom_of_isLE_homology` with `b = m - 1 + n`. -/
private theorem isPseudoCoherentFrom_of_isLE_homology_aux (m : ℤ) (n : ℕ)
    (E : DerivedCategory (OXMod.{u, u} X)) (hE : E.IsLE (m - 1 + n))
    (h : ∀ i : ℤ, m ≤ i → IsPseudoCoherentFrom ((singleFunctor (OXMod.{u, u} X) 0).obj
      ((homologyFunctor (OXMod.{u, u} X) i).obj E)) (m - i)) :
    IsPseudoCoherentFrom E m := by
  induction n generalizing E with
  | zero =>
    exact isPseudoCoherentFrom_of_isZero_homology_ge _ m fun j hj ↦
      DerivedCategory.isZero_of_isLE E (m - 1 + (0 : ℕ)) j (by lia)
  | succ n ih =>
    have : E.IsLE (m + n) := by rwa [show m + n = m - 1 + (n + 1 : ℕ) by lia]
    have hLT : ((DerivedCategory.TStructure.t.truncLT (m + n)).obj E).IsLE (m - 1 + n) :=
      DerivedCategory.TStructure.t.isLE_truncLT_obj ..
    refine isPseudoCoherentFrom_obj₂_of_distinguished m _
      (DerivedCategory.TStructure.t.triangleLTGE_distinguished (m + n) E) (ih _ hLT fun i hi ↦ ?_)
      (isPseudoCoherentFrom_truncGE_obj E (m + n) m (h _ (by lia)))
    obtain hin | hin := lt_or_ge i (m + n)
    · have := DerivedCategory.isIso_homologyMap_truncLTι_app (m + n) i hin E
      exact (h i hi).of_iso ((singleFunctor (OXMod.{u, u} X) 0).mapIso
        (asIso ((homologyFunctor (OXMod.{u, u} X) i).map
          ((DerivedCategory.TStructure.t.truncLTι (m + n)).app E))).symm)
    · exact (isPseudoCoherent_of_isZero ((singleFunctor (OXMod.{u, u} X) 0).map_isZero
        (DerivedCategory.isZero_of_isLE ((DerivedCategory.TStructure.t.truncLT (m + n)).obj E)
          (m - 1 + n) i (by lia)))).isPseudoCoherentFrom _

/-- Let `E` be an object with cohomology in degrees `≤ b` only. If `Hⁱ(E)` is
`(m - i)`-pseudo-coherent for all `i ≥ m`, then `E` is `m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_of_isLE_homology (E : DerivedCategory (OXMod.{u, u} X)) (m b : ℤ)
    (hLE : E.IsLE b)
    (hcoh : ∀ i : ℤ, m ≤ i → IsPseudoCoherentFrom ((singleFunctor (OXMod.{u, u} X) 0).obj
      ((homologyFunctor (OXMod.{u, u} X) i).obj E)) (m - i)) :
    IsPseudoCoherentFrom E m :=
  isPseudoCoherentFrom_of_isLE_homology_aux m (b - m + 1).toNat E
    (DerivedCategory.TStructure.t.isLE_of_le E b _ (by lia)) hcoh

end AlgebraicGeometry.RingedSpace

end
