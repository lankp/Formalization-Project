/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Tags.Attribute
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# The top degree of a bounded above object of a derived category

For a nonzero object $E$ of $D^-(\mathcal{A})$, the largest degree $i$ with $H^i(E) \neq 0$.

## Main definitions

* `DerivedCategory.sup`: the supremum of the degrees $i$ with $H^i(E) \neq 0$.

## Main results

* `DerivedCategory.isGreatest_sup`: for a nonzero bounded above object the supremum is attained.
* `DerivedCategory.sup_eq_iff`: it is the only degree with $H^i(E) \neq 0$ above which the
  cohomology vanishes.
* `DerivedCategory.isLE_iff_sup_le`: $E$ lies in $D^{\le n}$ exactly when its supremum is at most
  $n$.

## Implementation notes

The supremum is defined for every object, as an integer; it has a meaning only for a nonzero object
of $D^-(\mathcal{A})$, `DerivedCategory.TStructure.t.minus` in Mathlib.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Definition 3.1.

## Tags

derived category, cohomology, bounded above
-/

open CategoryTheory Limits

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- **Definition 3.1** (`def:sup_for_abelian_bounded_above`).  The largest degree in which the
cohomology of a nonzero object `E` of $D^-(\mathcal{A})$ does not vanish
(`DerivedCategory.isGreatest_sup`).

Source statement: Let $\mathcal{A}$ be an abelian category.  For a nonzero
$E \in D^-(\mathcal{A})$,
$\operatorname{sup}(E):=\max\{i\in\mathbb{Z}: H^i(E)\neq 0\}$. -/
@[paper Lan26k "def:sup_for_abelian_bounded_above"]
noncomputable def sup (E : DerivedCategory C) : ℤ :=
  sSup {i | ¬ IsZero ((homologyFunctor C i).obj E)}

/-- An object with a degree of nonzero cohomology above which the cohomology vanishes. -/
theorem sup_eq_of_isGreatest {E : DerivedCategory C} {n : ℤ}
    (h : IsGreatest {i | ¬ IsZero ((homologyFunctor C i).obj E)} n) : E.sup = n :=
  h.csSup_eq

/-- A nonzero object of a derived category has nonzero cohomology in some degree. -/
theorem exists_not_isZero_homology {E : DerivedCategory C} (hE : ¬ IsZero E) :
    ∃ i, ¬ IsZero ((homologyFunctor C i).obj E) := by
  by_contra! h
  have : E.IsLE 0 := (isLE_iff E 0).2 fun i _ ↦ h i
  have : E.IsGE 1 := (isGE_iff E 1).2 fun i _ ↦ h i
  exact hE (TStructure.t.isZero E 0 1 zero_lt_one)

/-- The supremum of a nonzero object of $D^-(\mathcal{A})$ is a maximum. -/
theorem isGreatest_sup {E : DerivedCategory C} (hE : ¬ IsZero E) (hE' : TStructure.t.minus E) :
    IsGreatest {i | ¬ IsZero ((homologyFunctor C i).obj E)} E.sup := by
  obtain ⟨n, hn⟩ := hE'
  have hb : BddAbove {i | ¬ IsZero ((homologyFunctor C i).obj E)} :=
    ⟨n, fun i hi ↦ not_lt.1 fun h ↦ hi (E.isZero_of_isLE n i h)⟩
  exact ⟨Int.csSup_mem (exists_not_isZero_homology hE) hb, fun _ hi ↦ le_csSup hb hi⟩

/-- The cohomology of a nonzero object of $D^-(\mathcal{A})$ in its top degree is nonzero. -/
theorem not_isZero_homology_sup {E : DerivedCategory C} (hE : ¬ IsZero E)
    (hE' : TStructure.t.minus E) : ¬ IsZero ((homologyFunctor C E.sup).obj E) :=
  (isGreatest_sup hE hE').1

/-- The cohomology of an object of $D^-(\mathcal{A})$ vanishes above its top degree. -/
theorem isLE_sup {E : DerivedCategory C} (hE : ¬ IsZero E) (hE' : TStructure.t.minus E) :
    E.IsLE E.sup :=
  (isLE_iff E _).2 fun _ hi ↦ not_not.1 fun h ↦ hi.not_ge ((isGreatest_sup hE hE').2 h)

/-- A nonzero object of $D^-(\mathcal{A})$ lies in $D^{\le n}$ exactly when its top degree is at
most `n`. -/
theorem isLE_iff_sup_le {E : DerivedCategory C} (hE : ¬ IsZero E) (hE' : TStructure.t.minus E)
    (n : ℤ) : E.IsLE n ↔ E.sup ≤ n := by
  refine ⟨fun h ↦ not_lt.1 fun hn ↦ not_isZero_homology_sup hE hE' (E.isZero_of_isLE n _ hn),
    fun h ↦ (isLE_iff E n).2 fun i hi ↦ ?_⟩
  have := isLE_sup hE hE'
  exact E.isZero_of_isLE E.sup i (h.trans_lt hi)

/-- The supremum of an object of $D^{\le n}$ with nonzero cohomology in degree `n` is `n`. -/
theorem sup_eq_of_isLE {E : DerivedCategory C} (n : ℤ) [E.IsLE n]
    (h : ¬ IsZero ((homologyFunctor C n).obj E)) : E.sup = n :=
  sup_eq_of_isGreatest ⟨h, fun i hi ↦ not_lt.1 fun hn ↦ hi (E.isZero_of_isLE n i hn)⟩

/-- The supremum of a nonzero object of $D^-(\mathcal{A})$ is the only degree of nonzero cohomology
above which the cohomology vanishes. -/
theorem sup_eq_iff {E : DerivedCategory C} (hE : ¬ IsZero E) (hE' : TStructure.t.minus E) (n : ℤ) :
    E.sup = n ↔ IsGreatest {i | ¬ IsZero ((homologyFunctor C i).obj E)} n :=
  ⟨fun h ↦ h ▸ isGreatest_sup hE hE', sup_eq_of_isGreatest⟩

/-- Isomorphic objects have the same supremum. -/
theorem sup_eq_of_iso {E F : DerivedCategory C} (e : E ≅ F) : E.sup = F.sup :=
  congrArg sSup (Set.ext fun i ↦ not_congr ((homologyFunctor C i).mapIso e).isZero_iff)

end DerivedCategory
