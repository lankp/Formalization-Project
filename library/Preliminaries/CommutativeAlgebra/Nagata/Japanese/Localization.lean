/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Nagata/Japanese/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Nagata.JapaneseCriteria
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Localizations of Nagata rings

## Main results

* `isNagataRing_of_isLocalization`: a localization of a Nagata ring is a Nagata ring.

## References

* [Stacks Project, Tag 032U](https://stacks.math.columbia.edu/tag/032U)
-/

@[expose] public section

universe u

/-- A localization of a Nagata ring is a Nagata ring. -/
@[stacks 032U, ega "IV 7.7.2"]
theorem isNagataRing_of_isLocalization (R : Type u) [CommRing R] (M : Submonoid R) (T : Type u)
    [CommRing T] [Algebra R T] [IsLocalization M T] (hR : IsNagataRing R) :
    IsNagataRing T := by
  refine ⟨IsLocalization.isNoetherianRing M T hR.isNoetherianRing, ?_⟩
  intro q hq
  set p : Ideal R := q.comap (algebraMap R T) with hp
  have hpprime : p.IsPrime := Ideal.comap_isPrime (algebraMap R T) q
  let : Algebra (R ⧸ p) (T ⧸ q) := (Ideal.quotientMap q (algebraMap R T) (le_refl _)).toAlgebra
  have hloc : IsLocalization (M.map (Ideal.Quotient.mk p)) (T ⧸ q) := by
    apply
      IsLocalization.of_surjective M T (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
        (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
    · -- compatibility square
      ext x
      simp only [RingHom.comp_apply]
      exact (Ideal.quotientMap_mk).symm
    · -- kernel inclusion
      rw [Ideal.mk_ker, Ideal.mk_ker]
      have := IsLocalization.map_under M T q
      rw [← this]
  exact (isN1_and_isJapaneseRing_of_isLocalization (M.map (Ideal.Quotient.mk p)) (T ⧸ q)).2
    (hR.isJapaneseRing_quotient p)
