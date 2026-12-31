/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/OrderedChartIndexing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Cech.OrderedIndexing
public import SchemeTheory.CohomologyOfSchemes.MiddleDegrees

/-!
# Čech cochains of a twisting sheaf and increasing tuples

The sets with `p + 1` elements in `{0, …, n}` correspond to the strictly increasing tuples `i₀ < ⋯ <
i_p`.

## Main definitions

* `DCAG.ProjectiveSpace.Cohomology.OrdTuple`: the strictly increasing tuples.
* `DCAG.ProjectiveSpace.Cohomology.ordChartEquiv`: the isomorphism of the Čech cochains of degree
  `p` with the families of sections indexed by the strictly increasing tuples.

## Main results

* `DCAG.ProjectiveSpace.Cohomology.coe_ordChartEquiv_laurentCechDiffRestrict`: under this
  isomorphism the Čech differential is the alternating sum over the omitted position.

## References

* [Stacks Project, Tag 01FG](https://stacks.math.columbia.edu/tag/01FG)
* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
-/

@[expose] public noncomputable section

universe u

namespace DCAG.ProjectiveSpace.Cohomology

variable {R : Type u} [CommRing R] {n : ℕ} {d : ℤ} {p : ℕ}

/-- The strictly increasing tuples `Fin (p + 1) → Fin (n + 1)`; reducible, for its elements as maps.
-/
abbrev OrdTuple (n p : ℕ) : Type := {i : Fin (p + 1) → Fin (n + 1) // StrictMono i}

/-- A strictly increasing tuple `Fin (p + 1) → Fin (n + 1)` takes `p + 1` distinct values. -/
theorem card_image_univ_of_strictMono {i : Fin (p + 1) → Fin (n + 1)} (hi : StrictMono i) :
    (Finset.image i Finset.univ).card = p + 1 := by
  rw [Finset.card_image_of_injective _ hi.injective, Finset.card_univ, Fintype.card_fin]

/-- The set of values of a tuple is the underlying set of the image of the whole index type. -/
theorem coe_image_univ_eq_range (i : Fin (p + 1) → Fin (n + 1)) :
    (Finset.image i Finset.univ : Set (Fin (n + 1))) = Set.range i := by
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- Listing the values of a strictly increasing tuple in increasing order returns the tuple. -/
theorem orderEmbOfFin_image_univ {i : Fin (p + 1) → Fin (n + 1)} (hi : StrictMono i)
    (h : (Finset.image i Finset.univ).card = p + 1) :
    ⇑((Finset.image i Finset.univ).orderEmbOfFin h) = i :=
  (Finset.orderEmbOfFin_unique h
    (fun x => Finset.mem_image.2 ⟨x, Finset.mem_univ x, rfl⟩) hi).symm

/-- The set of values of the increasing enumeration of a finite set is that set. -/
theorem image_orderEmbOfFin_univ (S : Finset (Fin (n + 1))) (h : S.card = p + 1) :
    Finset.image ⇑(S.orderEmbOfFin h) Finset.univ = S :=
  Finset.coe_injective (by rw [coe_image_univ_eq_range, Finset.range_orderEmbOfFin])

/-- The values of a family indexed by tuples at equal tuples have equal coefficients. -/
theorem coe_congr_ordTuple (f : (i : OrdTuple n p) → twistChart R n d (Set.range i.1))
    {i j : OrdTuple n p} (h : i = j) :
    (f i : (Fin (n + 1) → ℤ) →₀ R) = (f j : (Fin (n + 1) → ℤ) →₀ R) := by
  subst h
  rfl

/-- The family indexed by the strictly increasing tuples of a Čech cochain: the value at a tuple is
that of the cochain at the set of its entries. -/
def ordChartFamily (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (p : ℕ)
    (c : laurentCechCochains R n d p) (i : OrdTuple n p) : twistChart R n d (Set.range i.1) :=
  ⟨(c : LaurentCochain R n) (Finset.image i.1 Finset.univ), by
    rw [← coe_image_univ_eq_range i.1]
    exact (mem_laurentCechCochains.1 c.2).1 _⟩

/-- The coefficients of a value of `ordChartFamily`. -/
@[simp]
theorem coe_ordChartFamily (c : laurentCechCochains R n d p) (i : OrdTuple n p) :
    (ordChartFamily R n d p c i : (Fin (n + 1) → ℤ) →₀ R)
      = (c : LaurentCochain R n) (Finset.image i.1 Finset.univ) :=
  rfl

/-- The Čech cochain of a family indexed by the strictly increasing tuples: its value at a set with
`p + 1` elements is that of the family at the increasing enumeration, and zero at the other sets. -/
def ordChartCochain (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (p : ℕ)
    (f : (i : OrdTuple n p) → twistChart R n d (Set.range i.1)) : LaurentCochain R n :=
  fun S =>
    if h : S.card = p + 1 then
      ↑(f ⟨⇑(S.orderEmbOfFin h), (S.orderEmbOfFin h).strictMono⟩)
    else 0

/-- The value of `ordChartCochain` at a set with `p + 1` elements. -/
@[simp]
theorem ordChartCochain_apply (f : (i : OrdTuple n p) → twistChart R n d (Set.range i.1))
    {S : Finset (Fin (n + 1))} (h : S.card = p + 1) :
    ordChartCochain R n d p f S = ↑(f ⟨⇑(S.orderEmbOfFin h), (S.orderEmbOfFin h).strictMono⟩) :=
  dite_eq_left h

/-- The value of `ordChartCochain` at a set without `p + 1` elements is zero. -/
@[simp]
theorem ordChartCochain_apply_of_card_ne
    (f : (i : OrdTuple n p) → twistChart R n d (Set.range i.1))
    {S : Finset (Fin (n + 1))} (h : S.card ≠ p + 1) :
    ordChartCochain R n d p f S = 0 :=
  dite_eq_right h

/-- The family `ordChartCochain` is a Čech cochain of degree `p`. -/
theorem ordChartCochain_mem (f : (i : OrdTuple n p) → twistChart R n d (Set.range i.1)) :
    ordChartCochain R n d p f ∈ laurentCechCochains R n d p := by
  refine ⟨fun S => ?_, fun S hS => ordChartCochain_apply_of_card_ne f hS⟩
  by_cases h : S.card = p + 1
  · rw [ordChartCochain_apply f h, ← Finset.range_orderEmbOfFin S h]
    exact (f ⟨⇑(S.orderEmbOfFin h), (S.orderEmbOfFin h).strictMono⟩).2
  · rw [ordChartCochain_apply_of_card_ne f h]
    exact zero_mem _

/-- The isomorphism of the Čech cochains of degree `p` of `𝒪(d)` with the families of sections
indexed by the strictly increasing tuples. -/
def ordChartEquiv (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (p : ℕ) :
    laurentCechCochains R n d p ≃ₗ[R]
      ((i : OrdTuple n p) → twistChart R n d (Set.range i.1)) where
  toFun := ordChartFamily R n d p
  map_add' _ _ := funext fun _ => Subtype.ext rfl
  map_smul' _ _ := funext fun _ => Subtype.ext rfl
  invFun f := ⟨ordChartCochain R n d p f, ordChartCochain_mem f⟩
  left_inv c := Subtype.ext (funext fun S => by
    change ordChartCochain R n d p (ordChartFamily R n d p c) S = (c : LaurentCochain R n) S
    by_cases h : S.card = p + 1
    · rw [ordChartCochain_apply _ h, coe_ordChartFamily]
      exact congrArg (c : LaurentCochain R n) (image_orderEmbOfFin_univ S h)
    · rw [ordChartCochain_apply_of_card_ne _ h]
      exact ((mem_laurentCechCochains.1 c.2).2 S h).symm)
  right_inv f := funext fun i => Subtype.ext (by
    change ordChartCochain R n d p f (Finset.image i.1 Finset.univ)
      = (f i : (Fin (n + 1) → ℤ) →₀ R)
    rw [ordChartCochain_apply f (card_image_univ_of_strictMono i.2)]
    exact coe_congr_ordTuple f
      (Subtype.ext (orderEmbOfFin_image_univ i.2 (card_image_univ_of_strictMono i.2))))

/-- The value of `ordChartEquiv` at a tuple is the value of the cochain at the set of its entries.
-/
@[simp]
theorem coe_ordChartEquiv_apply (c : laurentCechCochains R n d p) (i : OrdTuple n p) :
    ((ordChartEquiv R n d p c i : twistChart R n d (Set.range i.1)) : (Fin (n + 1) → ℤ) →₀ R)
      = (c : LaurentCochain R n) (Finset.image i.1 Finset.univ) :=
  rfl

/-- On the families indexed by strictly increasing tuples, the Čech differential is the alternating
sum over the omitted position. -/
theorem coe_ordChartEquiv_laurentCechDiffRestrict (c : laurentCechCochains R n d p)
    (i : OrdTuple n (p + 1)) :
    ((ordChartEquiv R n d (p + 1) (laurentCechDiffRestrict R n d p c) i :
        twistChart R n d (Set.range i.1)) : (Fin (n + 1) → ℤ) →₀ R)
      = ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          ((ordChartEquiv R n d p c ⟨i.1 ∘ j.succAbove, i.2.comp (Fin.strictMono_succAbove j)⟩ :
              twistChart R n d (Set.range (i.1 ∘ j.succAbove))) : (Fin (n + 1) → ℤ) →₀ R) := by
  have hS : (Finset.image i.1 Finset.univ).card = p + 1 + 1 :=
    card_image_univ_of_strictMono i.2
  have hemb : ⇑((Finset.image i.1 Finset.univ).orderEmbOfFin hS) = i.1 :=
    orderEmbOfFin_image_univ i.2 hS
  rw [coe_ordChartEquiv_apply, laurentCechDiffRestrict_coe, laurentCechDiff_apply,
    Finset.sum_image i.2.injective.injOn]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : i.1 j = (Finset.image i.1 Finset.univ).orderEmbOfFin hS j :=
    (congrFun hemb j).symm
  have hmem := (Finset.image i.1 Finset.univ).orderEmbOfFin_mem hS j
  have hcard : ((Finset.image i.1 Finset.univ).erase
      ((Finset.image i.1 Finset.univ).orderEmbOfFin hS j)).card = p + 1 := by
    have := Finset.card_erase_of_mem hmem
    lia
  have hsign : Cech.cechSign (Finset.image i.1 Finset.univ) (i.1 j) = (-1 : ℤ) ^ (j : ℕ) := by
    rw [hj]
    exact Cech.cechSign_orderEmbOfFin _ hS j
  have herase : (Finset.image i.1 Finset.univ).erase (i.1 j)
      = Finset.image (i.1 ∘ j.succAbove) Finset.univ := by
    rw [hj, ← image_orderEmbOfFin_univ _ hcard,
      Cech.orderEmbOfFin_erase (Finset.image i.1 Finset.univ) hS j hcard, hemb]
  rw [hsign, herase, coe_ordChartEquiv_apply]

end DCAG.ProjectiveSpace.Cohomology

end
