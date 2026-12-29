/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/Generators.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
public import Mathlib.CategoryTheory.Triangulated.Generators
import Mathlib.CategoryTheory.ObjectProperty.ClosureShift
import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Mathlib.CategoryTheory.Triangulated.Triangulated
import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init
public import Preliminaries.DerivedCategories.OperationsOnFullSubcategories
public import Preliminaries.DerivedCategories.Quotient
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Generators of triangulated categories

## Main definitions

* `CategoryTheory.ObjectProperty.IsWeakTriangulatedGenerator`: the shifts of the objects of `P`
  detect zero objects.
* `DCAG.TriangulatedGenerators.shiftCat`: the shifts of an object `E`.
* `DCAG.TriangulatedGenerators.gen₁`: the summands of finite direct sums of these shifts.
* `DCAG.TriangulatedGenerators.genN`: the objects built from them in finitely many extensions.
* `DCAG.TriangulatedGenerators.gen`: the subcategory `⟨E⟩`, the union of these.

## Main results

* `CategoryTheory.ObjectProperty.triangEnvelope_eq_iSup_and_isSaturated_and_le_iff`: `⟨P⟩` is the
  smallest strictly full, saturated triangulated subcategory that contains `P`, and the union of the
  subcategories `smd(add(P[-m, m])^{⋆ n})`.
* `CategoryTheory.ObjectProperty.isWeakTriangulatedGenerator_iff`: `P` is a weak generator if and
  only if every nonzero object `K` has a nonzero map `E ⟶ K⟦n⟧` with `E` in `P`.
* `DCAG.TriangulatedGenerators.hom_vanishing_iff_gen`: `Hom(E, K⟦i⟧) = 0` for all `i` if and only if
  `Hom(E', K) = 0` for all `E'` in `⟨E⟩`.

## References

* [Stacks Project, Tag 05RB](https://stacks.math.columbia.edu/tag/05RB)
* [Stacks Project, Tag 09SJ](https://stacks.math.columbia.edu/tag/09SJ)
* [Stacks Project, Tag 09SK](https://stacks.math.columbia.edu/tag/09SK)
* [Stacks Project, Tag 0ATG](https://stacks.math.columbia.edu/tag/0ATG)
* [Stacks Project, Tag 0FX9](https://stacks.math.columbia.edu/tag/0FX9)
* [Bondal and Van den Bergh, *Generators and representability of functors in commutative and
  noncommutative geometry*][bondal_vandenbergh_2003]
-/

section

@[expose] public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

/-! ### Finitariness of the closure operations -/

section Lattice

variable {α : Type*} [CompleteLattice α]

/-- A family `F` monotone in each of two indices ranging over a directed preorder has the
same supremum as its diagonal. -/
private lemma iSup_iSup_eq_iSup_diag {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    {F : ι → ι → α} (hF : ∀ ⦃i i' j j'⦄, i ≤ i' → j ≤ j' → F i j ≤ F i' j') :
    ⨆ i, ⨆ j, F i j = ⨆ i, F i i :=
  le_antisymm (iSup₂_le fun i j ↦
      let ⟨k, hik, hjk⟩ := exists_ge_ge i j
      (hF hik hjk).trans (le_iSup (fun k ↦ F k k) k))
    (iSup_mono fun i ↦ le_iSup (F i) i)

variable (Q : ℤ → α)

/-- The supremum of `Q` over the interval `[-m, m]` increases with `m`. -/
private lemma monotone_biSup_Icc_natCast :
    Monotone fun m : ℕ ↦ ⨆ i ∈ Set.Icc (-(m : ℤ)) (m : ℤ), Q i := fun _ _ _ ↦
  biSup_mono (Set.Icc_subset_Icc (by omega) (by omega))

/-- Every integer lies in `[-m, m]` for some natural number `m`, so the suprema of `Q` over
these intervals exhaust the supremum of `Q` over all of `ℤ`. -/
private lemma iSup_biSup_Icc_natCast :
    ⨆ m : ℕ, ⨆ i ∈ Set.Icc (-(m : ℤ)) (m : ℤ), Q i = ⨆ i, Q i :=
  le_antisymm (iSup_le fun _ ↦ iSup₂_le fun i _ ↦ le_iSup Q i)
    (iSup_le fun i ↦ le_iSup_of_le i.natAbs (le_iSup₂_of_le i ⟨by omega, by omega⟩ le_rfl))

end Lattice

section Finitary

variable {C : Type*} [Category C]

/-- The closure under retracts commutes with arbitrary suprema. -/
private lemma retractClosure_iSup {ι : Sort*} (Q : ι → ObjectProperty C) :
    (⨆ i, Q i).retractClosure = ⨆ i, (Q i).retractClosure := by
  refine le_antisymm ?_ (iSup_le fun i ↦ monotone_retractClosure (le_iSup Q i))
  rintro X ⟨Y, hY, ⟨r⟩⟩
  rw [prop_iSup_iff] at hY ⊢
  obtain ⟨i, hi⟩ := hY
  exact ⟨i, Y, hi, ⟨r⟩⟩

/-- The closure under limits of *finite* shapes is finitary: it commutes with the supremum
of a monotone family of properties indexed by a nonempty directed preorder. -/
private lemma limitsClosure_iSup {β : Type*} (J : β → Type*) [∀ b, Category (J b)]
    [∀ b, Finite (J b)] {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {Q : ι → ObjectProperty C} (hQ : Monotone Q) :
    (⨆ i, Q i).limitsClosure J = ⨆ i, (Q i).limitsClosure J := by
  refine le_antisymm ?_ (iSup_le fun i ↦ limitsClosure_monotone _ (le_iSup Q i))
  intro X hX
  induction hX with
  | of_mem X hX =>
      rw [prop_iSup_iff] at hX ⊢
      obtain ⟨i, hi⟩ := hX
      exact ⟨i, le_limitsClosure _ _ _ hi⟩
  | of_isoClosure e hX ih =>
      rw [prop_iSup_iff] at ih ⊢
      obtain ⟨i, hi⟩ := ih
      exact ⟨i, prop_of_iso _ e hi⟩
  | of_limitPresentation pres h ih =>
      choose f hf using fun j ↦ (prop_iSup_iff _ _).mp (ih j)
      obtain ⟨M, hM⟩ := Finite.exists_le f
      rw [prop_iSup_iff]
      exact ⟨M, .of_limitPresentation pres fun j ↦
        limitsClosure_monotone _ (hQ (hM j)) _ (hf j)⟩

/-- The closure under finite direct sums is finitary. -/
private lemma binaryProductsClosure_iSup {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {Q : ι → ObjectProperty C} (hQ : Monotone Q) :
    (⨆ i, Q i).binaryProductsClosure = ⨆ i, (Q i).binaryProductsClosure :=
  limitsClosure_iSup _ hQ

/-- The closure under shifts already contains the closure under isomorphisms. -/
private lemma shiftClosure_isoClosure {A : Type*} [AddMonoid A] [HasShift C A]
    (P : ObjectProperty C) : P.isoClosure.shiftClosure A = P.shiftClosure A :=
  le_antisymm (by rw [shiftClosure_le_iff, isoClosure_le_iff]; exact le_shiftClosure P)
    (monotone_shiftClosure P.le_isoClosure)

/-- The closure of `P` under shifts is the increasing union of the shifts of `P` in the
ranges `[-m, m]`. -/
private lemma iSup_biSup_shift_Icc_eq_shiftClosure [HasShift C ℤ] (P : ObjectProperty C) :
    ⨆ m : ℕ, (⨆ i ∈ Set.Icc (-(m : ℤ)) (m : ℤ), P.isoClosure.shift i) = P.shiftClosure ℤ := by
  rw [iSup_biSup_Icc_natCast, ← shiftClosure_eq_iSup, shiftClosure_isoClosure]

end Finitary

section BoundedShifts

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- The extension product commutes with arbitrary suprema in its first variable: an
extension of a fixed `B` by an object satisfying one of the `A i` is an extension of `B` by
an object satisfying `A i` for a single `i`. -/
private lemma extensionProduct_iSup_left {ι : Sort*} (A : ι → ObjectProperty C)
    (B : ObjectProperty C) :
    extensionProduct (⨆ i, A i) B = ⨆ i, extensionProduct (A i) B := by
  refine le_antisymm ?_ (iSup_le fun i ↦ monotone_extensionProduct_left _ (le_iSup A i))
  rintro X ⟨Y, Z, f, g, h, hT, hY, hZ⟩
  rw [prop_iSup_iff] at hY ⊢
  obtain ⟨i, hi⟩ := hY
  exact ⟨i, Y, Z, f, g, h, hT, hi, hZ⟩

/-- The extension product commutes with arbitrary suprema in its second variable. -/
private lemma extensionProduct_iSup_right {ι : Sort*} (A : ObjectProperty C)
    (B : ι → ObjectProperty C) :
    extensionProduct A (⨆ i, B i) = ⨆ i, extensionProduct A (B i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ monotone_extensionProduct_right _ (le_iSup B i))
  rintro X ⟨Y, Z, f, g, h, hT, hY, hZ⟩
  rw [prop_iSup_iff] at hZ ⊢
  obtain ⟨i, hi⟩ := hZ
  exact ⟨i, Y, Z, f, g, h, hT, hY, hi⟩

/-- Iterated extension products are finitary: `n` extensions of members of a monotone family
indexed by a directed preorder can be performed inside a single member of the family. -/
private lemma extensionProductIter_iSup {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    {Q : ι → ObjectProperty C} (hQ : Monotone Q) (n : ℕ) :
    (⨆ i, Q i).extensionProductIter n = ⨆ i, (Q i).extensionProductIter n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [extensionProductIter_succ, ih, extensionProduct_iSup_left]
      simp only [extensionProduct_iSup_right, extensionProductIter_succ]
      exact iSup_iSup_eq_iSup_diag fun _ _ _ _ h h' ↦
        (monotone_extensionProduct_left _ (hQ h)).trans
          (monotone_extensionProduct_right _ (monotone_extensionProductIter (hQ h') n))

/-- The three finitariness lemmas at once: the objects reachable from a supremum of a
monotone family `Q` by finite direct sums, `n` extensions and retracts are those reachable
in the same way from a single `Q i`. -/
private lemma retractClosure_extensionProductIter_binaryProductsClosure_iSup {ι : Type*}
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {Q : ι → ObjectProperty C} (hQ : Monotone Q)
    (n : ℕ) :
    ((⨆ i, Q i).binaryProductsClosure.extensionProductIter n).retractClosure =
      ⨆ i, ((Q i).binaryProductsClosure.extensionProductIter n).retractClosure := by
  rw [binaryProductsClosure_iSup hQ,
    extensionProductIter_iSup (fun _ _ h ↦ limitsClosure_monotone _ (hQ h)) n,
    retractClosure_iSup]

/-- Only boundedly many shifts are needed in the triangulated envelope: the objects
reachable from `P` by shifts, finite direct sums, retracts and at most `n` extensions form
the increasing union, over `m : ℕ`, of the objects reachable in the same way but using only
the shifts of `P` in the range `[-m, m]`. In the notation of the Stacks project, for
`n ≥ 1` we have `⟨E⟩ₙ = ⋃_{m ≥ 1} smd(add(E[-m, m])^{⋆ n})`, the right-hand equality of
[Stacks, Tag 0FX9], which holds without the octahedron axiom; the complete lemma is
`triangEnvelopeIter_eq_and_triangEnvelopeIter_add`. -/
public theorem triangEnvelopeIter_eq_iSup_retractClosure_extensionProductIter
    (P : ObjectProperty C) (n : ℕ) :
    P.triangEnvelopeIter n =
      ⨆ m : ℕ, ((⨆ i ∈ Set.Icc (-(m : ℤ)) (m : ℤ),
        P.isoClosure.shift i).binaryProductsClosure.extensionProductIter n).retractClosure := by
  rw [triangEnvelopeIter, retractClosure_extensionProductIter_retractClosure,
    ← iSup_biSup_shift_Icc_eq_shiftClosure P]
  exact retractClosure_extensionProductIter_binaryProductsClosure_iSup
    (monotone_biSup_Icc_natCast _) n

end BoundedShifts

/-! ### Saturated subcategories and stability under retracts -/

section Saturated

variable {C : Type*} [Category C] [HasZeroMorphisms C]

/-- A strictly full subcategory of a category with zero morphisms which is stable under
retracts is saturated in the sense of [Stacks, Tag 05RB]: a direct summand of an object of
the subcategory again lies in it, since `X` is a retract of `X ⊞ Y`. -/
private lemma isSaturated_of_isStableUnderRetracts (Q : ObjectProperty C)
    [Q.IsStableUnderRetracts] : Q.IsSaturated where
  isoClosure_of_biprod_left {X Y} _ h := by
    rw [Q.isoClosure_eq_self] at h ⊢
    exact Q.prop_of_retract ⟨biprod.inl, biprod.fst, by simp⟩ h
  isoClosure_of_biprod_right {X Y} _ h := by
    rw [Q.isoClosure_eq_self] at h ⊢
    exact Q.prop_of_retract ⟨biprod.inr, biprod.snd, by simp⟩ h

end Saturated

section Retracts

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- A strictly full saturated subcategory ([Stacks, Tag 05RB]) of a pretriangulated category
is stable under retracts: if `X` is a retract of `Y`, then `X⟦1⟧`'s inclusion is a split
monomorphism, so the third map of any distinguished triangle on the inclusion vanishes, the
triangle splits, and `X` is a direct summand of `Y`. -/
public lemma isStableUnderRetracts_of_isSaturated_of_isClosedUnderIsomorphisms
    (Q : ObjectProperty C) [Q.IsClosedUnderIsomorphisms] [Q.IsSaturated] :
    Q.IsStableUnderRetracts where
  of_retract {X Y} ret hY := by
    obtain ⟨Z, g, h, mem⟩ := distinguished_cocone_triangle ret.i
    have hi : IsSplitMono (ret.i⟦(1 : ℤ)⟧') :=
      ⟨⟨⟨ret.r⟦(1 : ℤ)⟧', by simp [← CategoryTheory.Functor.map_comp, ret.retract]⟩⟩⟩
    have h0 : h = 0 := by
      have h1 := comp_distTriang_mor_zero₃₁ _ mem
      simp only [Triangle.mk_mor₃, Triangle.mk_mor₁, Triangle.mk_obj₁] at h1
      exact (cancel_mono (ret.i⟦(1 : ℤ)⟧')).1 (by simpa using h1)
    obtain ⟨e, -, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ mem h0
    have hQ : Q.isoClosure (X ⊞ Z) := Q.le_isoClosure _ (Q.prop_of_iso e hY)
    exact Q.isoClosure_eq_self ▸ IsSaturated.isoClosure_of_biprod_left hQ

/-- The triangulated envelope `⟨P⟩ = ⋃ₙ ⟨P⟩ₙ` of a nonempty object property `P` of a
triangulated category is the union over `n, m` of the subcategories `smd(add(P[-m, m])^{⋆ n})`;
it is closed under isomorphisms (strictly full), saturated (thick) and a triangulated
subcategory; and it is contained in a strictly full, saturated triangulated subcategory `Q`
exactly when `P` is, so that it is the smallest such subcategory containing `P`. -/
@[stacks 0ATG, sga "4½ Etat_0 2.3.3" "more general"]
public theorem triangEnvelope_eq_iSup_and_isSaturated_and_le_iff
    (P : ObjectProperty C) [P.Nonempty] [IsTriangulated C] :
    (P.triangEnvelope = ⨆ n : ℕ, ⨆ m : ℕ,
        ((⨆ i ∈ Set.Icc (-(m : ℤ)) (m : ℤ),
          P.isoClosure.shift i).binaryProductsClosure.extensionProductIter n).retractClosure) ∧
      P.triangEnvelope.IsClosedUnderIsomorphisms ∧ P.triangEnvelope.IsSaturated ∧
      P.triangEnvelope.IsTriangulated ∧
      ∀ Q : ObjectProperty C, Q.IsClosedUnderIsomorphisms → Q.IsSaturated → Q.IsTriangulated →
        (P.triangEnvelope ≤ Q ↔ P ≤ Q) := by
  refine ⟨?_, inferInstance, isSaturated_of_isStableUnderRetracts _, inferInstance,
    fun Q _ _ _ => ?_⟩
  · rw [triangEnvelope]
    exact iSup_congr (triangEnvelopeIter_eq_iSup_retractClosure_extensionProductIter P)
  · have := isStableUnderRetracts_of_isSaturated_of_isClosedUnderIsomorphisms Q
    exact P.triangEnvelope_le_iff

end Retracts

/-! ### Weak generators -/

section WeakGeneratorDef

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasShift C ℤ]

/-- A property of objects `P` of a category `C` with zero morphisms and a shift by `ℤ` is a
*weak generator*, or simply a *generator*, if every object `K` receiving only zero maps from the
shifts of the objects satisfying `P` is zero; equivalently, if every nonzero object `K` admits an
integer `n` and a nonzero map `E ⟶ K⟦n⟧` from an object `E` satisfying `P`
(`isWeakTriangulatedGenerator_iff`). -/
@[stacks 09SJ "(3)"]
public def IsWeakTriangulatedGenerator (P : ObjectProperty C) : Prop :=
  ∀ K : C, (P.shiftClosure ℤ).rightOrthogonal K → IsZero K

/-- A weak generator in the source's own words: `P` is a weak generator if and only if for every
nonzero object `K` there are an object `E` satisfying `P`, an integer `n` and a nonzero map
`E ⟶ K⟦n⟧`. For `P = ObjectProperty.singleton E` this is literally Definition
[Stacks, Tag 09SJ](3). -/
@[stacks 09SJ "(3), in the source's literal form: for every nonzero K an integer n and a nonzero \
  map E ⟶ K⟦n⟧"]
public theorem isWeakTriangulatedGenerator_iff (P : ObjectProperty C) :
    P.IsWeakTriangulatedGenerator ↔
      ∀ K : C, ¬ IsZero K → ∃ E, P E ∧ ∃ (n : ℤ) (f : E ⟶ K⟦n⟧), f ≠ 0 := by
  -- A shift is an equivalence, hence a right adjoint, hence preserves zero morphisms, and it is
  -- faithful: so it reflects the vanishing of a morphism, with no additivity assumption.
  have reflects : ∀ (m : ℤ) {X Y : C} (g : X ⟶ Y), (shiftFunctor C m).map g = 0 → g = 0 := by
    intro m X Y g hg
    have hz : (shiftFunctor C m).PreservesZeroMorphisms :=
      Functor.preservesZeroMorphisms_of_isRightAdjoint _
    exact (shiftFunctor C m).map_injective (by rw [hg, hz.map_zero])
  constructor
  · intro h K hK
    by_contra hc
    refine hK (h K ?_)
    intro X f hX
    obtain ⟨E, a, e, hE⟩ := hX
    simp only [not_exists, not_and, not_not] at hc
    have ε : (E⟦a⟧)⟦-a⟧ ≅ E := (shiftFunctorCompIsoId C a (-a) (by simp)).app E
    have h1 : ε.inv ≫ (shiftFunctor C (-a)).map (e.inv ≫ f) = 0 := hc E hE (-a) _
    have h2 : e.inv ≫ f = 0 := reflects (-a) _ (by
      rw [← Iso.hom_inv_id_assoc ε ((shiftFunctor C (-a)).map (e.inv ≫ f)), h1, comp_zero])
    rw [← Iso.hom_inv_id_assoc e f, h2, comp_zero]
  · intro h K hK
    by_contra hnz
    obtain ⟨E, hE, n, f, hf⟩ := h K hnz
    have i := (shiftFunctorCompIsoId C n (-n) (by simp)).app K
    have h1 : (shiftFunctor C (-n)).map f ≫ i.hom = 0 := hK _ ⟨E, -n, Iso.refl _, hE⟩
    exact hf (reflects (-n) f ((cancel_mono i.hom).mp (by rw [h1, zero_comp])))

end WeakGeneratorDef

end CategoryTheory.ObjectProperty

end

end

section

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DCAG.TriangulatedGenerators

variable {D : Type*} [Category D] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [HasFiniteBiproducts D]

-- Main Definition(s)

/-- `shiftCat E` (i.e. `E[-∞,∞]`): the strictly full subcategory of all objects
isomorphic to some shift `E[n]`, `n : ℤ`. -/
def shiftCat (E : D) : Set D :=
  {X | ∃ n : ℤ, Nonempty (X ≅ (shiftFunctor D n).obj E)}

/-- `gen₁ E := smd (add (shiftCat E))`, i.e. `⟨E⟩₁`. -/
def gen₁ (E : D) : Set D := smd (add (shiftCat E))

/-- `genN E n := ⟨E⟩_{n+1}` (0-indexed): `genN E 0 = ⟨E⟩₁`, and for `n ≥ 1`,
`genN E n = smd (gen₁ E ⋆ genN E (n-1))`, matching `⟨E⟩_{n+1} = smd(⟨E⟩₁ ⋆ ⟨E⟩_n)`. -/
def genN (E : D) : ℕ → Set D
  | 0 => gen₁ E
  | (n + 1) => smd (starOp (gen₁ E) (genN E n))

/-- `gen E := ⋃ n, genN E n`, i.e. `⟨E⟩ = ⋃_{m ≥ 1} ⟨E⟩_m`. -/
def gen (E : D) : Set D := ⋃ n : ℕ, genN E n

-- Auxiliary: the "right-vanishing" property `∀ f : X ⟶ K, f = 0`.

omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated
    D] [HasFiniteBiproducts D] [HasShift D ℤ] in
/-- SANITY CHECK PASSED
Closure under isomorphism for the right-vanishing property.
Argument: if `e : X ≅ X'` and every `X ⟶ K` is zero, then for `f : X' ⟶ K` we
have `e.hom ≫ f = 0`, and pre-composing with `e.inv` (using `e.inv ≫ e.hom = 𝟙`)
gives `f = 0`.
Lean hint: `obtain ⟨e⟩ := h; intro f; have := hX (e.hom ≫ f); ...; simpa`. -/
theorem vanish_iso (K X X' : D) (h : Nonempty (X ≅ X'))
    (hX : ∀ f : X ⟶ K, f = 0) : ∀ f : X' ⟶ K, f = 0 := by
  obtain ⟨e⟩ := h
  intro f
  simpa using congrArg (e.inv ≫ ·) (hX (e.hom ≫ f))

omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
    [IsTriangulated D] [HasFiniteBiproducts D] in
/-- SANITY CHECK PASSED
The right-vanishing property holds on `shiftCat E` provided `Hom(E, K[i]) = 0`
for all `i`.
Argument: any `X ∈ shiftCat E` is iso to `E[n]`; by `vanish_iso` it suffices to
kill all `g : E[n] ⟶ K`. The shift equivalence adjunction `(shiftEquiv D n).toAdjunction`
gives `Hom(E[n], K) ≅ Hom(E, K[-n])`, and the latter is zero by hypothesis at `i = -n`.
Lean hint: `(shiftEquiv D n).toAdjunction.homEquiv E K`, then `hyp (-n)`. -/
theorem vanish_shiftCat (E K : D)
    (hyp : ∀ (i : ℤ) (f : E ⟶ (shiftFunctor D i).obj K), f = 0) :
    ∀ X ∈ shiftCat E, ∀ f : X ⟶ K, f = 0 := by
  rintro X ⟨n, ⟨e⟩⟩
  refine vanish_iso K _ X ⟨e.symm⟩ ?_
  -- show vanishing on `E[n]`
  intro g
  let q := (shiftEquiv D n).toAdjunction.homEquiv E K
  rw [← q.symm_apply_apply g, hyp (-n) (q g)]
  simp [q, Adjunction.homEquiv_symm_apply]

omit [HasShift D ℤ] [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
    [IsTriangulated D] in
/-- SANITY CHECK PASSED
Closure under `add` for the right-vanishing property.
Argument: any `X ∈ add A` is iso to a finite biproduct `⨁ fobj`; by `vanish_iso`
reduce to killing `g : ⨁ fobj ⟶ K`. By `biproduct.hom_ext'` it suffices that each
component `ι_j ≫ g = 0`, which holds since `fobj j ∈ A`.
Lean hint: `biproduct.hom_ext'`, then `hA _ (hmem j)`. -/
theorem vanish_add (K : D) {A : Set D} (hA : ∀ X ∈ A, ∀ f : X ⟶ K, f = 0) :
    ∀ X ∈ add A, ∀ f : X ⟶ K, f = 0 := by
  rintro X ⟨r, fobj, hmem, ⟨e⟩⟩
  refine vanish_iso K _ X ⟨e.symm⟩ ?_
  exact fun g ↦ biproduct.hom_ext' _ _ fun j ↦ (hA _ (hmem j) _).trans comp_zero.symm

omit [IsTriangulated D] [HasFiniteBiproducts D] in
/-- SANITY CHECK PASSED
Closure under `smd` for the right-vanishing property.
Argument: `X ∈ smd A` means there is `Z ∈ A` and `e : Z ≅ X ⊞ Y`. The composite
`biprod.inl ≫ e.inv : X ⟶ Z` is a split mono with retraction `e.hom ≫ biprod.fst`.
For `g : X ⟶ K`, write `g = (biprod.inl ≫ e.inv) ≫ (e.hom ≫ biprod.fst ≫ g)`; the
second factor is a `Z ⟶ K`, which is zero since `Z ∈ A`.
Lean hint: `biprod.inl_inv` cancellation via `simp`, then `hA Z hZ`. -/
theorem vanish_smd (K : D) {A : Set D} (hA : ∀ X ∈ A, ∀ f : X ⟶ K, f = 0) :
    ∀ X ∈ smd A, ∀ f : X ⟶ K, f = 0 := by
  rintro X ⟨Z, Y, hZ, ⟨e⟩⟩ g
  have key : (biprod.inl ≫ e.inv) ≫ (e.hom ≫ biprod.fst ≫ g) = g := by simp
  rw [← key, hA Z hZ (e.hom ≫ biprod.fst ≫ g), comp_zero]

omit [IsTriangulated D] [HasFiniteBiproducts D] in
/-- SANITY CHECK PASSED
Closure under `star` for the right-vanishing property.
Argument: `X ∈ star A B` fits a distinguished triangle `T : A' ⟶ X ⟶ B' ⟶ A'[1]`
with `A' ∈ A`, `B' ∈ B`, `T.obj₂ ≅ X`. By `vanish_iso` reduce to `f : T.obj₂ ⟶ K`.
Since `A' ∈ A`, `T.mor₁ ≫ f = 0`; exactness of `Hom(-,K)` at the middle vertex
(`Triangle.yoneda_exact₂`, the practical form of Stacks 0149 / 0146) yields `g : B' ⟶ K`
with `f = T.mor₂ ≫ g`. As `B' ∈ B`, `g = 0`, so `f = 0`.
Lean hint: `Triangle.yoneda_exact₂ T hT f h1`. -/
theorem vanish_star (K : D) {A B : Set D}
    (hA : ∀ X ∈ A, ∀ f : X ⟶ K, f = 0)
    (hB : ∀ X ∈ B, ∀ f : X ⟶ K, f = 0) :
    ∀ X ∈ starOp A B, ∀ f : X ⟶ K, f = 0 := by
  rintro X ⟨T, hT, hT1, hT3, ⟨e⟩⟩
  refine vanish_iso K _ X ⟨e⟩ ?_
  intro f
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT f (hA _ hT1 _)
  rw [hg, hB _ hT3 g, comp_zero]

omit [IsTriangulated D] in
/-- SANITY CHECK PASSED
The right-vanishing property holds on `gen₁ E`.
Argument: `gen₁ E = smd (add (shiftCat E))`; compose the three closure lemmas. -/
theorem vanish_gen₁ (E K : D)
    (hyp : ∀ (i : ℤ) (f : E ⟶ (shiftFunctor D i).obj K), f = 0) :
    ∀ X ∈ gen₁ E, ∀ f : X ⟶ K, f = 0 :=
  vanish_smd K (vanish_add K (vanish_shiftCat E K hyp))

omit [IsTriangulated D] in
/-- SANITY CHECK PASSED
The right-vanishing property holds on `genN E n` for all `n`.
Argument: induction on `n`. Base `genN E 0 = gen₁ E` by `vanish_gen₁`. Step:
`genN E (m+1) = smd (star (gen₁ E) (genN E m))`; combine `vanish_smd`, `vanish_star`,
`vanish_gen₁`, and the inductive hypothesis. -/
theorem vanish_genN (E K : D)
    (hyp : ∀ (i : ℤ) (f : E ⟶ (shiftFunctor D i).obj K), f = 0) :
    ∀ n : ℕ, ∀ X ∈ genN E n, ∀ f : X ⟶ K, f = 0 := by
  intro n
  induction n with
  | zero => exact vanish_gen₁ E K hyp
  | succ m ih => exact vanish_smd K (vanish_star K (vanish_gen₁ E K hyp) ih)

-- Membership facts for the backward direction.

omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated
    D] [HasFiniteBiproducts D] [Preadditive D] in
/-- SANITY CHECK PASSED
A shift `E[n]` lies in `shiftCat E` (witnessed by `Iso.refl`). -/
theorem shift_mem_shiftCat (E : D) (n : ℤ) :
    (shiftFunctor D n).obj E ∈ shiftCat E :=
  ⟨n, ⟨Iso.refl _⟩⟩

omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated
    D] [HasShift D ℤ] in
/-- SANITY CHECK PASSED
Any member of `A` is in `add A` (as the one-term biproduct). -/
theorem mem_add (A : Set D) (X : D) (hX : X ∈ A) : X ∈ add A :=
  ⟨1, fun _ => X, fun _ => hX, ⟨(biproductUniqueIso fun _ => X).symm⟩⟩

omit [IsTriangulated D] [HasFiniteBiproducts D] in
/-- SANITY CHECK PASSED
Any member of `A` is in `smd A` (as a summand of `X ⊞ 0`). -/
theorem mem_smd (A : Set D) (X : D) (hX : X ∈ A) : X ∈ smd A := by
  obtain ⟨Z, hZ⟩ := (HasZeroObject.zero (C := D))
  exact ⟨X, Z, hX, ⟨isoBiprodZero hZ⟩⟩

omit [IsTriangulated D] in
/-- SANITY CHECK PASSED
`shiftCat E ⊆ gen₁ E`. -/
theorem shiftCat_subset_gen₁ (E : D) : shiftCat E ⊆ gen₁ E :=
  fun X hX ↦ mem_smd _ X (mem_add _ X hX)

omit [IsTriangulated D] in
/-- SANITY CHECK PASSED
A shift `E[n]` lies in `gen E` (it is in `gen₁ E = genN E 0`). -/
theorem shift_mem_gen (E : D) (n : ℤ) :
    (shiftFunctor D n).obj E ∈ gen E := by
  refine Set.mem_iUnion.2 ⟨0, ?_⟩
  change (shiftFunctor D n).obj E ∈ gen₁ E
  exact shiftCat_subset_gen₁ E (shift_mem_shiftCat E n)

-- Main Statement(s)

omit [IsTriangulated D] in
/-- Stacks tag `09SK` (Lemma 13.36.4). For objects `E, K` of a triangulated
category `D`, the following are equivalent:
1. `Hom(E, K[i]) = 0` for all `i : ℤ`;
2. `Hom(E', K) = 0` for all `E' ∈ ⟨E⟩`. -/
@[stacks 09SK]
theorem hom_vanishing_iff_gen (E K : D) :
    (∀ i : ℤ, ∀ f : E ⟶ (shiftFunctor D i).obj K, f = 0) ↔
      (∀ E' ∈ gen E, ∀ f : E' ⟶ K, f = 0) := by
  -- SANITY CHECK PASSED
  -- Forward (1 ⇒ 2): unfold `gen E = ⋃ n, genN E n`; any `E' ∈ gen E` is in some
  -- `genN E n`, so `vanish_genN` kills `E' ⟶ K`.
  -- Backward (2 ⇒ 1): `E[-i] ∈ gen E` (`shift_mem_gen`), so all `E[-i] ⟶ K` vanish;
  -- transport along the shift adjunction `Hom(E[-i],K) ≅ Hom(E, K[i])` (via `eqToHom`
  -- identifying `K[-(-i)] = K[i]`) to conclude `Hom(E, K[i]) = 0`.
  constructor
  · -- forward direction
    intro hyp E' hE' f
    obtain ⟨n, hmem⟩ := Set.mem_iUnion.1 hE'
    exact vanish_genN E K hyp n E' hmem f
  · -- backward direction
    intro hgen i f
    -- `E[-i] ∈ gen E`, hence vanishing of all `E[-i] ⟶ K`.
    have α := (shiftFunctorCompIsoId D i (-i) (by simp)).app K
    have h1 : (shiftFunctor D (-i)).map f ≫ α.hom = 0 := hgen _ (shift_mem_gen E (-i)) _
    refine (shiftFunctor D (-i)).map_injective ?_
    rw [Functor.map_zero]
    exact (cancel_mono α.hom).mp (by rw [h1, zero_comp])

end DCAG.TriangulatedGenerators

end

end
