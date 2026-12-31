/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/Generators.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Mathlib.Data.Fintype.Order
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
  only if every nonzero object `K` has a nonzero morphism `E ⟶ K⟦n⟧` with `E` in `P`.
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

@[expose] public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

/-! ### Finitariness of the closure operations -/

section Lattice

variable {α : Type*} [CompleteLattice α]

/-- The supremum of a family that is monotone in two indices is the supremum over the diagonal. -/
private lemma iSup_iSup_eq_iSup_diag {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    {F : ι → ι → α} (hF : ∀ ⦃i i' j j'⦄, i ≤ i' → j ≤ j' → F i j ≤ F i' j') :
    ⨆ i, ⨆ j, F i j = ⨆ i, F i i :=
  le_antisymm (iSup₂_le fun i j ↦
      let ⟨k, hik, hjk⟩ := exists_ge_ge i j
      (hF hik hjk).trans (le_iSup (fun k ↦ F k k) k))
    (iSup_mono fun i ↦ le_iSup (F i) i)

variable (Q : ℤ → α)

/-- The supremum of `Q` over `[-m, m]` is monotone in `m`. -/
private lemma monotone_biSup_Icc_natCast :
    Monotone fun m : ℕ ↦ ⨆ i ∈ Set.Icc (-(m : ℤ)) (m : ℤ), Q i := fun _ _ _ ↦
  biSup_mono (Set.Icc_subset_Icc (by lia) (by lia))

/-- The supremum over `m` of the suprema of `Q` over `[-m, m]` is the supremum of `Q`. -/
private lemma iSup_biSup_Icc_natCast :
    ⨆ m : ℕ, ⨆ i ∈ Set.Icc (-(m : ℤ)) (m : ℤ), Q i = ⨆ i, Q i :=
  le_antisymm (iSup_le fun _ ↦ iSup₂_le fun i _ ↦ le_iSup Q i)
    (iSup_le fun i ↦ le_iSup_of_le i.natAbs (le_iSup₂_of_le i ⟨by lia, by lia⟩ le_rfl))

end Lattice

section Finitary

variable {C : Type*} [Category C]

/-- The closure under retracts commutes with suprema. -/
private lemma retractClosure_iSup {ι : Sort*} (Q : ι → ObjectProperty C) :
    (⨆ i, Q i).retractClosure = ⨆ i, (Q i).retractClosure := by
  refine le_antisymm ?_ (iSup_le fun i ↦ monotone_retractClosure (le_iSup Q i))
  rintro X ⟨Y, hY, ⟨r⟩⟩
  rw [prop_iSup_iff] at hY ⊢
  obtain ⟨i, hi⟩ := hY
  exact ⟨i, Y, hi, ⟨r⟩⟩

/-- The closure under limits of finite shapes commutes with directed suprema. -/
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

/-- The closure under binary products commutes with directed suprema. -/
private lemma binaryProductsClosure_iSup {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {Q : ι → ObjectProperty C} (hQ : Monotone Q) :
    (⨆ i, Q i).binaryProductsClosure = ⨆ i, (Q i).binaryProductsClosure :=
  limitsClosure_iSup _ hQ

/-- The closure under isomorphisms has the same closure under shifts. -/
private lemma shiftClosure_isoClosure {A : Type*} [AddMonoid A] [HasShift C A]
    (P : ObjectProperty C) : P.isoClosure.shiftClosure A = P.shiftClosure A :=
  le_antisymm (by rw [shiftClosure_le_iff, isoClosure_le_iff]; exact le_shiftClosure P)
    (monotone_shiftClosure P.le_isoClosure)

/-- The closure of `P` under shifts is the union over `m` of the shifts of `P` by the integers in
`[-m, m]`. -/
private lemma iSup_biSup_shift_Icc_eq_shiftClosure [HasShift C ℤ] (P : ObjectProperty C) :
    ⨆ m : ℕ, (⨆ i ∈ Set.Icc (-(m : ℤ)) (m : ℤ), P.isoClosure.shift i) = P.shiftClosure ℤ := by
  rw [iSup_biSup_Icc_natCast, ← shiftClosure_eq_iSup, shiftClosure_isoClosure]

end Finitary

section BoundedShifts

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- The extension product commutes with suprema in the first variable. -/
private lemma extensionProduct_iSup_left {ι : Sort*} (A : ι → ObjectProperty C)
    (B : ObjectProperty C) :
    extensionProduct (⨆ i, A i) B = ⨆ i, extensionProduct (A i) B := by
  refine le_antisymm ?_ (iSup_le fun i ↦ monotone_extensionProduct_left _ (le_iSup A i))
  rintro X ⟨Y, Z, f, g, h, hT, hY, hZ⟩
  rw [prop_iSup_iff] at hY ⊢
  obtain ⟨i, hi⟩ := hY
  exact ⟨i, Y, Z, f, g, h, hT, hi, hZ⟩

/-- The extension product commutes with suprema in the second variable. -/
private lemma extensionProduct_iSup_right {ι : Sort*} (A : ObjectProperty C)
    (B : ι → ObjectProperty C) :
    extensionProduct A (⨆ i, B i) = ⨆ i, extensionProduct A (B i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ monotone_extensionProduct_right _ (le_iSup B i))
  rintro X ⟨Y, Z, f, g, h, hT, hY, hZ⟩
  rw [prop_iSup_iff] at hZ ⊢
  obtain ⟨i, hi⟩ := hZ
  exact ⟨i, Y, Z, f, g, h, hT, hY, hi⟩

/-- The iterated extension product commutes with directed suprema. -/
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

/-- The operation `P ↦ smd(add(P)^{⋆ n})` commutes with directed suprema. -/
private lemma retractClosure_extensionProductIter_binaryProductsClosure_iSup {ι : Type*}
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {Q : ι → ObjectProperty C} (hQ : Monotone Q)
    (n : ℕ) :
    ((⨆ i, Q i).binaryProductsClosure.extensionProductIter n).retractClosure =
      ⨆ i, ((Q i).binaryProductsClosure.extensionProductIter n).retractClosure := by
  rw [binaryProductsClosure_iSup hQ,
    extensionProductIter_iSup (fun _ _ h ↦ limitsClosure_monotone _ (hQ h)) n,
    retractClosure_iSup]

/-- The step `n` of the triangulated envelope of `P` is the union over `m` of the subcategories
`smd(add(P[-m, m])^{⋆ n})`. This is the second equality of [Stacks, Tag 0FX9]. -/
theorem triangEnvelopeIter_eq_iSup_retractClosure_extensionProductIter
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

section Retracts

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- A strictly full, saturated subcategory of a pretriangulated category is stable under
retracts. -/
lemma isStableUnderRetracts_of_isSaturated_of_isClosedUnderIsomorphisms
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

/-- Let `P` be a nonempty property of objects of a triangulated category. Then `⟨P⟩` is the union
over `n` and `m` of the subcategories `smd(add(P[-m, m])^{⋆ n})`. It is a strictly full, saturated
triangulated subcategory, and it is contained in another one if and only if `P` is. -/
@[stacks 0ATG, sga "4½ Etat_0 2.3.3" "more general"]
theorem triangEnvelope_eq_iSup_and_isSaturated_and_le_iff
    (P : ObjectProperty C) [P.Nonempty] [IsTriangulated C] :
    (P.triangEnvelope = ⨆ n : ℕ, ⨆ m : ℕ,
        ((⨆ i ∈ Set.Icc (-(m : ℤ)) (m : ℤ),
          P.isoClosure.shift i).binaryProductsClosure.extensionProductIter n).retractClosure) ∧
      P.triangEnvelope.IsClosedUnderIsomorphisms ∧ P.triangEnvelope.IsSaturated ∧
      P.triangEnvelope.IsTriangulated ∧
      ∀ Q : ObjectProperty C, Q.IsClosedUnderIsomorphisms → Q.IsSaturated → Q.IsTriangulated →
        (P.triangEnvelope ≤ Q ↔ P ≤ Q) := by
  refine ⟨?_, inferInstance, IsSaturated.of_isStableUnderRetracts _, inferInstance,
    fun Q _ _ _ ↦ ?_⟩
  · rw [triangEnvelope]
    exact iSup_congr (triangEnvelopeIter_eq_iSup_retractClosure_extensionProductIter P)
  · have := isStableUnderRetracts_of_isSaturated_of_isClosedUnderIsomorphisms Q
    exact P.triangEnvelope_le_iff

end Retracts

/-! ### Weak generators -/

section WeakGeneratorDef

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasShift C ℤ]

/-- A property `P` of objects of a category with zero morphisms and shifts is a weak generator, or a
generator, if every object `K` such that all morphisms to `K` from the shifts of the objects of `P`
are zero is a zero object. -/
@[stacks 09SJ "(3)"]
def IsWeakTriangulatedGenerator (P : ObjectProperty C) : Prop :=
  ∀ K : C, (P.shiftClosure ℤ).rightOrthogonal K → IsZero K

/-- The property `P` is a weak generator if and only if for every nonzero object `K` there are an
object `E` of `P`, an integer `n` and a nonzero morphism `E ⟶ K⟦n⟧`. -/
@[stacks 09SJ "(3)"]
theorem isWeakTriangulatedGenerator_iff (P : ObjectProperty C) :
    P.IsWeakTriangulatedGenerator ↔
      ∀ K : C, ¬ IsZero K → ∃ E, P E ∧ ∃ (n : ℤ) (f : E ⟶ K⟦n⟧), f ≠ 0 := by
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

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DCAG.TriangulatedGenerators

variable {D : Type*} [Category D] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [HasFiniteBiproducts D]

/-- The objects that are isomorphic to a shift of `E`. -/
def shiftCat (E : D) : Set D :=
  {X | ∃ n : ℤ, Nonempty (X ≅ (shiftFunctor D n).obj E)}

/-- The subcategory `⟨E⟩₁` of the summands of finite direct sums of shifts of `E`. -/
def gen₁ (E : D) : Set D := smd (add (shiftCat E))

/-- The subcategory `⟨E⟩ₙ₊₁`, where `⟨E⟩ₙ₊₁ = smd(⟨E⟩₁ ⋆ ⟨E⟩ₙ)` for `n ≥ 1`. -/
def genN (E : D) : ℕ → Set D
  | 0 => gen₁ E
  | (n + 1) => smd (starOp (gen₁ E) (genN E n))

/-- The subcategory `⟨E⟩`, the union of the `⟨E⟩ₙ`. -/
def gen (E : D) : Set D := ⋃ n : ℕ, genN E n

omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
    [HasFiniteBiproducts D] [HasShift D ℤ] in
/-- If all morphisms `X ⟶ K` are zero and `X ≅ X'`, then all morphisms `X' ⟶ K` are zero. -/
theorem vanish_iso (K X X' : D) (h : Nonempty (X ≅ X'))
    (hX : ∀ f : X ⟶ K, f = 0) : ∀ f : X' ⟶ K, f = 0 := by
  obtain ⟨e⟩ := h
  intro f
  simpa using congrArg (e.inv ≫ ·) (hX (e.hom ≫ f))

omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
    [HasFiniteBiproducts D] in
/-- If all morphisms `E ⟶ K⟦i⟧` are zero, then so are all morphisms to `K` from the shifts of
`E`. -/
theorem vanish_shiftCat (E K : D)
    (hyp : ∀ (i : ℤ) (f : E ⟶ (shiftFunctor D i).obj K), f = 0) :
    ∀ X ∈ shiftCat E, ∀ f : X ⟶ K, f = 0 := by
  rintro X ⟨n, ⟨e⟩⟩
  refine vanish_iso K _ X ⟨e.symm⟩ ?_
  intro g
  have h : (shiftEquiv D n).toAdjunction.homEquiv E K g = 0 := hyp (-n) _
  rw [← ((shiftEquiv D n).toAdjunction.homEquiv E K).symm_apply_apply g, h]
  exact (Adjunction.homEquiv_symm_apply ..).trans (by rw [Functor.map_zero]; exact zero_comp)

omit [HasShift D ℤ] [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
    [Pretriangulated D] in
/-- If all morphisms to `K` from the objects of `A` are zero, then so are those from the objects of
`add A`. -/
theorem vanish_add (K : D) {A : Set D} (hA : ∀ X ∈ A, ∀ f : X ⟶ K, f = 0) :
    ∀ X ∈ add A, ∀ f : X ⟶ K, f = 0 := by
  rintro X ⟨r, fobj, hmem, ⟨e⟩⟩
  refine vanish_iso K _ X ⟨e.symm⟩ ?_
  exact fun g ↦ biproduct.hom_ext' _ _ fun j ↦ (hA _ (hmem j) _).trans comp_zero.symm

omit [HasFiniteBiproducts D] in
/-- If all morphisms to `K` from the objects of `A` are zero, then so are those from the objects of
`smd A`. -/
theorem vanish_smd (K : D) {A : Set D} (hA : ∀ X ∈ A, ∀ f : X ⟶ K, f = 0) :
    ∀ X ∈ smd A, ∀ f : X ⟶ K, f = 0 := by
  rintro X ⟨Z, Y, hZ, ⟨e⟩⟩ g
  have key : (biprod.inl ≫ e.inv) ≫ (e.hom ≫ biprod.fst ≫ g) = g := by simp
  rw [← key, hA Z hZ (e.hom ≫ biprod.fst ≫ g), comp_zero]

omit [HasFiniteBiproducts D] in
/-- If all morphisms to `K` from the objects of `A` and `B` are zero, then so are those from the
objects of `A ⋆ B`. -/
theorem vanish_star (K : D) {A B : Set D}
    (hA : ∀ X ∈ A, ∀ f : X ⟶ K, f = 0)
    (hB : ∀ X ∈ B, ∀ f : X ⟶ K, f = 0) :
    ∀ X ∈ starOp A B, ∀ f : X ⟶ K, f = 0 := by
  rintro X ⟨T, hT, hT1, hT3, ⟨e⟩⟩
  refine vanish_iso K _ X ⟨e⟩ ?_
  intro f
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT f (hA _ hT1 _)
  rw [hg, hB _ hT3 g, comp_zero]

/-- If all morphisms `E ⟶ K⟦i⟧` are zero, then so are all morphisms to `K` from the objects of
`⟨E⟩₁`. -/
theorem vanish_gen₁ (E K : D)
    (hyp : ∀ (i : ℤ) (f : E ⟶ (shiftFunctor D i).obj K), f = 0) :
    ∀ X ∈ gen₁ E, ∀ f : X ⟶ K, f = 0 :=
  vanish_smd K (vanish_add K (vanish_shiftCat E K hyp))

/-- If all morphisms `E ⟶ K⟦i⟧` are zero, then so are all morphisms to `K` from the objects of
`⟨E⟩ₙ₊₁`. -/
theorem vanish_genN (E K : D)
    (hyp : ∀ (i : ℤ) (f : E ⟶ (shiftFunctor D i).obj K), f = 0) :
    ∀ n : ℕ, ∀ X ∈ genN E n, ∀ f : X ⟶ K, f = 0 := by
  intro n
  induction n with
  | zero => exact vanish_gen₁ E K hyp
  | succ m ih => exact vanish_smd K (vanish_star K (vanish_gen₁ E K hyp) ih)

omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
    [HasFiniteBiproducts D] [Preadditive D] in
/-- The shift `E⟦n⟧` lies in `shiftCat E`. -/
theorem shift_mem_shiftCat (E : D) (n : ℤ) :
    (shiftFunctor D n).obj E ∈ shiftCat E :=
  ⟨n, ⟨Iso.refl _⟩⟩

omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
    [HasShift D ℤ] in
/-- The objects of `A` lie in `add A`. -/
theorem mem_add (A : Set D) (X : D) (hX : X ∈ A) : X ∈ add A :=
  ⟨1, fun _ ↦ X, fun _ ↦ hX, ⟨(biproductUniqueIso fun _ ↦ X).symm⟩⟩

omit [HasFiniteBiproducts D] in
/-- The objects of `A` lie in `smd A`. -/
theorem mem_smd (A : Set D) (X : D) (hX : X ∈ A) : X ∈ smd A := by
  obtain ⟨Z, hZ⟩ := (HasZeroObject.zero (C := D))
  exact ⟨X, Z, hX, ⟨isoBiprodZero hZ⟩⟩

/-- The shifts of `E` lie in `⟨E⟩₁`. -/
theorem shiftCat_subset_gen₁ (E : D) : shiftCat E ⊆ gen₁ E :=
  fun X hX ↦ mem_smd _ X (mem_add _ X hX)

/-- The shift `E⟦n⟧` lies in `⟨E⟩`. -/
theorem shift_mem_gen (E : D) (n : ℤ) :
    (shiftFunctor D n).obj E ∈ gen E := by
  refine Set.mem_iUnion.2 ⟨0, ?_⟩
  change (shiftFunctor D n).obj E ∈ gen₁ E
  exact shiftCat_subset_gen₁ E (shift_mem_shiftCat E n)

/-- Let `E` and `K` be objects of a triangulated category. Then `Hom(E, K⟦i⟧) = 0` for all `i` if
and only if `Hom(E', K) = 0` for all `E'` in `⟨E⟩`. -/
@[stacks 09SK]
theorem hom_vanishing_iff_gen (E K : D) :
    (∀ i : ℤ, ∀ f : E ⟶ (shiftFunctor D i).obj K, f = 0) ↔
      (∀ E' ∈ gen E, ∀ f : E' ⟶ K, f = 0) := by
  constructor
  · intro hyp E' hE' f
    obtain ⟨n, hmem⟩ := Set.mem_iUnion.1 hE'
    exact vanish_genN E K hyp n E' hmem f
  · intro hgen i f
    have α := (shiftFunctorCompIsoId D i (-i) (by simp)).app K
    have h1 : (shiftFunctor D (-i)).map f ≫ α.hom = 0 := hgen _ (shift_mem_gen E (-i)) _
    refine (shiftFunctor D (-i)).map_injective ?_
    rw [Functor.map_zero]
    exact (cancel_mono α.hom).mp (by rw [h1, zero_comp])

end DCAG.TriangulatedGenerators

end
