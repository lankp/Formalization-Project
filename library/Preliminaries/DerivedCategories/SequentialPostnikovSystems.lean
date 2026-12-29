/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/SequentialPostnikovSystems.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Preliminaries.DerivedCategories.HomotopyColimit
public import Preliminaries.DerivedCategories.PostnikovSystems

/-!
# Postnikov systems for an infinite complex, and their totalization

A Postnikov system (`CategoryTheory.Triangulated.PostnikovSystem`) is attached to a complex of
finite length. An infinite complex `⋯ ⟶ X₂ ⟶ X₁ ⟶ X₀` in a pretriangulated category has instead
a *sequential* Postnikov system: objects `Y₀, Y₁, …` with `Y₀ ≅ X₀` and distinguished triangles
`Yₙ₊₁ ⟶ Xₙ₊₁ ⟶ Yₙ ⟶ Yₙ₊₁⟦1⟧` whose composition `Xₙ₊₁ ⟶ Yₙ ⟶ Xₙ` is the differential. The
connecting morphisms assemble the shifted objects into a system `n ↦ Yₙ⟦n⟧` over `ℕ`, and the
derived colimit of that system is the totalization of the infinite complex.

Such a system exists as soon as the compositions of the complex vanish and every
`Hom(Xᵢ⟦t⟧, Xⱼ)` with `t > 0` vanishes: each finite truncation has a Postnikov system by Stacks
0D83, any two Postnikov systems over the same complex are isomorphic, and the isomorphisms
between the system of one truncation and the restriction of the system of the next let one glue
the last objects of all the truncations into a single sequence.

The totalization is computed when the complex is *split and contractible* in a suitable sense.
If the complex carries morphisms `hₙ : Xₙ ⟶ Xₙ₊₁` and a retraction `ε : X₀ ⟶ A`, `s : A ⟶ X₀` of
`A` with `ε ∘ s = 1` and `1 = ε s + h₀ d₀`, `1 = dₙ hₙ + hₙ₊₁ dₙ₊₁`, then — under a vanishing
hypothesis making the lifts unique enough — the system `n ↦ Yₙ⟦n⟧` becomes a split tower over
`A`: morphisms `rₙ : Yₙ⟦n⟧ ⟶ A` and `sₙ : A ⟶ Yₙ⟦n⟧` with `sₙ rₙ = 1` and transition map
`rₙ ≫ sₙ₊₁`. The telescope map of such a tower is a split idempotent complement, so `A` is its
derived colimit; hence the totalization of the complex is `A`. The hypotheses of that statement
are exactly what an extra degeneracy on an augmented simplicial object supplies to the
alternating face map complex.

## Main definitions

* `CategoryTheory.Triangulated.SequentialPostnikovSystem`: the system of objects `Yₙ` and
  triangles attached to an infinite complex, with `.truncate` its restriction to a finite
  truncation and `.map` its image under a triangulated functor.
* `CategoryTheory.Triangulated.SequentialPostnikovSystem.sequence`: the system `n ↦ Yₙ⟦n⟧` over
  `ℕ`, whose derived colimit is the totalization.

## Main results

* `CategoryTheory.Triangulated.nonempty_sequentialPostnikovSystem`: existence of a sequential
  Postnikov system for a complex whose compositions and whose positively shifted `Hom`-groups
  vanish.

## Implementation notes

Postnikov systems are finite, so the sequential system is not a Postnikov system for anything;
`SequentialPostnikovSystem.truncate` produces the finite system of each truncation, and the
existence proof runs the other way, choosing a Postnikov system for every truncation length and
gluing. The gluing uses `CategoryTheory.Triangulated.PostnikovSystem.exists_iso` at the identity
isomorphism of complexes, which is where the vanishing hypothesis is spent a second time.

Vanishing hypotheses are stated as "every morphism of this type is zero", with natural-number
shifts, as that is the form in which a caller holds them; `hom_shift_int_eq_zero_of_nat` converts
to the integer shifts that `PostnikovSystem` asks for.

`split_telescope_distinguished` is proved by exhibiting the telescope map as the first morphism
of the direct-sum triangle of `∐ Fₙ` and `A`: the truncated sums `∑_{j<n} sⱼ ≫ ιⱼ` of the
splittings assemble a section of the telescope map modulo the retraction, and the resulting pair
of morphisms is an isomorphism `∐ Fₙ ≅ (∐ Fₙ) ⊞ A` carrying one triangle to the other.

*On `Functor.ofSequence` and transparency.* `Functor.ofSequence` is semireducible, so
`P.sequence.obj n` and `(P.obj n)⟦n⟧` are definitionally equal but not unifiable by `rw`, and a
tactic block that mixes the two spellings fails with "the target expression is not type-correct
under the `implicit` transparency level". Nothing here forces that defeq inside a tactic block.
The transition map is named with its type written out, `sequenceStep`, and the two spellings are
bridged by two lemmas: `sequence_obj`, which is `rfl`, and `sequence_map_succ`, which is *not* —
it is Mathlib's `Functor.ofSequence_map_homOfLE_succ`, proved by induction on the index. So
`split_sequence` states all six of its inputs with no occurrence of `P.sequence` at all and
transports each one once, by `rw [P.sequence_map_succ]` followed by `exact`, which discharges the
remaining defeq at default transparency. One conversion point, rather than defeq in the middle of
a tactic block.

Two further spelling devices appear for the same reason. A naturality square that `rw` cannot
fire on is stated as a private lemma *in the spelling its call site has* — with the iterated
shift written `(u⟦1⟧')⟦n⟧'` rather than `(shiftFunctor 1 ⋙ shiftFunctor n).map u` — and proved by
the `naturality` field as a bare term, which type-checks at default transparency; that is what
`shiftFunctorAdd'_hom_naturality_succ` and its three companions are for. And where a shift index
reaches a lemma as the cast `((0 : ℕ) : ℤ)` rather than as `(0 : ℤ)`, the statement is written
with the cast and the proof is the term about `(0 : ℤ)`, as in
`shiftFunctorZero_naturality_natCast` and `commShiftIso_zero_hom_app_comp`. None of this needs
a transparency-relaxing rewrite, nor a compatibility option, and reintroducing either would be a
regression.

## References

* [Stacks Project, Tag 0D83](https://stacks.math.columbia.edu/tag/0D83)
* [Stacks Project, Tag 090Z](https://stacks.math.columbia.edu/tag/090Z)
* [Stacks Project, Tag 0D9I](https://stacks.math.columbia.edu/tag/0D9I)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Pretriangulated
open scoped Simplicial

universe v u v' u'

namespace CategoryTheory.Triangulated

/-! ### Comparisons of iterated shifts

The two lemmas of this section are naturality squares for `shiftFunctorAdd'` and
`shiftFunctorZero`, written with the composite of shifts spelled as an iterated application and
with the shift index spelled as a cast natural number. Both are the corresponding `naturality`
field, which has the composite spelled as a functor composition and the index in normal form;
stating them here lets the proofs below rewrite with them, which they cannot do with the
`naturality` field itself. -/

/-! ### Sequential Postnikov systems -/

section Defs

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ t : ℤ, (shiftFunctor D t).Additive] [Pretriangulated D]

/-- A **sequential Postnikov system** for an infinite complex `⋯ ⟶ X₂ ⟶ X₁ ⟶ X₀`, the morphisms
of the complex being `d n : X (n + 1) ⟶ X n`: objects `Y₀, Y₁, …` together with morphisms
`π n : Yₙ ⟶ Xₙ` of which `π 0` is an isomorphism, and distinguished triangles
`Yₙ₊₁ ⟶ Xₙ₊₁ ⟶ Yₙ ⟶ Yₙ₊₁⟦1⟧` in which the composition `Xₙ₊₁ ⟶ Yₙ ⟶ Xₙ` is `d n`. -/
public structure SequentialPostnikovSystem (X : ℕ → D) (d : ∀ n, X (n + 1) ⟶ X n) where
  /-- the objects `Yₙ` of the system -/
  obj : ℕ → D
  /-- the morphisms `Yₙ ⟶ Xₙ` to the terms of the complex -/
  π : ∀ n, obj n ⟶ X n
  /-- the morphism `Y₀ ⟶ X₀` is an isomorphism -/
  isIso_π_zero : IsIso (π 0) := by infer_instance
  /-- the morphisms `Xₙ₊₁ ⟶ Yₙ` -/
  p : ∀ n, X (n + 1) ⟶ obj n
  /-- the connecting morphisms `Yₙ ⟶ Yₙ₊₁⟦1⟧` -/
  δ : ∀ n, obj n ⟶ (obj (n + 1))⟦(1 : ℤ)⟧
  /-- the triangles `Yₙ₊₁ ⟶ Xₙ₊₁ ⟶ Yₙ ⟶ Yₙ₊₁⟦1⟧` are distinguished -/
  distinguished : ∀ n, Triangle.mk (π (n + 1)) (p n) (δ n) ∈ distTriang D
  /-- the composition `Xₙ₊₁ ⟶ Yₙ ⟶ Xₙ` is the morphism `d n` of the complex -/
  p_comp_π : ∀ n, p n ≫ π n = d n

attribute [instance] SequentialPostnikovSystem.isIso_π_zero

omit [HasZeroObject D] [∀ t : ℤ, (shiftFunctor D t).Additive] [Pretriangulated D] in
/-- A vanishing hypothesis stated for natural-number shifts holds for every positive integer
shift. -/
private theorem hom_shift_int_eq_zero_of_nat {A B : D}
    (h : ∀ t : ℕ, 0 < t → ∀ f : A⟦(t : ℤ)⟧ ⟶ B, f = 0)
    (t : ℤ) (ht : 0 < t) (f : A⟦t⟧ ⟶ B) : f = 0 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt ht)
  exact h n (by omega) f

/-- Dropping the last object of a Postnikov system for a truncation of an infinite complex gives
a Postnikov system for the shorter truncation. -/
private def truncatePostnikovSystem {X : ℕ → D} {d : ∀ n, X (n + 1) ⟶ X n} {n : ℕ}
    (P : PostnikovSystem (fun i : Fin (n + 2) => X i.val) (fun i : Fin (n + 1) => d i.val)) :
    PostnikovSystem (fun i : Fin (n + 1) => X i.val) (fun i : Fin n => d i.val) where
  obj i := P.obj i.castSucc
  π i := P.π i.castSucc
  isIso_π_zero := P.isIso_π_zero
  p i := P.p i.castSucc
  δ i := P.δ i.castSucc
  distinguished i := P.distinguished i.castSucc
  p_comp_π i := P.p_comp_π i.castSucc

/-- **An infinite complex whose compositions vanish and whose positively shifted `Hom`-groups
vanish carries a sequential Postnikov system.** Each finite truncation has one by Stacks 0D83;
the system of the truncation of length `n` and the restriction of the system of the truncation of
length `n + 1` are isomorphic, again by Stacks 0D83, and transporting along those isomorphisms
glues the last objects into one sequence. -/
public theorem nonempty_sequentialPostnikovSystem (X : ℕ → D) (d : ∀ n, X (n + 1) ⟶ X n)
    (hd : ∀ n, d (n + 1) ≫ d n = 0)
    (h : ∀ i j t : ℕ, 0 < t → ∀ f : (X i)⟦(t : ℤ)⟧ ⟶ X j, f = 0) :
    Nonempty (SequentialPostnikovSystem X d) := by
  have hP (n : ℕ) : Nonempty (PostnikovSystem
      (fun i : Fin (n + 1) => X i.val) (fun i : Fin n => d i.val)) := by
    apply nonempty_postnikovSystem_of_hom_shift_eq_zero
    · intro i _
      exact hd i.val
    · intro i j hij f
      exact hom_shift_int_eq_zero_of_nat (h i.val j.val) _ (by omega) f
  let P n := Classical.choice (hP n)
  have he (n : ℕ) : ∃ e : ∀ i, (P n).obj i ≅ (P (n + 1)).obj i.castSucc,
      ∀ i, (e i).hom ≫ (P (n + 1)).π i.castSucc = (P n).π i := by
    obtain ⟨e, he, _, _⟩ := PostnikovSystem.exists_iso
      (fun i j hij f => hom_shift_int_eq_zero_of_nat (h i.val j.val) _ (by omega) f)
      (P n) (truncatePostnikovSystem (P (n + 1)))
      (fun _ => Iso.refl _) (fun _ => by simp)
    exact ⟨e, fun i => by
      simpa only [truncatePostnikovSystem, Category.comp_id, Iso.refl_hom] using he i⟩
  choose e he using he
  refine ⟨{
    obj := fun n => (P n).obj (Fin.last n)
    π := fun n => (P n).π (Fin.last n)
    isIso_π_zero := (P 0).isIso_π_zero
    p := fun n => (P (n + 1)).p (Fin.last n) ≫ (e n (Fin.last n)).inv
    δ := fun n => (e n (Fin.last n)).hom ≫ (P (n + 1)).δ (Fin.last n)
    distinguished := ?_
    p_comp_π := ?_ }⟩
  · intro n
    refine isomorphic_distinguished _ ((P (n + 1)).distinguished (Fin.last n)) _ ?_
    exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (e n (Fin.last n))
      (by simp) (by simp) (by simp)
  · intro n
    rw [← he n (Fin.last n)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact (P (n + 1)).p_comp_π (Fin.last n)

/-- The transition morphism `Yₙ⟦n⟧ ⟶ Yₙ₊₁⟦n + 1⟧` of the system
`CategoryTheory.Triangulated.SequentialPostnikovSystem.sequence`: the connecting morphism of the
`n`-th triangle shifted by `n`, read through the comparison of iterated shifts. -/
public noncomputable def SequentialPostnikovSystem.sequenceStep {X : ℕ → D}
    {d : ∀ n, X (n + 1) ⟶ X n} (P : SequentialPostnikovSystem X d) (n : ℕ) :
    (P.obj n)⟦(n : ℤ)⟧ ⟶ (P.obj (n + 1))⟦((n + 1 : ℕ) : ℤ)⟧ :=
  (P.δ n)⟦(n : ℤ)⟧' ≫
    ((shiftFunctorAdd' D 1 (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)).app (P.obj (n + 1))).inv

/-- The system `n ↦ Yₙ⟦n⟧` over `ℕ`, with transition maps the connecting morphisms of the
system shifted by `n`. Its derived colimit is the totalization of the complex. -/
public noncomputable def SequentialPostnikovSystem.sequence {X : ℕ → D} {d : ∀ n, X (n + 1) ⟶ X n}
    (P : SequentialPostnikovSystem X d) : ℕ ⥤ D :=
  Functor.ofSequence P.sequenceStep

/-- The objects of `CategoryTheory.Triangulated.SequentialPostnikovSystem.sequence` are the
shifted objects of the system. Stated so that a goal can be rewritten out of the
`Functor.ofSequence` spelling, which is opaque to `rw`. -/
@[simp] public theorem SequentialPostnikovSystem.sequence_obj {X : ℕ → D}
    {d : ∀ n, X (n + 1) ⟶ X n} (P : SequentialPostnikovSystem X d) (n : ℕ) :
    P.sequence.obj n = (P.obj n)⟦(n : ℤ)⟧ :=
  rfl

/-- The transition maps of `CategoryTheory.Triangulated.SequentialPostnikovSystem.sequence`
are `CategoryTheory.Triangulated.SequentialPostnikovSystem.sequenceStep`. -/
@[simp] public theorem SequentialPostnikovSystem.sequence_map_succ {X : ℕ → D}
    {d : ∀ n, X (n + 1) ⟶ X n} (P : SequentialPostnikovSystem X d) (n : ℕ) :
    P.sequence.map (homOfLE (Nat.le_succ n)) = P.sequenceStep n :=
  Functor.ofSequence_map_homOfLE_succ P.sequenceStep n

section Comparison

/-- The Postnikov system of the truncation of length `n` cut out of a sequential system. -/
public def SequentialPostnikovSystem.truncate {X : ℕ → D} {d : ∀ n, X (n + 1) ⟶ X n}
    (P : SequentialPostnikovSystem X d) (n : ℕ) :
    PostnikovSystem (fun i : Fin (n + 1) => X i.val) (fun i : Fin n => d i.val) where
  obj i := P.obj i.val
  π i := P.π i.val
  isIso_π_zero := P.isIso_π_zero
  p i := P.p i.val
  δ i := P.δ i.val
  distinguished i := P.distinguished i.val
  p_comp_π i := P.p_comp_π i.val

end Comparison

end Defs

/-! ### The image of a sequential Postnikov system under a triangulated functor -/

section Map

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ t : ℤ, (shiftFunctor C t).Additive] [Pretriangulated C]
variable {D : Type u'} [Category.{v'} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ t : ℤ, (shiftFunctor D t).Additive] [Pretriangulated D]

/-- A triangulated functor carries a sequential Postnikov system to a sequential Postnikov
system for the image complex. -/
public def SequentialPostnikovSystem.map {X : ℕ → C} {d : ∀ n, X (n + 1) ⟶ X n}
    (P : SequentialPostnikovSystem X d) (F : C ⥤ D) [F.Additive] [F.CommShift ℤ]
    [F.IsTriangulated] :
    SequentialPostnikovSystem (fun n => F.obj (X n)) (fun n => F.map (d n)) where
  obj n := F.obj (P.obj n)
  π n := F.map (P.π n)
  isIso_π_zero := inferInstanceAs (IsIso (F.map (P.π 0)))
  p n := F.map (P.p n)
  δ n := F.map (P.δ n) ≫ (F.commShiftIso (1 : ℤ)).hom.app (P.obj (n + 1))
  distinguished n := F.map_distinguished _ (P.distinguished n)
  p_comp_π n := by rw [← F.map_comp, P.p_comp_π]

private theorem map_sequenceStep {X : ℕ → C} {d : ∀ n, X (n + 1) ⟶ X n}
    (P : SequentialPostnikovSystem X d) (F : C ⥤ D) [F.Additive] [F.CommShift ℤ]
    [F.IsTriangulated] (n : ℕ) :
    F.map (P.sequenceStep n) ≫ (F.commShiftIso ((n + 1 : ℕ) : ℤ)).hom.app (P.obj (n + 1)) =
      (F.commShiftIso (n : ℤ)).hom.app (P.obj n) ≫ (P.map F).sequenceStep n := by
  have hnat := (F.commShiftIso (n : ℤ)).hom.naturality (P.δ n)
  simp only [Functor.comp_map] at hnat
  simp only [SequentialPostnikovSystem.sequenceStep, SequentialPostnikovSystem.map,
    Iso.app_inv, Functor.map_comp, Category.assoc]
  rw [F.commShiftIso_add' (show (1 : ℤ) + (n : ℤ) = ((n + 1 : ℕ) : ℤ) by omega)]
  simp only [Functor.CommShift.isoAdd'_hom_app, Functor.comp_obj, ← F.map_comp_assoc,
    Iso.inv_hom_id_app]
  rw [Category.comp_id, reassoc_of% hnat]

/-- The image under a triangulated functor of the system `n ↦ Yₙ⟦n⟧` of a sequential Postnikov
system is the corresponding system of the image system. -/
public noncomputable def SequentialPostnikovSystem.sequenceMapIso {X : ℕ → C}
    {d : ∀ n, X (n + 1) ⟶ X n}
    (P : SequentialPostnikovSystem X d) (F : C ⥤ D) [F.Additive] [F.CommShift ℤ]
    [F.IsTriangulated] :
    P.sequence ⋙ F ≅ (P.map F).sequence :=
  NatIso.ofComponents (fun n => (F.commShiftIso (n : ℤ)).app (P.obj n))
    (fun {_ _} f => (NatTrans.ofSequence
      (F := P.sequence ⋙ F) (G := (P.map F).sequence)
      (fun n => (F.commShiftIso (n : ℤ)).hom.app (P.obj n))
      (fun n => by
        rw [Functor.comp_map, SequentialPostnikovSystem.sequence_map_succ,
          SequentialPostnikovSystem.sequence_map_succ]
        exact map_sequenceStep P F n)).naturality f)

/-- The components of
`CategoryTheory.Triangulated.SequentialPostnikovSystem.sequenceMapIso` are the commutation
isomorphisms of `F` with the shifts. -/
@[simp] public theorem SequentialPostnikovSystem.sequenceMapIso_hom_app {X : ℕ → C}
    {d : ∀ n, X (n + 1) ⟶ X n} (P : SequentialPostnikovSystem X d) (F : C ⥤ D) [F.Additive]
    [F.CommShift ℤ] [F.IsTriangulated] (n : ℕ) :
    (P.sequenceMapIso F).hom.app n = (F.commShiftIso (n : ℤ)).hom.app (P.obj n) :=
  rfl

end Map

/-! ### Nullity of a map out of the totalization

The nullity criterion of Stacks 0D9J and 0D9R in its sequential form: a map out of a derived
colimit of the system `n ↦ Yₙ⟦n⟧` which annihilates every map out of `Y₀⟦0⟧` vanishes as
soon as every map out of `Xₙ⟦n⟧` and out of `Xₙ⟦n + 1⟧` does. -/

end CategoryTheory.Triangulated

end
