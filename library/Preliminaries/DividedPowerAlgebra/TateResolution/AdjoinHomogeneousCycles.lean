/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.HomologicalAlgebra.FilteredComplex.Canonical
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.Tower
public import Preliminaries.DividedPowerAlgebra.TateResolution.AdjoinHomogeneousCycle
public import Preliminaries.DividedPowerAlgebra.TateResolution.StrictCommDGAlgebraColimit

/-!
# Adjoining variables which kill a finite sequence of cycles

Let $A$ be a strictly graded-commutative differential graded algebra and $z = z_1, \dots, z_i$
homogeneous cycles, of any degrees, with classes $w_1, \dots, w_i$ in $H(A)$.  The algebra $A\langle
X \mid \partial(X) = z\rangle$ is obtained by adjoining one variable after the other.  The sequence
$w$ is regular on $H(A)$ if each $w_j$ is regular on $H(A)/(w_1, \dots, w_{j-1})H(A)$.  If it is,
then $H(A)/(w)H(A) \cong H(A\langle X\rangle)$; conversely, $w$ is regular if $H(A) \to H(A\langle
X\rangle)$ is surjective, provided Nakayama's lemma applies to the classes of degree zero.

## Main definitions

In the namespace `DividedPowers.TateResolution.StrictCommDGAlgebra`:

* `Under.adjoinList`, `adjoinCycles`: the algebra $A\langle X \mid \partial(X) = z\rangle$.
* `classIdeal`: the ideal $(w)H(A)$ in each degree.
* `IsRegularModulo`, `IsRegularSequence`: regular classes modulo an ideal, and regular sequences.
* `boundaryIdeal`: the ideal of the scalars which are boundaries.

## Main results

In the namespace `DividedPowers.TateResolution.StrictCommDGAlgebra`:

* `IsRegularSequence.homologyMap_surjective_and_ker`: the homology of the extension by a regular
  sequence.
* `isRegularSequence_of_surjective`: the converse.
* `isNoetherian_homology_adjoinCycles`: the homology of the extension is Noetherian if that of `A`
  is.
* `Under.range_homologyMap_eq_top`: Nakayama's lemma for the homology of an algebra over `A`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Construction 6.1.1 and Proposition 6.1.7.

## Tags

Tate resolution, divided power variable, exterior variable, regular sequence
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

namespace StrictCommDGAlgebra

variable {R : Type u} [CommRing R] {A : StrictCommDGAlgebra.{u, v} R}

/-! ### Finite sequences -/

namespace Under

/-- The algebra $C\langle x \mid \partial x = z\rangle$ over `A`, for an algebra `C` over `A` and a
cycle `z` of `A`. -/
noncomputable def adjoin (C : A.Under) (z : A.HomogeneousCycle) : A.Under :=
  C.comp (C.algebra.adjoinCycle (C.mapCycle z))

/-- The map from $H_n(A)$ to the homology of $C\langle x\mid\partial x=z\rangle$ is the map
$H_n(A)\to H_n(C)$ followed by the map $H_n(C)\to H_n(C\langle x\rangle)$. -/
theorem homologyMap_adjoin_apply (C : A.Under) (z : A.HomogeneousCycle) {n : ℕ}
    (x : A.homology n) : (C.adjoin z).homologyMap n x =
      (C.algebra.adjoinCycle (C.mapCycle z)).homologyMap n (C.homologyMap n x) :=
  LinearMap.congr_fun (C.homologyMap_comp _ n) x

/-- The kernel of $H_n(A)\to H_n(C\langle x\rangle)$ is the preimage in $H_n(A)$ of the kernel of
$H_n(C)\to H_n(C\langle x\rangle)$. -/
theorem ker_homologyMap_adjoin (C : A.Under) (z : A.HomogeneousCycle) (n : ℕ) :
    LinearMap.ker ((C.adjoin z).homologyMap n) =
      (LinearMap.ker ((C.algebra.adjoinCycle (C.mapCycle z)).homologyMap n)).comap
        (C.homologyMap n) :=
  Submodule.ext fun x ↦ LinearMap.mem_ker.trans
    (iff_of_eq (congrArg (· = 0) (C.homologyMap_adjoin_apply z x)))

/-- If $H(C) \to H(C\langle x\rangle)$ and $H(A) \to H(C)$ are surjective, so is their
composite. -/
theorem homologyMap_adjoin_surjective {C : A.Under} {z : A.HomogeneousCycle} {n : ℕ}
    (hz : Function.Surjective ((C.algebra.adjoinCycle (C.mapCycle z)).homologyMap n))
    (hC : Function.Surjective (C.homologyMap n)) :
    Function.Surjective ((C.adjoin z).homologyMap n) := fun y ↦ by
  obtain ⟨y, rfl⟩ := hz y
  obtain ⟨x, rfl⟩ := hC y
  exact ⟨x, C.homologyMap_adjoin_apply z x⟩

/-- If $H(A) \to H(C\langle x\rangle)$ is surjective, so is $H(C) \to H(C\langle x\rangle)$. -/
theorem homologyMap_adjoinCycle_surjective_of_adjoin {C : A.Under} {z : A.HomogeneousCycle} {n : ℕ}
    (h : Function.Surjective ((C.adjoin z).homologyMap n)) :
    Function.Surjective ((C.algebra.adjoinCycle (C.mapCycle z)).homologyMap n) := fun y ↦ by
  obtain ⟨x, rfl⟩ := h y
  exact ⟨_, (C.homologyMap_adjoin_apply z x).symm⟩

/-- The map on homology induced by the algebra `A` over itself is surjective. -/
theorem homologyMap_refl_surjective (n : ℕ) :
    Function.Surjective ((refl A).homologyMap n) := fun x ↦
  ⟨x, LinearMap.congr_fun (homologyMap_refl n) x⟩

/-- The map on homology induced by the algebra `A` over itself has kernel zero. -/
theorem ker_homologyMap_refl (n : ℕ) : LinearMap.ker ((refl A).homologyMap n) = ⊥ :=
  (congrArg LinearMap.ker (homologyMap_refl n)).trans LinearMap.ker_id

/-- The algebra $C\langle x_1, \dots, x_i \mid \partial x_j = z_j\rangle$ over `A`, for an algebra
`C` over `A` and a finite sequence $z_1, \dots, z_i$ of cycles of `A`: the variables are adjoined
one after the other ([Avr98, Construction 6.1.1]). -/
noncomputable def adjoinList (C : A.Under) (l : List A.HomogeneousCycle) : A.Under :=
  l.foldl adjoin C

/-- Adjoining no variable to `C` gives `C`. -/
@[simp]
theorem adjoinList_nil (C : A.Under) : C.adjoinList [] = C :=
  rfl

/-- Adjoining the variables for $z,z_1,\dots,z_i$ to `C` is adjoining the variable for `z`, then the
variables for $z_1,\dots,z_i$. -/
@[simp]
theorem adjoinList_cons (C : A.Under) (z : A.HomogeneousCycle) (l : List A.HomogeneousCycle) :
    C.adjoinList (z :: l) = (C.adjoin z).adjoinList l :=
  rfl

/-- Adjoining the variables for the concatenation of two sequences of cycles is adjoining those for
the first sequence, then those for the second. -/
theorem adjoinList_append (C : A.Under) (l l' : List A.HomogeneousCycle) :
    C.adjoinList (l ++ l') = (C.adjoinList l).adjoinList l' :=
  List.foldl_append

/-- Adjoining the variables for $z_1,\dots,z_i,z$ to `C` is adjoining those for $z_1,\dots,z_i$,
then the variable for `z`. -/
theorem adjoinList_concat (C : A.Under) (l : List A.HomogeneousCycle) (z : A.HomogeneousCycle) :
    C.adjoinList (l ++ [z]) = (C.adjoinList l).adjoin z :=
  C.adjoinList_append l [z]

end Under

variable (A) in
/-- The algebra $A\langle X \mid \partial(X) = z\rangle$ over `A`, for a finite sequence `z` of
cycles ([Avr98, Construction 6.1.1]). -/
noncomputable def adjoinCycles (l : List A.HomogeneousCycle) : A.Under :=
  (Under.refl A).adjoinList l

/-- The algebra $A\langle X\mid\partial(X)=z\rangle$ is obtained by adjoining the variables one
after the other to `A`, seen as an algebra over itself. -/
theorem adjoinCycles_eq_adjoinList (l : List A.HomogeneousCycle) :
    A.adjoinCycles l = (Under.refl A).adjoinList l :=
  rfl

/-- For the empty sequence of cycles, $A\langle X\mid\partial(X)=z\rangle$ is `A`. -/
@[simp]
theorem adjoinCycles_nil : A.adjoinCycles [] = Under.refl A :=
  rfl

/-- The algebra for the sequence $z_1,\dots,z_i,z$ is obtained from the algebra for $z_1,\dots,z_i$
by adjoining the variable for `z`. -/
theorem adjoinCycles_concat (l : List A.HomogeneousCycle) (z : A.HomogeneousCycle) :
    A.adjoinCycles (l ++ [z]) = (A.adjoinCycles l).adjoin z :=
  (Under.refl A).adjoinList_concat l z

/-! ### Regular sequences of classes -/

/-- The submodule $(w)H(A)_n$ of $H_n(A)$, for the classes `w` of a set of cycles. -/
def classIdeal (s : Set A.HomogeneousCycle) (n : ℕ) : Submodule R (A.homology n) :=
  ⨆ z ∈ s, A.classRange z n

/-- The ideal of $H(A)$ generated by the empty set of classes is zero in each degree. -/
@[simp]
theorem classIdeal_empty (n : ℕ) : classIdeal (∅ : Set A.HomogeneousCycle) n = ⊥ := by
  simp [classIdeal]

/-- In each degree, the ideal of $H(A)$ generated by the class `w` of `z` and the classes of `s` is
the sum of $wH(A)$ and of the ideal generated by the classes of `s`. -/
theorem classIdeal_insert (z : A.HomogeneousCycle) (s : Set A.HomogeneousCycle) (n : ℕ) :
    classIdeal (insert z s) n = A.classRange z n ⊔ classIdeal s n :=
  iSup_insert

/-- The ideal of $H(A)$ generated by the classes of a set of cycles increases with the set. -/
theorem classIdeal_mono {s t : Set A.HomogeneousCycle} (h : s ⊆ t) (n : ℕ) :
    classIdeal s n ≤ classIdeal t n :=
  biSup_mono h

/-- The class of `z` is regular on $H(A)/(w)H(A)$, for the classes `w` of a set of cycles: if a
class of $H(A)$ is annihilated by the class of `z` modulo $(w)H(A)$, it lies in $(w)H(A)$ if `z`
has even degree, and in the ideal of `w` and of the class of `z` if `z` has odd degree. -/
def IsRegularModulo (s : Set A.HomogeneousCycle) (z : A.HomogeneousCycle) : Prop :=
  ∀ n, ∀ x : A.homology n,
    gradeHomologyMulLeft A.grade A.differential z.val z.mem_grade z.differential_eq_zero n x ∈
      classIdeal s (z.degree + n) →
    x ∈ if Even z.degree then classIdeal s n else classIdeal (insert z s) n

/-- The classes $w_1, \dots, w_i$ of a finite sequence of cycles satisfy the condition on
annihilators in the definition of a regular sequence on $H(A)$ ([Avr98, Example 6.1.2 and the
paragraph before Proposition 6.1.7]): each $w_j$ is regular on
$H(A)/(w_1, \dots, w_{j-1})H(A)$. That $(w)H(A)\ne H(A)$ is not part of the property. -/
def IsRegularSequence (l : List A.HomogeneousCycle) : Prop :=
  ∀ l₁ z l₂, l = l₁ ++ z :: l₂ → IsRegularModulo {y | y ∈ l₁} z

/-- The empty sequence of cycles is regular. -/
theorem isRegularSequence_nil : IsRegularSequence ([] : List A.HomogeneousCycle) := by
  intro l₁ z l₂ h
  simp at h

/-- A sequence $z_1,\dots,z_i,z$ of cycles is regular if and only if $z_1,\dots,z_i$ is regular and
the class of `z` is regular on $H(A)$ modulo the ideal generated by the classes of
$z_1,\dots,z_i$. -/
theorem isRegularSequence_concat {l : List A.HomogeneousCycle} {z : A.HomogeneousCycle} :
    IsRegularSequence (l ++ [z]) ↔ IsRegularSequence l ∧ IsRegularModulo {y | y ∈ l} z := by
  constructor
  · exact fun h ↦ ⟨fun l₁ y l₂ hl ↦ h l₁ y (l₂ ++ [z]) (by simp [hl]), h l z [] rfl⟩
  · rintro ⟨h, hz⟩ l₁ y l₂ hl
    rcases List.eq_nil_or_concat l₂ with rfl | ⟨l₂, y', rfl⟩
    · obtain ⟨rfl, h'⟩ := List.append_inj' hl rfl
      obtain rfl : z = y := by simpa using h'
      exact hz
    · refine h l₁ y l₂ ?_
      have : l ++ [z] = (l₁ ++ y :: l₂) ++ [y'] := by simpa using hl
      exact (List.append_inj' this rfl).1

/-- An initial segment of a regular sequence is regular. -/
theorem IsRegularSequence.of_append {l l' : List A.HomogeneousCycle}
    (h : IsRegularSequence (l ++ l')) : IsRegularSequence l :=
  fun l₁ z l₂ hl ↦ h l₁ z (l₂ ++ l') (by simp [hl])

/-! ### The inductive step -/

namespace Under

variable {C : A.Under} {s : Set A.HomogeneousCycle} {z : A.HomogeneousCycle}

/-- The map $H(A) \to H(C)$ sends $wH(A)$ to $wH(C)$. -/
theorem map_classRange_le (C : A.Under) (z : A.HomogeneousCycle) (n : ℕ) :
    (A.classRange z n).map (C.homologyMap n) ≤ C.algebra.classRange (C.mapCycle z) n := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, hb, hzb, c, hc, hx⟩ := (mk_mem_mulClassRange_iff x).1 hx
  refine (mk_mem_mulClassRange_iff _).2 ⟨C.hom b, by rw [C.comm, hb, map_zero], ?_, C.hom c,
    C.map_grade hc, ?_⟩
  · rw [mapCycle_val, ← map_mul]
    exact C.map_grade hzb
  · rw [mapCycle_val, C.comm, ← map_mul, ← map_add]
    exact congrArg C.hom hx

/-- The image of $(w)H(A)$ in the homology of $C\langle x\rangle$ is zero, if that in $H(C)$ is,
and so is the image of the class of the cycle killed by the variable. -/
theorem classIdeal_insert_le_ker (hs : ∀ n, classIdeal s n ≤ LinearMap.ker (C.homologyMap n))
    (n : ℕ) : classIdeal (insert z s) n ≤ LinearMap.ker ((C.adjoin z).homologyMap n) := by
  rw [classIdeal_insert, ker_homologyMap_adjoin]
  refine sup_le (Submodule.map_le_iff_le_comap.1 ((map_classRange_le C z n).trans
    (classRange_le_ker_homologyMap_adjoinCycle n))) ((hs n).trans fun x hx ↦ ?_)
  rw [Submodule.mem_comap, LinearMap.mem_ker.1 hx]
  exact zero_mem _

/-- If $H(A) \to H(C)$ is surjective, it maps $wH(A)$ onto $wH(C)$. -/
theorem map_classRange (hC : ∀ n, Function.Surjective (C.homologyMap n)) (n : ℕ) :
    (A.classRange z n).map (C.homologyMap n) = C.algebra.classRange (C.mapCycle z) n := by
  rcases lt_or_ge n z.degree with hn | hn
  · rw [classRange, classRange, mulClassRange_eq_bot _ _ z.mem_grade hn,
      mulClassRange_eq_bot _ _ (C.mapCycle z).mem_grade hn, Submodule.map_bot]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h₁ := mulClassRange_add A.grade A.differential z.mem_grade z.differential_eq_zero k
    have h₂ := mulClassRange_add _ _ (C.mapCycle z).mem_grade (C.mapCycle z).differential_eq_zero k
    refine (congrArg _ h₁).trans (Eq.trans ?_ h₂.symm)
    rw [← LinearMap.range_comp]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, (C.homologyMap_mulLeft z k x).symm⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hC k y
      exact ⟨x, C.homologyMap_mulLeft z k x⟩

/-- Let $H(A)/(w)H(A) \cong H(C)$. The class of `z` is regular on $H(A)/(w)H(A)$ if and only if its
image is regular on $H(C)$. -/
theorem isRegularClass_mapCycle_iff (hC : ∀ n, Function.Surjective (C.homologyMap n))
    (hker : ∀ n, LinearMap.ker (C.homologyMap n) = classIdeal s n) :
    C.algebra.IsRegularClass (C.mapCycle z) ↔ IsRegularModulo s z := by
  have key {n : ℕ} (x : A.homology n) :
      C.homologyMap n x ∈ C.algebra.classAnnihilator (C.mapCycle z) n ↔
        gradeHomologyMulLeft A.grade A.differential z.val z.mem_grade z.differential_eq_zero n x ∈
          classIdeal s (z.degree + n) := by
    rw [← hker, LinearMap.mem_ker, C.homologyMap_mulLeft]
    exact mem_classAnnihilator_iff
  have key' {n : ℕ} (x : A.homology n) :
      C.homologyMap n x ∈ (if Even z.degree then (⊥ : Submodule R (C.algebra.homology n)) else
        C.algebra.classRange (C.mapCycle z) n) ↔
        x ∈ if Even z.degree then classIdeal s n else classIdeal (insert z s) n := by
    split_ifs with h
    · rw [Submodule.mem_bot, ← hker, LinearMap.mem_ker]
    · rw [← map_classRange hC, classIdeal_insert, ← hker, ← Submodule.comap_map_eq,
        Submodule.mem_comap]
  constructor
  · exact fun h n x hx ↦ (key' x).1 (h n ((key x).2 hx))
  · intro h n y hy
    obtain ⟨x, rfl⟩ := hC n y
    exact (key' x).2 (h n x ((key x).1 hy))

/-- The inductive step of [Avr98, Proposition 6.1.7, (i) ⟹ (ii)]: if
$H(A)/(w)H(A) \cong H(C)$ and the class of `z` is regular on $H(A)/(w)H(A)$, then the quotient of
$H(A)$ by the ideal of `w` and the class of `z` is $H(C\langle x \mid \partial x = z\rangle)$. -/
theorem homologyMap_adjoin_surjective_and_ker (hC : ∀ n, Function.Surjective (C.homologyMap n))
    (hker : ∀ n, LinearMap.ker (C.homologyMap n) = classIdeal s n) (hz : IsRegularModulo s z)
    (n : ℕ) : Function.Surjective ((C.adjoin z).homologyMap n) ∧
      LinearMap.ker ((C.adjoin z).homologyMap n) = classIdeal (insert z s) n := by
  have hreg := (isRegularClass_mapCycle_iff hC hker).2 hz
  refine ⟨homologyMap_adjoin_surjective (homologyMap_adjoinCycle_surjective hreg n) (hC n), ?_⟩
  rw [ker_homologyMap_adjoin, ker_homologyMap_adjoinCycle hreg, ← map_classRange hC,
    Submodule.comap_map_eq, hker, classIdeal_insert]

end Under

/-! ### The equivalence for finite sequences -/

private theorem setOf_mem_concat {α : Type*} (l : List α) (z : α) :
    {y | y ∈ l ++ [z]} = insert z {y | y ∈ l} := by
  ext
  simp [or_comm]

/-- The image of $(w)H(A)$ in the homology of $A\langle X\rangle$ is zero. -/
theorem classIdeal_le_ker (l : List A.HomogeneousCycle) (n : ℕ) :
    classIdeal {y | y ∈ l} n ≤ LinearMap.ker ((A.adjoinCycles l).homologyMap n) := by
  induction l using List.reverseRecOn generalizing n with
  | nil =>
    rw [show {y : A.HomogeneousCycle | y ∈ []} = ∅ by simp, classIdeal_empty]
    exact bot_le
  | append_singleton l z ih =>
    rw [adjoinCycles_concat, setOf_mem_concat]
    exact Under.classIdeal_insert_le_ker ih n

/-- For a regular sequence, $H(A) \to H(A\langle X\rangle)$ is surjective with kernel
$(w)H(A)$. -/
theorem IsRegularSequence.homologyMap_surjective_and_ker {l : List A.HomogeneousCycle}
    (h : IsRegularSequence l) (n : ℕ) :
    Function.Surjective ((A.adjoinCycles l).homologyMap n) ∧
      LinearMap.ker ((A.adjoinCycles l).homologyMap n) = classIdeal {y | y ∈ l} n := by
  induction l using List.reverseRecOn generalizing n with
  | nil =>
    rw [show {y : A.HomogeneousCycle | y ∈ []} = ∅ by simp, classIdeal_empty]
    exact ⟨Under.homologyMap_refl_surjective n, Under.ker_homologyMap_refl n⟩
  | append_singleton l z ih =>
    obtain ⟨h, hz⟩ := isRegularSequence_concat.1 h
    rw [adjoinCycles_concat, setOf_mem_concat]
    exact Under.homologyMap_adjoin_surjective_and_ker (fun n ↦ (ih h n).1) (fun n ↦ (ih h n).2) hz n

/-- If $H(A) \to H(A\langle x_1, \dots, x_j\rangle)$ is surjective for all $j\le i$, the sequence
$w_1, \dots, w_i$ is regular. -/
theorem isRegularSequence_of_forall_surjective {l : List A.HomogeneousCycle}
    (h : ∀ l' l'', l = l' ++ l'' → ∀ n, Function.Surjective ((A.adjoinCycles l').homologyMap n)) :
    IsRegularSequence l := by
  induction l using List.reverseRecOn with
  | nil => exact isRegularSequence_nil
  | append_singleton l z ih =>
    have hl := ih fun l' l'' hl ↦ h l' (l'' ++ [z]) (by simp [hl])
    refine isRegularSequence_concat.2 ⟨hl, ?_⟩
    have hlz := h (l ++ [z]) [] (by simp)
    refine (Under.isRegularClass_mapCycle_iff (fun n ↦ (hl.homologyMap_surjective_and_ker n).1)
      fun n ↦ (hl.homologyMap_surjective_and_ker n).2).1 (isRegularClass_of_surjective fun n ↦ ?_)
    have := hlz n
    rw [adjoinCycles_concat] at this
    exact Under.homologyMap_adjoinCycle_surjective_of_adjoin this

namespace Under

variable {C : A.Under} {z : A.HomogeneousCycle}

/-- If $H(A) \to H(C\langle x \mid \partial x = z\rangle)$ is surjective, then
$H(C) = \alpha(H(A)) + wH(C)$, for the map $\alpha$ from $H(A)$ to $H(C)$. -/
theorem range_homologyMap_sup_classRange_eq_top
    (h : ∀ n, Function.Surjective ((C.adjoin z).homologyMap n)) (n : ℕ) :
    LinearMap.range (C.homologyMap n) ⊔ C.algebra.classRange (C.mapCycle z) n = ⊤ := by
  have hz := isRegularClass_of_surjective fun n ↦ homologyMap_adjoinCycle_surjective_of_adjoin (h n)
  refine eq_top_iff.2 fun y _ ↦ ?_
  obtain ⟨x, hx⟩ := h n ((C.algebra.adjoinCycle (C.mapCycle z)).homologyMap n y)
  rw [homologyMap_adjoin_apply] at hx
  refine Submodule.mem_sup.2 ⟨_, ⟨x, rfl⟩, y - C.homologyMap n x, ?_, add_sub_cancel _ _⟩
  rw [← ker_homologyMap_adjoinCycle hz, LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact hx.symm

/-- If $H(C) = \alpha(H(A)) + wH(C)$ for a class `w` of positive degree, then the map $\alpha$ from
$H(A)$ to $H(C)$ is surjective. -/
theorem homologyMap_surjective_of_sup_eq_top (hz : 0 < z.degree)
    (h : ∀ n, LinearMap.range (C.homologyMap n) ⊔ C.algebra.classRange (C.mapCycle z) n = ⊤)
    (n : ℕ) : Function.Surjective (C.homologyMap n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine LinearMap.range_eq_top.1 ((sup_eq_left.2 ?_).symm.trans (h n))
    rcases lt_or_ge n z.degree with hn | hn
    · exact (mulClassRange_eq_bot _ _ (C.mapCycle z).mem_grade hn).le.trans bot_le
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have := mulClassRange_add _ _ (C.mapCycle z).mem_grade (C.mapCycle z).differential_eq_zero k
      refine this.le.trans ?_
      rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := ih k (by lia) y
      exact ⟨_, C.homologyMap_mulLeft z k x⟩

end Under

/-- **[Avr98, Proposition 6.1.7, (iii) ⟹ (i)]** for a finite sequence, in terms of the property that
Nakayama's lemma gives for the classes of degree zero: if $H(A) \to H(A\langle X\rangle)$ is
surjective, then the sequence is regular. -/
theorem isRegularSequence_of_surjective {l : List A.HomogeneousCycle}
    (hN : ∀ l₁ z l₂, l = l₁ ++ z :: l₂ → z.degree = 0 → ∀ n,
      LinearMap.range ((A.adjoinCycles l₁).homologyMap n) ⊔
        (A.adjoinCycles l₁).algebra.classRange ((A.adjoinCycles l₁).mapCycle z) n = ⊤ →
      LinearMap.range ((A.adjoinCycles l₁).homologyMap n) = ⊤)
    (h : ∀ n, Function.Surjective ((A.adjoinCycles l).homologyMap n)) : IsRegularSequence l := by
  refine isRegularSequence_of_forall_surjective fun l' l'' hl ↦ ?_
  induction l'' generalizing l' with
  | nil =>
    obtain rfl : l = l' := by simpa using hl
    exact h
  | cons z l'' ih =>
    have hz := ih (l' ++ [z]) (by simp [hl])
    rw [adjoinCycles_concat] at hz
    have htop := Under.range_homologyMap_sup_classRange_eq_top hz
    rcases Nat.eq_zero_or_pos z.degree with h0 | h0
    · exact fun n ↦ LinearMap.range_eq_top.1 (hN l' z l'' hl h0 n (htop n))
    · exact Under.homologyMap_surjective_of_sup_eq_top h0 htop

/-! ### Noetherian homology -/

/-- If the modules $H_n(A)$ are Noetherian, so are the modules
$H_n(A\langle x \mid \partial x = z\rangle)$. -/
theorem isNoetherian_homology_adjoinCycle (hA : ∀ n, IsNoetherian R (A.homology n))
    (z : A.HomogeneousCycle) (n : ℕ) : IsNoetherian R ((A.adjoinCycle z).algebra.homology n) := by
  rcases Nat.even_or_odd z.degree with h | h
  · rw [adjoinCycle_of_even h]
    have := A.isDifferentialGradedAlgebra_adjoinExteriorVariable z h
    have hd := oddExtensionDifferential_inclusion A.grade A.differential (z.degree + 1) z.val
    have := hA n
    rcases le_or_gt n z.degree with hn | hn
    · exact isNoetherian_of_surjective _ (LinearMap.range_eq_top.2
        (OddVariableExtension.homologyMap_surjective_of_le A.grade A.differential z.degree _ hd hn))
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + (z.degree + 1) := ⟨n - (z.degree + 1), by lia⟩
      have := hA k
      exact isNoetherian_of_range_eq_ker _ _
        (OddVariableExtension.range_homologyMap_eq_ker_homologyCoeff A.grade A.differential
          z.degree _ hd k)
  · rw [adjoinCycle_of_odd h]
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have := hA n
      rcases le_or_gt n z.degree with hn | hn
      · exact isNoetherian_of_surjective _ (LinearMap.range_eq_top.2
          (EvenVariableAlgebra.homologyMap_surjective_of_le A.grade A.differential z.degree _
            z.mem_grade z.differential_eq_zero h hn))
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + (z.degree + 1) := ⟨n - (z.degree + 1), by lia⟩
        have : IsNoetherian R (gradeHomology (EvenVariableAlgebra.grade A.grade (z.degree + 1))
          (evenPolynomialDifferential A.grade A.differential z.val) k) := ih k (by lia)
        exact isNoetherian_of_range_eq_ker _ _
          (EvenVariableAlgebra.range_homologyMap_eq_ker_homologyShift A.grade A.differential
            z.degree _ z.mem_grade z.differential_eq_zero h k)

/-- If all the $H_n(A)$ are Noetherian `R`-modules, then so are the homology modules of
$A\langle X\mid\partial(X)=z\rangle$, for every finite sequence `z` of cycles. -/
theorem isNoetherian_homology_adjoinCycles (hA : ∀ n, IsNoetherian R (A.homology n))
    (l : List A.HomogeneousCycle) (n : ℕ) :
    IsNoetherian R ((A.adjoinCycles l).algebra.homology n) := by
  induction l using List.reverseRecOn generalizing n with
  | nil => exact hA n
  | append_singleton l z ih =>
    rw [adjoinCycles_concat]
    exact isNoetherian_homology_adjoinCycle ih _ n

/-! ### Nakayama's lemma -/

variable (A) in
/-- The ideal of the scalars which are boundaries of `A`; the ring `R` acts on $H(A)$ through its
quotient by this ideal, which is a subring of $H_0(A)$. -/
def boundaryIdeal : Ideal R :=
  (LinearMap.range A.differential).comap (Algebra.linearMap R A.carrier)

/-- An element `r` of `R` lies in the boundary ideal of `A` if and only if its image in `A` is a
boundary. -/
theorem mem_boundaryIdeal {r : R} :
    r ∈ A.boundaryIdeal ↔ algebraMap R A.carrier r ∈ LinearMap.range A.differential :=
  Iff.rfl

/-- The scalars which are boundaries of `A` annihilate the homology. -/
theorem smul_homology_eq_zero {r : R} (hr : r ∈ A.boundaryIdeal) {n : ℕ} (x : A.homology n) :
    r • x = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, hb⟩ := mem_boundaryIdeal.1 hr
  have hb' : A.differential (gradedPart A.grade b 1) = algebraMap R A.carrier r := by
    rw [← gradedPart_differential, hb,
      gradedPart_of_mem_same _ (SetLike.algebraMap_mem_graded A.grade r)]
  refine (gradeHomology_mk_eq_zero_iff A.grade A.differential (r • x)).2
    ⟨gradedPart A.grade b 1 * ((x : A.grade n) : A.carrier), ?_, ?_⟩
  · rw [add_comm]
    exact SetLike.mul_mem_graded (gradedPart_mem _ _ _) (gradeCycles.coe_mem x)
  · rw [IsDifferentialGradedAlgebra.leibniz (𝒜 := A.grade) (gradedPart_mem _ _ _)
      (gradeCycles.coe_mem x), gradeCycles.differential_coe, mul_zero, smul_zero, add_zero, hb',
      ← Algebra.smul_def]
    rfl

/-- The boundary ideal of `A` is contained in that of every algebra `C` over `A`. -/
theorem Under.boundaryIdeal_le (C : A.Under) : A.boundaryIdeal ≤ C.algebra.boundaryIdeal := by
  intro r hr
  obtain ⟨b, hb⟩ := mem_boundaryIdeal.1 hr
  exact ⟨C.hom b, by rw [C.comm, hb, AlgHom.commutes, Algebra.linearMap_apply]⟩

/-- For a cycle of degree zero which is a scalar `r`, the submodule $wH_n(A)$ is contained in
$rH_n(A)$. -/
theorem classRange_le_smul_top {z : A.HomogeneousCycle} (hz : z.degree = 0) {r : R}
    (hr : z.val = algebraMap R A.carrier r) (n : ℕ) :
    A.classRange z n ≤ Ideal.span {r} • (⊤ : Submodule R (A.homology n)) := by
  intro x hx
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, hb, hzb, c, hc, hx⟩ := (mk_mem_mulClassRange_iff x).1 hx
  obtain ⟨b', hb', hzb', ⟨j, hj, hbj⟩ | ⟨h, -⟩⟩ :=
    exists_homogeneous_mul_eq A.grade A.differential z.mem_grade hb hzb
  · obtain rfl : j = n := by lia
    have : (Submodule.Quotient.mk x : A.homology j) = r • Submodule.Quotient.mk
        (gradeCycles.ofMem A.grade A.differential b' hbj hb') := by
      refine (gradeHomology_mk_eq_mk_iff A.grade A.differential x (r • _)).2 ⟨c, hc, ?_⟩
      change A.differential c = _ - r • b'
      rw [← hx, ← hzb', hr, ← Algebra.smul_def, add_sub_cancel_left]
    rw [this]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self r) Submodule.mem_top
  · lia

/-- **Nakayama's lemma** for the homology of an algebra `C` over `A`: let $H_n(C)$ be finite over
`R`, and let `z` be a cycle of degree zero which is a scalar in the Jacobson radical of the ideal
of the boundaries. If $H_n(C) = \alpha(H_n(A)) + wH_n(C)$, the map $\alpha$ from $H_n(A)$ to
$H_n(C)$ is surjective. -/
theorem Under.range_homologyMap_eq_top (C : A.Under) {z : A.HomogeneousCycle} (hz : z.degree = 0)
    {r : R} (hr : r ∈ A.boundaryIdeal.jacobson) (hzr : z.val = algebraMap R A.carrier r) {n : ℕ}
    [Module.Finite R (C.algebra.homology n)]
    (h : LinearMap.range (C.homologyMap n) ⊔ C.algebra.classRange (C.mapCycle z) n = ⊤) :
    LinearMap.range (C.homologyMap n) = ⊤ := by
  have hzr' : (C.mapCycle z).val = algebraMap R C.algebra.carrier r := by
    rw [mapCycle_val, hzr, AlgHom.commutes]
  have hle : (⊤ : Submodule R (C.algebra.homology n)) ≤ LinearMap.range (C.homologyMap n) ⊔
      Ideal.span {r} • ⊤ :=
    h.ge.trans (sup_le_sup_left (classRange_le_smul_top (z := C.mapCycle z) hz hzr' n) _)
  have hJ : A.boundaryIdeal • (⊤ : Submodule R (C.algebra.homology n)) = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun x hx ↦ Submodule.smul_induction_on hx
      (fun s hs y _ ↦ smul_homology_eq_zero (C.boundaryIdeal_le hs) y)
      fun x y hx hy ↦ by rw [hx, hy, add_zero]
  have := Submodule.sup_eq_sup_smul_of_le_smul_of_le_jacobson Module.Finite.fg_top
    ((Ideal.span_singleton_le_iff_mem _).2 hr) hle
  rwa [hJ, sup_bot_eq, sup_top_eq, eq_comm] at this

end StrictCommDGAlgebra

end DividedPowers.TateResolution
