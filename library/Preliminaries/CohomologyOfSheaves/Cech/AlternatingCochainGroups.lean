/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Cech/AlternatingCochainGroups.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The alternating and the ordered Čech complex

Let `U : I → Opens X` be a family of open subsets of a space `X` and `ℱ` an abelian presheaf on
`X`.  This file constructs the Čech complex of `ℱ` on all tuples of indices, its subcomplex of
alternating cochains and, for a linear order on `I`, the complex of the strictly increasing
tuples.  The last two are isomorphic.

## Main definitions

* `CechCochains.cechD`: the differential of the Čech complex.
* `CechCochains.alternatingSubgroup`: the group of alternating cochains.
* `CechCochains.ordD`: the differential of the ordered Čech complex.
* `CechCochains.ofOrd`: the comparison map from ordered cochains to all cochains.

## Main results

* `CechCochains.isAlternating_cechD`: the differential preserves alternating cochains.
* `CechCochains.ofOrd_ordD`: the comparison map commutes with the differentials.
* `CechCochains.ordAddEquivAlternating`: it is an isomorphism onto the alternating cochains.

## References

* [Stacks Project, Tag 01FG](https://stacks.math.columbia.edu/tag/01FG)
* [Stacks Project, Tag 01FJ](https://stacks.math.columbia.edu/tag/01FJ)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

namespace CechCochains

variable {X : TopCat} {I : Type*} (U : I → Opens X) (ℱ : TopCat.Presheaf Ab X)

/-! ## Intersections of the cover -/

/-- The intersection `U_{i_0} ∩ … ∩ U_{i_{p-1}}` of the members with indices in a tuple. -/
def inter {p : ℕ} (i : Fin p → I) : Opens X := ⨅ k, U (i k)

/-- Omitting an index makes the intersection larger. -/
theorem inter_le_omit {p : ℕ} (i : Fin (p + 1) → I) (j : Fin (p + 1)) :
    inter U i ≤ inter U (i ∘ j.succAbove) := by
  refine le_iInf fun k ↦ ?_
  exact iInf_le (fun k ↦ U (i k)) (j.succAbove k)

/-- The intersection is invariant under permuting the index tuple. -/
theorem inter_comp_perm {p : ℕ} (i : Fin p → I) (e : Equiv.Perm (Fin p)) :
    inter U (i ∘ e) = inter U i := by
  change (⨅ k, U (i (e k))) = ⨅ k, U (i k)
  exact e.iInf_comp (g := fun k ↦ U (i k))

/-! ## The (full) Čech complex -/

/-- A Čech cochain of degree `p`: a section of `ℱ` on `U_{i_0…i_p}` for every tuple of indices. -/
def Cochain (p : ℕ) : Type _ := (i : Fin (p + 1) → I) → (ℱ.obj (op (inter U i)) : Type _)

/-- Čech cochains form an abelian group under pointwise operations. -/
instance (p : ℕ) : AddCommGroup (Cochain U ℱ p) := by
  unfold Cochain; infer_instance

/-- Addition of Čech cochains is pointwise. -/
@[simp] theorem Cochain.add_apply {p : ℕ} (s t : Cochain U ℱ p) (i : Fin (p + 1) → I) :
    (s + t) i = s i + t i := rfl

/-- The zero Čech cochain vanishes at every tuple. -/
@[simp] theorem Cochain.zero_apply {p : ℕ} (i : Fin (p + 1) → I) :
    (0 : Cochain U ℱ p) i = 0 := rfl

/-- Negation of Čech cochains is pointwise. -/
@[simp] theorem Cochain.neg_apply {p : ℕ} (s : Cochain U ℱ p) (i : Fin (p + 1) → I) :
    (-s) i = -(s i) := rfl

/-- Restriction map `ℱ(V) → ℱ(W)` for `W ≤ V`, as a group homomorphism on sections. -/
def restr {V W : Opens X} (h : W ≤ V) : (ℱ.obj (op V) : Type _) →+ (ℱ.obj (op W) : Type _) :=
  (ℱ.map (homOfLE h).op).hom

/-- Restriction is functorial: restricting along `W ≤ V` then `Z ≤ W` equals restricting
along `Z ≤ V`. -/
theorem restr_restr {V W Z : Opens X} (h1 : W ≤ V) (h2 : Z ≤ W) (x : (ℱ.obj (op V) : Type _)) :
    restr ℱ h2 (restr ℱ h1 x) = restr ℱ (h2.trans h1) x := by
  unfold restr
  exact (ConcreteCategory.congr_hom (ℱ.map_comp (homOfLE h1).op (homOfLE h2).op) x).symm

/-- Restriction to the same open is the identity. -/
theorem restr_self {V : Opens X} (h : V ≤ V) (x : (ℱ.obj (op V) : Type _)) : restr ℱ h x = x :=
  ConcreteCategory.congr_hom (ℱ.map_id (op V)) x

/-- The Čech differential `d : Č^p → Č^{p+1}`:
`d(s)_{i_0…i_{p+1}} = ∑_{j=0}^{p+1} (-1)^j s_{i_0…î_j…i_{p+1}}|_{U_{i_0…i_{p+1}}}`. -/
def cechD (p : ℕ) : Cochain U ℱ p →+ Cochain U ℱ (p + 1) where
  toFun s := fun i ↦
    ∑ j : Fin (p + 2),
      ((-1 : ℤ) ^ (j : ℕ)) • restr ℱ (inter_le_omit U i j) (s (i ∘ j.succAbove))
  map_zero' := by
    funext i
    rw [Cochain.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Cochain.zero_apply, map_zero, smul_zero]
  map_add' s t := by
    funext i
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans Finset.sum_add_distrib
    exact (congrArg _ (map_add _ _ _)).trans (smul_add _ _ _)

/-- The value of the Čech differential at a tuple. -/
theorem cechD_apply {p : ℕ} (s : Cochain U ℱ p) (i : Fin (p + 2) → I) :
    cechD U ℱ p s i = ∑ j : Fin (p + 2),
      ((-1 : ℤ) ^ (j : ℕ)) • restr ℱ (inter_le_omit U i j) (s (i ∘ j.succAbove)) := rfl

/-! ## The alternating Čech complex -/

/-- The canonical identification `ℱ(U_i) → ℱ(U_{i ∘ σ})` for a permutation `σ`,
coming from the equality of opens `U_{i ∘ σ} = U_i`. -/
def permIso {p : ℕ} (i : Fin (p + 1) → I) (σ : Equiv.Perm (Fin (p + 1))) :
    (ℱ.obj (op (inter U i)) : Type _) →+ (ℱ.obj (op (inter U (i ∘ σ))) : Type _) :=
  (ℱ.map (eqToHom (by rw [inter_comp_perm U i σ])).op).hom

/-- `permIso` is a restriction map. -/
private theorem permIso_apply {p : ℕ} (i : Fin (p + 1) → I) (σ : Equiv.Perm (Fin (p + 1)))
    (x : (ℱ.obj (op (inter U i)) : Type _)) :
    permIso U ℱ i σ x = restr ℱ (inter_comp_perm U i σ).le x := rfl

/-- `permIso` for the identity permutation is the identity map. -/
theorem permIso_one {p : ℕ} (i : Fin (p + 1) → I) (x : (ℱ.obj (op (inter U i)) : Type _)) :
    permIso U ℱ i (1 : Equiv.Perm (Fin (p+1))) x = x :=
  restr_self ℱ _ x

/-- `permIso` is compatible with composition of permutations. -/
theorem permIso_comp {p : ℕ} (i : Fin (p + 1) → I) (σ τ : Equiv.Perm (Fin (p + 1)))
    (x : (ℱ.obj (op (inter U i)) : Type _)) :
    permIso U ℱ (i ∘ σ) τ (permIso U ℱ i σ x) = permIso U ℱ i (σ * τ) x :=
  restr_restr ℱ (inter_comp_perm U i σ).le (inter_comp_perm U (i ∘ σ) τ).le x

/-- Restricted sections agree along equal indices, whatever the restriction proofs. -/
private theorem restr_congr {α : Type*} (F : α → Opens X)
    (x : (a : α) → (ℱ.obj (op (F a)) : Type _))
    {a b : α} (hab : a = b) {W : Opens X} (h1 : W ≤ F a) (h2 : W ≤ F b) :
    restr ℱ h1 (x a) = restr ℱ h2 (x b) := by
  subst hab
  rfl

/-- A cochain is alternating if it vanishes on tuples with a repeated index, and exchanging two
entries of a tuple changes the sign of the value. -/
def IsAlternating {p : ℕ} (s : Cochain U ℱ p) : Prop :=
  (∀ i : Fin (p + 1) → I, ¬ Function.Injective i → s i = 0) ∧
  (∀ (i : Fin (p + 1) → I) (a b : Fin (p + 1)), a ≠ b →
      s (i ∘ Equiv.swap a b) = - permIso U ℱ i (Equiv.swap a b) (s i))

/-- The alternating cochains form a subgroup `Č_alt^p ⊆ Č^p`. -/
@[stacks 01FG "the group `Č_alt^p(𝒰, ℱ)` of alternating cochains"]
def alternatingSubgroup (p : ℕ) : AddSubgroup (Cochain U ℱ p) where
  carrier := {s | IsAlternating U ℱ s}
  zero_mem' := by
    refine ⟨fun i _ ↦ rfl, fun i a b _ ↦ ?_⟩
    rw [Cochain.zero_apply, Cochain.zero_apply, map_zero, neg_zero]
  add_mem' {s t} hs ht := by
    refine ⟨fun i hi ↦ by rw [Cochain.add_apply, hs.1 i hi, ht.1 i hi, add_zero],
      fun i a b hab ↦ ?_⟩
    rw [Cochain.add_apply, hs.2 i a b hab, ht.2 i a b hab, Cochain.add_apply, map_add]
    abel
  neg_mem' {s} hs := by
    refine ⟨fun i hi ↦ by rw [Cochain.neg_apply, hs.1 i hi, neg_zero],
      fun i a b hab ↦ ?_⟩
    rw [Cochain.neg_apply, hs.2 i a b hab, Cochain.neg_apply, map_neg]

/-! ## The ordered Čech complex -/

variable [LinearOrder I]

/-- A strictly increasing tuple of indices. -/
abbrev OrdIndex (p : ℕ) : Type _ := {i : Fin (p + 1) → I // StrictMono i}

/-- A degree-`p` ordered Čech cochain : a section of `ℱ` on
`U_{i_0…i_p}` for every strictly increasing tuple. -/
def OrdCochain (p : ℕ) : Type _ :=
  (i : OrdIndex (I := I) p) → (ℱ.obj (op (inter U i.1)) : Type _)

/-- Ordered Čech cochains form an abelian group under pointwise operations. -/
instance (p : ℕ) : AddCommGroup (OrdCochain U ℱ p) := by
  unfold OrdCochain; infer_instance

/-- Addition of ordered Čech cochains is pointwise. -/
@[simp] theorem OrdCochain.add_apply {p : ℕ} (s t : OrdCochain U ℱ p) (i : OrdIndex (I := I) p) :
    (s + t) i = s i + t i := rfl

/-- The zero ordered Čech cochain vanishes at every strictly increasing tuple. -/
@[simp] theorem OrdCochain.zero_apply {p : ℕ} (i : OrdIndex (I := I) p) :
    (0 : OrdCochain U ℱ p) i = 0 := rfl

/-- Negation of ordered Čech cochains is pointwise. -/
@[simp] theorem OrdCochain.neg_apply {p : ℕ} (s : OrdCochain U ℱ p) (i : OrdIndex (I := I) p) :
    (-s) i = -(s i) := rfl

/-- Omitting an index from a strictly increasing tuple yields a strictly increasing
tuple. -/
theorem strictMono_omit {p : ℕ} {i : Fin (p + 1) → I} (hi : StrictMono i)
    (j : Fin (p + 1)) : StrictMono (i ∘ j.succAbove) :=
  hi.comp (Fin.strictMono_succAbove j)

/-- The ordered Čech differential `d : Č_ord^p → Č_ord^{p+1}`. -/
def ordD (p : ℕ) : OrdCochain U ℱ p →+ OrdCochain U ℱ (p + 1) where
  toFun s := fun i ↦
    ∑ j : Fin (p + 2),
      ((-1 : ℤ) ^ (j : ℕ)) •
        restr ℱ (inter_le_omit U i.1 j) (s ⟨i.1 ∘ j.succAbove, strictMono_omit i.2 j⟩)
  map_zero' := by
    funext i
    rw [OrdCochain.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [OrdCochain.zero_apply, map_zero, smul_zero]
  map_add' s t := by
    funext i
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans Finset.sum_add_distrib
    exact (congrArg _ (map_add _ _ _)).trans (smul_add _ _ _)

/-- The value of the ordered Čech differential at a strictly increasing tuple. -/
theorem ordD_apply {p : ℕ} (s : OrdCochain U ℱ p) (i : OrdIndex (I := I) (p + 1)) :
    ordD U ℱ p s i = ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) •
      restr ℱ (inter_le_omit U i.1 j) (s ⟨i.1 ∘ j.succAbove, strictMono_omit i.2 j⟩) := rfl

/-! ## The comparison map -/

/-- For an injective tuple `i`, sorting it gives a strictly increasing tuple. -/
theorem strictMono_sort {p : ℕ} (i : Fin (p + 1) → I) (hi : Function.Injective i) :
    StrictMono (i ∘ (Tuple.sort i)) :=
  (Tuple.monotone_sort i).strictMono_of_injective (hi.comp (Tuple.sort i).injective)

/-- The comparison map `Č_ord^p → Č^p`: the value at a tuple `i` is zero if `i` has a repeated
index, and else `sgn(σ) • s (i ∘ σ)`, where `σ` sorts `i`. -/
noncomputable def ofOrd (p : ℕ) : OrdCochain U ℱ p →+ Cochain U ℱ p where
  toFun s := fun i ↦
    if hi : Function.Injective i then
      (Equiv.Perm.sign (Tuple.sort i) : ℤ) •
        ℱ.map (eqToHom (by rw [inter_comp_perm U i (Tuple.sort i)])).op
          (s ⟨i ∘ (Tuple.sort i), strictMono_sort i hi⟩)
    else 0
  map_zero' := by
    funext i
    rw [Cochain.zero_apply]
    by_cases hi : Function.Injective i
    · simp only [dite_eq_left hi, OrdCochain.zero_apply, map_zero, smul_zero]
    · simp only [dite_eq_right hi]
  map_add' s t := by
    funext i
    by_cases hi : Function.Injective i
    · change _ = (dite (Function.Injective i) _ _ : (ℱ.obj (op (inter U i)) : Type _)) +
        dite (Function.Injective i) _ _
      simp only [dite_eq_left hi]
      exact (congrArg _ (map_add _ _ _)).trans (smul_add _ _ _)
    · change _ = (dite (Function.Injective i) _ _ : (ℱ.obj (op (inter U i)) : Type _)) +
        dite (Function.Injective i) _ _
      simp only [dite_eq_right hi, add_zero]

/-- The projection `Č^p → Č_ord^p`, restricting a cochain to strictly increasing
tuples. -/
def toOrd (p : ℕ) : Cochain U ℱ p →+ OrdCochain U ℱ p where
  toFun t := fun i ↦ t i.1
  map_zero' := by funext i; rfl
  map_add' s t := by funext i; rfl

/-- The value of the projection at a strictly increasing tuple. -/
theorem toOrd_apply {p : ℕ} (t : Cochain U ℱ p) (i : OrdIndex (I := I) p) :
    toOrd U ℱ p t i = t i.1 := rfl

/-- The comparison map at an injective tuple. -/
theorem ofOrd_apply_of_injective {p : ℕ} (s : OrdCochain U ℱ p) (i : Fin (p + 1) → I)
    (hi : Function.Injective i) :
    (ofOrd U ℱ p s) i =
      (Equiv.Perm.sign (Tuple.sort i) : ℤ) •
        ℱ.map (eqToHom (by rw [inter_comp_perm U i (Tuple.sort i)])).op
          (s ⟨i ∘ (Tuple.sort i), strictMono_sort i hi⟩) :=
  dite_eq_left hi

/-- The comparison map at a non-injective tuple. -/
theorem ofOrd_apply_of_not_injective {p : ℕ} (s : OrdCochain U ℱ p) (i : Fin (p + 1) → I)
    (hi : ¬ Function.Injective i) :
    (ofOrd U ℱ p s) i = 0 :=
  dite_eq_right hi

/-- The comparison map can be computed with any permutation that sorts the tuple. -/
theorem ofOrd_apply_of_strictMono {p : ℕ} (s : OrdCochain U ℱ p) (i : Fin (p + 1) → I)
    (σ : Equiv.Perm (Fin (p + 1))) (hσ : StrictMono (i ∘ σ)) :
    ofOrd U ℱ p s i =
      (Equiv.Perm.sign σ : ℤ) • restr ℱ (inter_comp_perm U i σ).ge (s ⟨i ∘ σ, hσ⟩) := by
  have hi : Function.Injective i := (σ.injective_comp i).1 hσ.injective
  obtain rfl : Tuple.sort i = σ := Equiv.ext fun k ↦
    hi (congrFun (Tuple.unique_monotone (Tuple.monotone_sort i) hσ.monotone) k)
  exact ofOrd_apply_of_injective U ℱ s i hi

/-- The projection commutes with the differentials. -/
theorem toOrd_cechD {p : ℕ} (t : Cochain U ℱ p) :
    toOrd U ℱ (p + 1) (cechD U ℱ p t) = ordD U ℱ p (toOrd U ℱ p t) := rfl

/-! ## The isomorphism of the ordered and the alternating complex -/

/-- The image of the comparison map consists of alternating cochains. -/
theorem isAlternating_ofOrd (p : ℕ) (s : OrdCochain U ℱ p) :
    IsAlternating U ℱ (ofOrd U ℱ p s) := by
  refine ⟨ofOrd_apply_of_not_injective U ℱ s, fun i a b hab ↦ ?_⟩
  by_cases hinj : Function.Injective i
  · have hσ : StrictMono (i ∘ Tuple.sort i) := strictMono_sort i hinj
    have hcomp : (i ∘ Equiv.swap a b) ∘ (Equiv.swap a b * Tuple.sort i) = i ∘ Tuple.sort i := by
      ext k
      simp
    have hσ' : StrictMono ((i ∘ Equiv.swap a b) ∘ ⇑(Equiv.swap a b * Tuple.sort i)) := hcomp ▸ hσ
    have h := restr_congr ℱ (fun j : OrdIndex (I := I) p ↦ inter U j.1) s
      (a := ⟨_, hσ'⟩) (b := ⟨_, hσ⟩) (Subtype.ext hcomp)
      (inter_comp_perm U (i ∘ Equiv.swap a b) (Equiv.swap a b * Tuple.sort i)).ge
      ((inter_comp_perm U i (Equiv.swap a b)).le.trans (inter_comp_perm U i (Tuple.sort i)).ge)
    rw [ofOrd_apply_of_strictMono U ℱ s _ _ hσ', h,
      ofOrd_apply_of_strictMono U ℱ s i _ hσ, map_zsmul, permIso_apply, restr_restr, map_mul,
      Equiv.Perm.sign_swap hab, Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul, neg_smul]
  · rw [ofOrd_apply_of_not_injective U ℱ s _ fun h ↦ hinj (h.of_comp_right (Equiv.surjective _)),
      ofOrd_apply_of_not_injective U ℱ s i hinj, map_zero, neg_zero]

/-- The projection is a left inverse of the comparison map. -/
theorem toOrd_ofOrd (p : ℕ) (s : OrdCochain U ℱ p) : toOrd U ℱ p (ofOrd U ℱ p s) = s := by
  funext i
  rw [toOrd_apply, ofOrd_apply_of_strictMono U ℱ s i.1 1 i.2, Equiv.Perm.sign_one, Units.val_one,
    one_smul]
  exact restr_self ℱ _ (s i)

omit [LinearOrder I] in
/-- A permutation `σ` of the tuple multiplies the value of an alternating cochain by `sgn σ`. -/
theorem isAlternating_apply_comp_perm {p : ℕ} (s : Cochain U ℱ p) (hs : IsAlternating U ℱ s)
    (i : Fin (p + 1) → I) (σ : Equiv.Perm (Fin (p + 1))) :
    s (i ∘ σ) = (Equiv.Perm.sign σ : ℤ) • permIso U ℱ i σ (s i) := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one =>
    rw [Equiv.Perm.sign_one, Units.val_one, one_smul]
    exact (permIso_one U ℱ i _).symm
  | mul_swap f a b hab ih =>
    have hsign : (Equiv.Perm.sign (f * Equiv.swap a b) : ℤ) = -(Equiv.Perm.sign f : ℤ) := by
      rw [map_mul, Equiv.Perm.sign_swap hab, Units.val_mul, Units.val_neg, Units.val_one,
        mul_neg_one]
    rw [hsign, neg_smul]
    refine (hs.2 (i ∘ f) a b hab).trans (congrArg Neg.neg ?_)
    rw [ih, map_zsmul]
    exact congrArg _ (permIso_comp U ℱ i f (Equiv.swap a b) (s i))

/-- On alternating cochains, the comparison map is a left inverse of the projection. -/
theorem ofOrd_toOrd_of_isAlternating (p : ℕ) (t : Cochain U ℱ p) (ht : IsAlternating U ℱ t) :
    ofOrd U ℱ p (toOrd U ℱ p t) = t := by
  funext i
  by_cases hi : Function.Injective i
  · rw [ofOrd_apply_of_strictMono U ℱ _ i _ (strictMono_sort i hi), toOrd_apply,
      isAlternating_apply_comp_perm U ℱ t ht i (Tuple.sort i), map_zsmul, smul_smul,
      Int.units_coe_mul_self, one_smul, permIso_apply, restr_restr, restr_self]
  · rw [ofOrd_apply_of_not_injective U ℱ (toOrd U ℱ p t) i hi, (ht.1 i hi).symm]

/-- In every degree, the comparison map is an isomorphism from the ordered cochains to the
alternating ones. -/
@[stacks 01FJ "the degreewise isomorphism"]
noncomputable def ordAddEquivAlternating (p : ℕ) :
    OrdCochain U ℱ p ≃+ alternatingSubgroup U ℱ p where
  toFun s := ⟨ofOrd U ℱ p s, isAlternating_ofOrd U ℱ p s⟩
  invFun t := toOrd U ℱ p t.1
  left_inv s := toOrd_ofOrd U ℱ p s
  right_inv t := Subtype.ext (ofOrd_toOrd_of_isAlternating U ℱ p t.1 t.2)
  map_add' s t := Subtype.ext (map_add (ofOrd U ℱ p) s t)

/-! ## The differentials -/

/-- Sign bookkeeping for omitting two positions in either order. -/
private theorem sign_succAbove_predAbove (n : ℕ) (k : Fin (n + 2)) (j : Fin (n + 1)) :
    ((-1 : ℤ) ^ (k : ℕ)) * ((-1 : ℤ) ^ (j : ℕ))
      = -(((-1 : ℤ) ^ ((k.succAbove j : Fin (n + 2)) : ℕ))
            * ((-1 : ℤ) ^ ((j.predAbove k : Fin (n + 1)) : ℕ))) := by
  rw [← pow_add, ← pow_add]
  rcases lt_or_ge j.castSucc k with h | h
  · rw [Fin.succAbove_of_castSucc_lt k j h, Fin.predAbove_of_castSucc_lt j k h,
      Fin.val_castSucc, Fin.val_pred]
    have hk : 0 < (k : ℕ) := by
      have h0 : j.castSucc.val < k.val := h
      lia
    have heq : (k : ℕ) + (j : ℕ) = ((j : ℕ) + ((k : ℕ) - 1)) + 1 := by lia
    rw [heq, pow_succ]; ring
  · rw [Fin.succAbove_of_le_castSucc k j h, Fin.predAbove_of_le_castSucc j k h,
      Fin.val_succ, Fin.coe_castPred]
    have heq : (j : ℕ) + 1 + (k : ℕ) = ((k : ℕ) + (j : ℕ)) + 1 := by lia
    rw [heq, pow_succ]; ring

/-- The double sum of a family invariant under `(k, j) ↦ (k.succAbove j, j.predAbove k)`,
weighted by the signs `(-1)^(k + j)`, vanishes: the involution pairs up opposite terms. -/
private theorem sum_sign_smul_eq_zero {G : Type*} [AddCommGroup G] {n : ℕ}
    (g : Fin (n + 3) → Fin (n + 2) → G)
    (h : ∀ k j, g (k.succAbove j) (j.predAbove k) = g k j) :
    ∑ k : Fin (n + 3), ∑ j : Fin (n + 2),
      (((-1 : ℤ) ^ (k : ℕ)) * ((-1 : ℤ) ^ (j : ℕ))) • g k j = 0 := by
  rw [Finset.sum_sigma' (Finset.univ : Finset (Fin (n + 3)))
    fun _ ↦ (Finset.univ : Finset (Fin (n + 2)))]
  apply Finset.sum_involution
    (g := fun (x : (_ : Fin (n + 3)) × Fin (n + 2)) _ ↦
      (⟨x.fst.succAbove x.snd, x.snd.predAbove x.fst⟩ : (_ : Fin (n + 3)) × Fin (n + 2)))
  · rintro ⟨k, j⟩ _
    rw [sign_succAbove_predAbove (n + 1) k j, neg_smul, h]
    abel
  · rintro ⟨k, j⟩ _ _ h
    exact Fin.succAbove_ne k j (congrArg Sigma.fst h)
  · exact fun _ _ ↦ Finset.mem_univ _
  · rintro ⟨k, j⟩ _
    refine Sigma.ext (Fin.succAbove_succAbove_predAbove k j) ?_
    rw [Fin.succAbove_succAbove_predAbove k j]
    exact heq_of_eq (Fin.predAbove_predAbove_succAbove k j)

omit [LinearOrder I] in
/-- The Čech complex is a complex: `d ∘ d = 0`. -/
theorem cechD_cechD (p : ℕ) (s : Cochain U ℱ p) :
    cechD U ℱ (p + 1) (cechD U ℱ p s) = 0 := by
  funext i
  simp only [cechD_apply, map_sum, Finset.smul_sum, map_zsmul, restr_restr, smul_smul]
  exact sum_sign_smul_eq_zero
    (fun k j ↦ restr ℱ ((inter_le_omit U i k).trans (inter_le_omit U (i ∘ k.succAbove) j))
      (s ((i ∘ k.succAbove) ∘ j.succAbove))) fun k j ↦ restr_congr ℱ (inter U) s
    (funext fun x ↦ congrArg i (Fin.succAbove_succAbove_succAbove_predAbove k j x)) _ _

/-- The ordered Čech complex is a complex: `d ∘ d = 0`. -/
theorem ordD_ordD (p : ℕ) (s : OrdCochain U ℱ p) :
    ordD U ℱ (p + 1) (ordD U ℱ p s) = 0 := by
  funext i
  simp only [ordD_apply, map_sum, Finset.smul_sum, map_zsmul, restr_restr, smul_smul]
  exact sum_sign_smul_eq_zero
    (fun k j ↦ restr ℱ ((inter_le_omit U i.1 k).trans (inter_le_omit U (i.1 ∘ k.succAbove) j))
      (s ⟨(i.1 ∘ k.succAbove) ∘ j.succAbove, strictMono_omit (strictMono_omit i.2 k) j⟩))
    fun k j ↦ restr_congr ℱ (fun i : OrdIndex (I := I) p ↦ inter U i.1) s
      (a := ⟨(i.1 ∘ (k.succAbove j).succAbove) ∘ (j.predAbove k).succAbove,
        strictMono_omit (strictMono_omit i.2 _) _⟩)
      (b := ⟨(i.1 ∘ k.succAbove) ∘ j.succAbove, strictMono_omit (strictMono_omit i.2 k) j⟩)
      (Subtype.ext (funext fun x ↦
        congrArg i.1 (Fin.succAbove_succAbove_succAbove_predAbove k j x))) _ _

/-- A permutation that fixes `0` permutes the other elements, with the same sign. -/
private theorem exists_perm_succ {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (h0 : σ 0 = 0) :
    ∃ θ : Equiv.Perm (Fin n), (∀ x, σ x.succ = (θ x).succ) ∧
      Equiv.Perm.sign θ = Equiv.Perm.sign σ := by
  have h : Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin σ).2) = σ := by
    rw [Equiv.symm_apply_eq]
    exact Prod.ext (h0.symm.trans (by simp [Equiv.Perm.decomposeFin])) rfl
  refine ⟨(Equiv.Perm.decomposeFin σ).2, fun x ↦ ?_, ?_⟩
  · conv_lhs => rw [← h, Equiv.Perm.decomposeFin_symm_apply_succ]
    simp
  · conv_rhs => rw [← h]
    simp

/-- A permutation `w` carries the `j`-th face to the `w j`-th face, up to a permutation `θ` of the
face with `sgn w · (-1)^j = (-1)^{w j} · sgn θ`. -/
lemma exists_perm_comp_succAbove {p : ℕ} (w : Equiv.Perm (Fin (p + 2))) (j : Fin (p + 2)) :
    ∃ θ : Equiv.Perm (Fin (p + 1)),
      w ∘ j.succAbove = (w j).succAbove ∘ θ ∧
      (Equiv.Perm.sign w : ℤ) * ((-1 : ℤ) ^ (j : ℕ))
        = ((-1 : ℤ) ^ ((w j : Fin (p + 2)) : ℕ)) * (Equiv.Perm.sign θ : ℤ) := by
  have h0 : (j.cycleRange)⁻¹ 0 = j := by
    rw [Equiv.Perm.inv_eq_iff_eq, Fin.cycleRange_self]
  have h1 (m : Fin (p + 1)) : (j.cycleRange)⁻¹ m.succ = j.succAbove m := by
    rw [Equiv.Perm.inv_eq_iff_eq, Fin.cycleRange_succAbove]
  obtain ⟨θ, hθ, hsign⟩ := exists_perm_succ ((w j).cycleRange * w * (j.cycleRange)⁻¹) (by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h0, Fin.cycleRange_self])
  refine ⟨θ, funext fun m ↦ (w j).cycleRange.injective ?_, ?_⟩
  · have h := hθ m
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1] at h
    exact h.trans (Fin.cycleRange_succAbove (w j) (θ m)).symm
  · have hsq : ((-1 : ℤ) ^ (w j : ℕ)) * ((-1 : ℤ) ^ (w j : ℕ)) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [hsign, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv,
      Fin.sign_cycleRange, Fin.sign_cycleRange]
    push_cast
    linear_combination (-((Equiv.Perm.sign w : ℤ) * (-1 : ℤ) ^ (j : ℕ))) * hsq

omit [LinearOrder I] in
/-- Exchanging two entries of the tuple exchanges the terms of the differential of an alternating
cochain, with the opposite sign. -/
private theorem sign_smul_restr_comp_swap {p : ℕ} {s : Cochain U ℱ p} (hs : IsAlternating U ℱ s)
    {i i' : Fin (p + 2) → I} {a b : Fin (p + 2)} (hab : a ≠ b) (hi : i' = i ∘ Equiv.swap a b)
    (j : Fin (p + 2)) {W : Opens X} (h : W ≤ inter U (i' ∘ j.succAbove))
    (h' : W ≤ inter U (i ∘ (Equiv.swap a b j).succAbove)) :
    ((-1 : ℤ) ^ (j : ℕ)) • restr ℱ h (s (i' ∘ j.succAbove)) =
      -(((-1 : ℤ) ^ (Equiv.swap a b j : ℕ)) •
        restr ℱ h' (s (i ∘ (Equiv.swap a b j).succAbove))) := by
  subst hi
  obtain ⟨θ, hθ, hsign⟩ := exists_perm_comp_succAbove (Equiv.swap a b) j
  have harg : (i ∘ Equiv.swap a b) ∘ j.succAbove = (i ∘ (Equiv.swap a b j).succAbove) ∘ θ :=
    congrArg (i ∘ ·) hθ
  have hscalar : ((-1 : ℤ) ^ (j : ℕ)) * (Equiv.Perm.sign θ : ℤ) =
      -((-1 : ℤ) ^ (Equiv.swap a b j : ℕ)) := by
    rw [Equiv.Perm.sign_swap hab, Units.val_neg, Units.val_one] at hsign
    linear_combination (-(Equiv.Perm.sign θ : ℤ)) * hsign -
      ((-1 : ℤ) ^ (Equiv.swap a b j : ℕ)) * Int.units_coe_mul_self (Equiv.Perm.sign θ)
  rw [restr_congr ℱ (inter U) s harg h (h.trans (congrArg (inter U) harg).le),
    isAlternating_apply_comp_perm U ℱ s hs _ θ, map_zsmul, smul_smul, hscalar, neg_smul,
    permIso_apply, restr_restr]

omit [LinearOrder I] in
/-- The differential of an alternating cochain vanishes on tuples with a repeated index. -/
private theorem cechD_apply_eq_zero {p : ℕ} {s : Cochain U ℱ p} (hs : IsAlternating U ℱ s)
    {i : Fin (p + 2) → I} {a b : Fin (p + 2)} (hi : i a = i b) (hab : a ≠ b) :
    cechD U ℱ p s i = 0 := by
  have hswap : i = i ∘ Equiv.swap a b := by
    rw [Equiv.comp_swap_eq_update, hi, Function.update_eq_self, ← hi, Function.update_eq_self]
  rw [cechD_apply]
  refine Finset.sum_involution (g := fun j _ ↦ Equiv.swap a b j) (fun j _ ↦ ?_) (fun j _ hj h ↦ ?_)
    (fun j _ ↦ Finset.mem_univ _) (fun j _ ↦ Equiv.swap_apply_self a b j)
  · rw [sign_smul_restr_comp_swap U ℱ hs hab hswap j _ (inter_le_omit U i _), neg_add_cancel]
  · have hja : a ≠ j := by
      rintro rfl
      exact hab.symm ((Equiv.swap_apply_left a b).symm.trans h)
    have hjb : b ≠ j := by
      rintro rfl
      exact hab ((Equiv.swap_apply_right a b).symm.trans h)
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hja
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hjb
    refine hj ?_
    rw [hs.1 _ fun hinj ↦ hab (congrArg j.succAbove (hinj hi)), map_zero, smul_zero]

omit [LinearOrder I] in
/-- The Čech differential maps alternating cochains to alternating cochains. -/
@[stacks 01FG "`d` maps `Č_alt^p` into `Č_alt^{p+1}`"]
theorem isAlternating_cechD (p : ℕ) (s : Cochain U ℱ p) (hs : IsAlternating U ℱ s) :
    IsAlternating U ℱ (cechD U ℱ p s) := by
  refine ⟨fun i hi ↦ ?_, fun i a b hab ↦ ?_⟩
  · obtain ⟨a, b, h, hab⟩ := Function.not_injective_iff.mp hi
    exact cechD_apply_eq_zero U ℱ hs h hab
  · simp only [cechD_apply, map_sum, map_zsmul, permIso_apply, restr_restr]
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (Equiv.sum_comp (Equiv.swap a b) _)
    exact sign_smul_restr_comp_swap U ℱ hs hab rfl j (inter_le_omit U _ j)
      ((inter_comp_perm U i (Equiv.swap a b)).le.trans (inter_le_omit U i _))

/-- The comparison map does not change the values at strictly increasing tuples. -/
theorem ofOrd_apply_ordIndex {p : ℕ} (s : OrdCochain U ℱ p) (j : OrdIndex (I := I) p) :
    ofOrd U ℱ p s j.1 = s j :=
  congrFun (toOrd_ofOrd U ℱ p s) j

/-- The comparison map commutes with the differentials. -/
@[stacks 01FJ "c is a morphism of complexes"]
theorem ofOrd_ordD (p : ℕ) (s : OrdCochain U ℱ p) :
    ofOrd U ℱ (p + 1) (ordD U ℱ p s) = cechD U ℱ p (ofOrd U ℱ p s) := by
  rw [← ofOrd_toOrd_of_isAlternating U ℱ (p + 1) _
    (isAlternating_cechD U ℱ p _ (isAlternating_ofOrd U ℱ p s))]
  refine congrArg (ofOrd U ℱ (p + 1)) (funext fun i ↦ ?_)
  rw [ordD_apply, toOrd_apply, cechD_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← ofOrd_apply_ordIndex U ℱ s ⟨i.1 ∘ j.succAbove, strictMono_omit i.2 j⟩]

end CechCochains
