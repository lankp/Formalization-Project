/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatRelations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness

/-!
# Relations between sections of a sheaf of modules

Let `F` be a sheaf of modules on a ringed site.

## Main definitions

* `DCAG.SheafOfModules.LocallyFactorsRelations`: finitely many relations between sections of `F`
  factor locally through a finite free module.
* `DCAG.SheafOfModules.HasLocalSingleRelationFactorizations`: every relation between sections of `F`
  factors locally.
* `DCAG.SheafOfModules.HasLocalFiniteRelationFactorizations`: every finite family of relations
  between sections of `F` factors locally.

## Main results

* `DCAG.SheafOfModules.hasLocalSingleRelationFactorizations_iff_finite`: the last two conditions are
  equivalent.

## References

* [Stacks Project, Tag 08FC](https://stacks.math.columbia.edu/tag/08FC)
-/

@[expose] public section

open CategoryTheory Opposite

universe w v u

namespace DCAG.SheafOfModules

section Algebra

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Applying a matrix of scalars to a vector of module elements, and then contracting with a
vector of scalars, can be done in either order, provided the scalars commute. -/
lemma sum_sum_mul_smul (hc : ∀ x y : R, x * y = y * x) {l n : ℕ}
    (B : Fin l → Fin n → R) (a : Fin n → R) (t : Fin l → M) :
    ∑ k : Fin l, (∑ i : Fin n, B k i * a i) • t k
      = ∑ i : Fin n, a i • ∑ k : Fin l, B k i • t k := by
  simp only [Finset.sum_smul, Finset.smul_sum, smul_smul, hc _ (a _)]
  exact Finset.sum_comm

/-- Composing two matrices of scalars before acting on a vector of module elements agrees with
acting with them one after the other. -/
lemma smul_sum_smul_eq {l p : ℕ} (r : Fin l → R) (e : Fin p → Fin l → R) (v : Fin p → M) :
    ∑ k : Fin l, r k • ∑ a : Fin p, e a k • v a
      = ∑ a : Fin p, (∑ k : Fin l, r k * e a k) • v a := by
  simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- Contracting a composite of two matrices of scalars with a vector of scalars can be done in
either order, provided the scalars commute. -/
lemma sum_sum_mul_mul (hc : ∀ x y : R, x * y = y * x) {l n : ℕ}
    (b : Fin l → Fin n → R) (e : Fin l → R) (c : Fin n → R) :
    ∑ i : Fin n, (∑ k : Fin l, b k i * e k) * c i
      = ∑ k : Fin l, e k * ∑ i : Fin n, b k i * c i := by
  simpa [Finset.sum_mul, Finset.mul_sum, mul_assoc, hc _ (e _)] using
    (Finset.sum_comm : _ = ∑ k, ∑ i, e k * (b k i * c i))

end Algebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The relations between the sections `s : Fin n → F(U)` with coefficient matrix `A : Fin n → Fin m
→ O(U)` factor locally: on a covering sieve of `U`, the sections `s` are combinations of other
sections of `F` with a coefficient matrix that annihilates `A`. -/
abbrev LocallyFactorsRelations (O : Sheaf J CommRingCat.{w})
    (F : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O)) (U : C) (m n : ℕ)
    (A : Fin n → Fin m → (commRingSheafToRingSheaf O).obj.obj (op U))
    (s : Fin n → F.val.obj (op U)) : Prop :=
  ∃ S : Sieve U, (S ∈ J U) ∧
    (∀ {V : C} (f : V ⟶ U), S f →
      ∃ (l : ℕ) (t : Fin l → F.val.obj (op V))
        (B : Fin l → Fin n → (commRingSheafToRingSheaf O).obj.obj (op V)),
        (∀ i : Fin n, (F.val.map f.op).hom (s i) =
          ∑ k : Fin l, B k i • t k) ∧
        (∀ k : Fin l, ∀ j : Fin m,
          ∑ i : Fin n, B k i * ((commRingSheafToRingSheaf O).obj.map f.op).hom (A i j) = 0))

/-- Every *single* relation `∑ i, a i • s i = 0` among sections of `F` over an object `U` admits a
local finite-free factorisation of the sections annihilating that relation. -/
abbrev HasLocalSingleRelationFactorizations (O : Sheaf J CommRingCat.{w})
    (F : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O)) : Prop :=
  ∀ (U : C) (n : ℕ) (a : Fin n → (commRingSheafToRingSheaf O).obj.obj (op U))
    (s : Fin n → F.val.obj (op U)),
    (∑ i : Fin n, a i • s i = 0) →
      LocallyFactorsRelations O F U 1 n (fun i _ => a i) s

/-- Every *finite matrix* of relations among sections of `F` over an object `U` admits a local
finite-free factorisation of the sections annihilating all of those relations simultaneously. -/
abbrev HasLocalFiniteRelationFactorizations (O : Sheaf J CommRingCat.{w})
    (F : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O)) : Prop :=
  ∀ (U : C) (m n : ℕ) (A : Fin n → Fin m → (commRingSheafToRingSheaf O).obj.obj (op U))
    (s : Fin n → F.val.obj (op U)),
    (∀ j : Fin m, ∑ i : Fin n, A i j • s i = 0) →
      LocallyFactorsRelations O F U m n A s

variable {O : Sheaf J CommRingCat.{w}} {F : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O)}

/-- The sections of `DCAG.commRingSheafToRingSheaf O` commute: forgetting commutativity to pass
from `CommRingCat` to `RingCat` does not change the underlying ring. -/
lemma ringSheaf_mul_comm (O : Sheaf J CommRingCat.{w}) {X : Cᵒᵖ}
    (a b : (commRingSheafToRingSheaf O).obj.obj X) : a * b = b * a :=
  let : CommRing ((commRingSheafToRingSheaf O).obj.obj X) :=
    inferInstanceAs (CommRing (O.obj.obj X))
  mul_comm a b

/-- Restricting a section of `DCAG.commRingSheafToRingSheaf O` along a composite is restricting
twice. -/
lemma ringSheaf_map_comp_apply (O : Sheaf J CommRingCat.{w}) {X Y Z : Cᵒᵖ} (i : X ⟶ Y) (j : Y ⟶ Z)
    (x : (commRingSheafToRingSheaf O).obj.obj X) :
    ((commRingSheafToRingSheaf O).obj.map (i ≫ j)).hom x =
      ((commRingSheafToRingSheaf O).obj.map j).hom
        (((commRingSheafToRingSheaf O).obj.map i).hom x) := by
  simp

/-- Restriction along `f : V ⟶ U` of a relation `∑ i, a i • s i = 0` is the corresponding relation
between the restricted sections. -/
lemma sum_smul_restrict_eq_zero {U V : C} (f : V ⟶ U) {n : ℕ}
    (a : Fin n → (commRingSheafToRingSheaf O).obj.obj (op U)) (s : Fin n → F.val.obj (op U))
    (h : ∑ i : Fin n, a i • s i = 0) :
    ∑ i : Fin n, ((commRingSheafToRingSheaf O).obj.map f.op).hom (a i) •
      (F.val.map f.op).hom (s i) = 0 := by
  have h₂ := congrArg (F.val.map f.op).hom h
  rw [map_sum] at h₂
  simp only [PresheafOfModules.map_smul] at h₂
  simpa using h₂

/-- The identity factorisation: the restrictions of `s` to `V` are expressed by the identity
matrix in terms of themselves. -/
lemma restrict_eq_sum_single_smul {U V : C} (f : V ⟶ U) {n : ℕ}
    (s : Fin n → F.val.obj (op U)) (i : Fin n) :
    (F.val.map f.op).hom (s i) =
      ∑ k : Fin n, (if k = i then (1 : (commRingSheafToRingSheaf O).obj.obj (op V)) else 0) •
        (F.val.map f.op).hom (s k) := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun b _ hb => by rw [ite_eq_right hb]; exact zero_smul _ _),
    show (if i = i then (1 : (commRingSheafToRingSheaf O).obj.obj (op V)) else 0) = 1 by simp]
  exact (one_smul _ _).symm

/-- Every family of sections factors for the empty matrix of relations. -/
private lemma locallyFactorsRelations_zero {U : C} {n : ℕ}
    (A : Fin n → Fin 0 → (commRingSheafToRingSheaf O).obj.obj (op U))
    (s : Fin n → F.val.obj (op U)) : LocallyFactorsRelations O F U 0 n A s :=
  ⟨⊤, J.top_mem U, fun f _ =>
    ⟨n, fun i => (F.val.map f.op).hom (s i), fun k i => if k = i then 1 else 0,
      fun i => restrict_eq_sum_single_smul f s i, fun _ j => j.elim0⟩⟩

/-- If `s = B t` over `V` and `t = E v` over `W`, then `s = (B E) v` over `W`. -/
private lemma restrict_eq_sum_of_restrict_eq_sum {U V W : C} (f : V ⟶ U) (g : W ⟶ V) {n l p : ℕ}
    {s : Fin n → F.val.obj (op U)} {t : Fin l → F.val.obj (op V)} {v : Fin p → F.val.obj (op W)}
    {B : Fin l → Fin n → (commRingSheafToRingSheaf O).obj.obj (op V)}
    {E : Fin p → Fin l → (commRingSheafToRingSheaf O).obj.obj (op W)}
    (hB : ∀ i, (F.val.map f.op).hom (s i) = ∑ k, B k i • t k)
    (hE : ∀ k, (F.val.map g.op).hom (t k) = ∑ a, E a k • v a) (i : Fin n) :
    (F.val.map (g ≫ f).op).hom (s i) =
      ∑ a, (∑ k, ((commRingSheafToRingSheaf O).obj.map g.op).hom (B k i) * E a k) • v a := by
  have step : (F.val.map (g ≫ f).op).hom (s i) =
      (F.val.map g.op).hom ((F.val.map f.op).hom (s i)) := by
    rw [op_comp, PresheafOfModules.map_comp_apply]
  refine step.trans (Eq.trans ?_ (smul_sum_smul_eq
    (fun k => ((commRingSheafToRingSheaf O).obj.map g.op).hom (B k i)) E v))
  rw [hB i, map_sum]
  exact Finset.sum_congr rfl fun k _ => (PresheafOfModules.map_smul _ _ _ _).trans
    (congrArg (((commRingSheafToRingSheaf O).obj.map g.op).hom (B k i) • ·) (hE k))

/-- The matrix product `(E B) A`, with the entries restricted, is `E (B A)`. -/
private lemma sum_sum_restrict_mul_mul (O : Sheaf J CommRingCat.{w}) {U V W : C} (f : V ⟶ U)
    (g : W ⟶ V) {n l : ℕ} (B : Fin l → Fin n → (commRingSheafToRingSheaf O).obj.obj (op V))
    (e : Fin l → (commRingSheafToRingSheaf O).obj.obj (op W))
    (c : Fin n → (commRingSheafToRingSheaf O).obj.obj (op U)) :
    ∑ i, (∑ k, ((commRingSheafToRingSheaf O).obj.map g.op).hom (B k i) * e k) *
        ((commRingSheafToRingSheaf O).obj.map (g ≫ f).op).hom (c i) =
      ∑ k, e k * ((commRingSheafToRingSheaf O).obj.map g.op).hom
        (∑ i, B k i * ((commRingSheafToRingSheaf O).obj.map f.op).hom (c i)) := by
  rw [sum_sum_mul_mul (ringSheaf_mul_comm O)
    (fun k i => ((commRingSheafToRingSheaf O).obj.map g.op).hom (B k i))]
  refine Finset.sum_congr rfl fun k _ => congrArg (e k * ·) ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, op_comp, ringSheaf_map_comp_apply]

/-- If `s = B t` over `V`, then a relation `∑ i, a i • s i = 0` gives the relation with coefficients
`B a` between the `t k`. -/
private lemma sum_sum_mul_restrict_smul_eq_zero {U V : C} (f : V ⟶ U) {n l : ℕ}
    {s : Fin n → F.val.obj (op U)} {t : Fin l → F.val.obj (op V)}
    {B : Fin l → Fin n → (commRingSheafToRingSheaf O).obj.obj (op V)}
    (hB : ∀ i, (F.val.map f.op).hom (s i) = ∑ k, B k i • t k)
    (a : Fin n → (commRingSheafToRingSheaf O).obj.obj (op U)) (h : ∑ i, a i • s i = 0) :
    ∑ k, (∑ i, B k i * ((commRingSheafToRingSheaf O).obj.map f.op).hom (a i)) • t k = 0 := by
  rw [sum_sum_mul_smul (ringSheaf_mul_comm O)]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_smul_restrict_eq_zero f a s h)
  exact congrArg (((commRingSheafToRingSheaf O).obj.map f.op).hom (a i) • ·) (hB i).symm

/-- The single-relation criterion implies the finite-matrix criterion: if every single relation
among sections of `F` factors locally, then so does every finite matrix of `m` relations. -/
theorem LocallyFactorsRelations.of_hasLocalSingleRelationFactorizations
    (h : HasLocalSingleRelationFactorizations O F) (m : ℕ) :
    ∀ (U : C) (n : ℕ) (A : Fin n → Fin m → (commRingSheafToRingSheaf O).obj.obj (op U))
      (s : Fin n → F.val.obj (op U)), (∀ j : Fin m, ∑ i : Fin n, A i j • s i = 0) →
      LocallyFactorsRelations O F U m n A s := by
  induction m with
  | zero => exact fun U n A s _ => locallyFactorsRelations_zero A s
  | succ m ih =>
    intro U n A s hA
    obtain ⟨S, hS, hfac⟩ := h U n (fun i => A i (Fin.last m)) s (hA (Fin.last m))
    choose l t B hB₁ hB₂ using fun (V : C) (f : V ⟶ U) (hf : S f) => hfac f hf
    choose T hT hTfac using fun (V : C) (f : V ⟶ U) (hf : S f) =>
      ih V (l V f hf) (fun k j => ∑ i, B V f hf k i *
        ((commRingSheafToRingSheaf O).obj.map f.op).hom (A i j.castSucc)) (t V f hf)
        fun j => sum_sum_mul_restrict_smul_eq_zero f (hB₁ V f hf) _ (hA j.castSucc)
    refine ⟨Sieve.bind S fun _ _ hf => T _ _ hf, J.bind_covering hS fun V f hf => hT V f hf, ?_⟩
    rintro W _ ⟨V, g, f, hf, hg, rfl⟩
    obtain ⟨p, v, E, hv₁, hv₂⟩ := hTfac V f hf g hg
    refine ⟨p, v, _, restrict_eq_sum_of_restrict_eq_sum f g (hB₁ V f hf) hv₁, fun a j => ?_⟩
    rw [sum_sum_restrict_mul_mul]
    induction j using Fin.lastCases with
    | last => exact Finset.sum_eq_zero fun k _ => by rw [hB₂ V f hf k 0, map_zero, mul_zero]
    | cast j => exact hv₂ a j

/-- For a sheaf of modules on a ringed site, the single-relation and the finite-matrix forms of
the local equational criterion for flatness are equivalent. -/
@[stacks 08FC "parts (2) and (3)"]
theorem hasLocalSingleRelationFactorizations_iff_finite
    (O : Sheaf J CommRingCat.{w}) (F : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O)) :
    HasLocalSingleRelationFactorizations O F ↔ HasLocalFiniteRelationFactorizations O F :=
  ⟨fun h U m n A s hA =>
    LocallyFactorsRelations.of_hasLocalSingleRelationFactorizations h m U n A s hA,
    fun h U n a s ha => h U 1 n (fun i _ => a i) s fun _ => ha⟩

end DCAG.SheafOfModules
