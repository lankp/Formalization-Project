/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechAcyclicity/FlasqueCechVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Topology.Sheaves.Flasque
public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.OnABasisDegreeOne
public import Preliminaries.Tags.StacksAttribute

/-!
# Čech acyclicity of flasque sheaves

A flasque sheaf of abelian groups on a topological space has vanishing Čech cohomology in
every positive degree, for every family of open subsets.

## Main definitions

* `shrink P Z` is the presheaf `W ↦ P(W ⊓ Z)`, so that the Čech complex of a family `U` with
  coefficients in `shrink P Z` is the Čech complex of `U` *relative to* the open `Z`;
  `RelCochain U P q Z` is a degree-`q` cochain of that complex, `rcomp` takes its components,
  `rmk` builds a cochain from prescribed components and `rd` is its differential.
* `part U A` is the union of the members of `U` indexed by a subset `A` of the index set, and
  `PartialPrimitive U F Z e` is a primitive of the relative cocycle `e` defined over the part
  of `Z` covered by such a subset.
* `Vanishing U F Cls q` says that relative cocycles of degree `q + 1` are coboundaries over
  every open in the class `Cls`, and `CocycleExt U F Cls q` says that relative cocycles of
  degree `q` extend from a smaller open of the class to a larger one.
* `Extends U F Cls` is the extension property of sections of `F` that the induction uses.

## Main results

* `isZero_cechComplex_homology_of_isFlasque` is Stacks Tag 09SZ: the positive-degree homology
  of the Čech complex of a flasque sheaf of abelian groups vanishes.
* `vanishing` is the same statement for the relative Čech complexes, in element form, from
  `Extends U F Cls` rather than from flasqueness, and `vanishing_of_cocycleExt`,
  `cocycleExt_zero` and `cocycleExt_succ` are the three steps of its proof;
  `vanishing_isFlasque` is its flasque instance, at the trivial class.
* `extends_of_isFlasque` says a flasque sheaf has the extension property for every class.
* `res_rcomp_of_rd_eq_zero` is the cocycle identity, the source of the local primitives.

## References

* [Stacks Project, Tag 09SZ](https://stacks.math.columbia.edu/tag/09SZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.CategoryTheory.CechComplex
open DCAG.Cohomology.Basis (res res_id res_res res_sub res_app res_add res_sum
  res_zsmul eq_of_res_eq
  exists_res_eq_of_compatible ofElt ofElt_apply ofElt_comp hom_sum_apply eq_of_ofElt)

universe u v

namespace DCAG.Cohomology.FlasqueCech

noncomputable section

variable {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X)

/-! ### Intersections of the members of a family -/

/-- The intersection selected by a tuple is contained in each of the members it selects. -/
theorem inter_le {m : ℕ} (x : Fin m → ι) (a : Fin m) : inter U x ≤ U (x a) :=
  leOfHom (interπ U x a)

/-- An open contained in every member selected by a tuple is contained in the intersection. -/
theorem le_inter {m : ℕ} {x : Fin m → ι} {W : Opens X} (h : ∀ a, W ≤ U (x a)) :
    W ≤ inter U x := by
  rw [inter_eq_iInf]
  exact le_iInf h

/-- Reindexing a tuple enlarges the intersection it selects. -/
theorem inter_le_inter {Y : Type*} [TopologicalSpace Y] {κ : Type*} (W : κ → Opens Y) {m m' : ℕ}
    (x : Fin m → κ) (h : Fin m' → Fin m) : inter W x ≤ inter W (x ∘ h) :=
  leOfHom (interMap W x h)

/-- The intersection selected by a nonempty tuple is contained in the union of the family. -/
theorem inter_le_iSup {m : ℕ} (x : Fin (m + 1) → ι) : inter U x ≤ ⨆ i, U i :=
  (inter_le U x 0).trans (le_iSup U (x 0))

/-- Prefixing an index to a tuple intersects the selected open with the corresponding member. -/
theorem inter_cons_le {m : ℕ} (i : ι) (y : Fin m → ι) :
    inter U (Fin.cons i y) ≤ inter U y ⊓ U i := by
  refine le_inf (le_inter U fun a ↦ ?_) ?_
  · simpa using inter_le U (Fin.cons i y) a.succ
  · simpa using inter_le U (Fin.cons i y) 0

/-- Prefixing an index to a tuple intersects the selected open with the corresponding member. -/
theorem le_inter_cons {m : ℕ} (i : ι) (y : Fin m → ι) :
    inter U y ⊓ U i ≤ inter U (Fin.cons i y) := by
  refine le_inter U fun a ↦ ?_
  induction a using Fin.cases with
  | zero => simp
  | succ b => simpa using inf_le_left.trans (inter_le U y b)

/-- Prefixing an index to a tuple and then deleting the prefixed entry gives the tuple back. -/
theorem cons_comp_zero_succAbove {m : ℕ} (i : ι) (x : Fin (m + 1) → ι) :
    (Fin.cons i x : Fin (m + 2) → ι) ∘ (0 : Fin (m + 2)).succAbove = x := by
  funext c
  simp

/-- Prefixing an index commutes with deleting an entry. -/
theorem cons_comp_succ_succAbove {m : ℕ} (i : ι) (x : Fin (m + 1) → ι) (a : Fin (m + 1)) :
    (Fin.cons i x : Fin (m + 2) → ι) ∘ (a.succ).succAbove = Fin.cons i (x ∘ a.succAbove) := by
  funext c
  induction c using Fin.cases with
  | zero => simp
  | succ b => simp

/-- The tuple of length one with value `i`. -/
def single (i : ι) : Fin 1 → ι := fun _ ↦ i

/-- The only entry of `single i` is `i`. -/
@[simp]
theorem single_apply (i : ι) (a : Fin 1) : single i a = i := rfl

/-- A tuple of length one is the constant tuple at its only entry. -/
theorem eq_single (x : Fin 1 → ι) : x = single (x 0) :=
  funext fun c ↦ by rw [Fin.eq_zero c]; rfl

/-- Prefixing an index to the empty tuple gives the constant tuple of length one. -/
theorem cons_comp_eq_single (i : ι) (x : Fin 1 → ι) :
    Fin.cons i (x ∘ (0 : Fin 1).succAbove) = single i :=
  funext fun c ↦ by rw [Fin.eq_zero c]; rfl

/-- Prefixing an index to a tuple and to one of its faces: the intersection selected by the
former is contained in the intersection selected by the latter. -/
theorem inter_cons_le_cons {m : ℕ} (i : ι) (x : Fin (m + 1) → ι) (a : Fin (m + 1)) :
    inter U (Fin.cons i x) ≤ inter U (Fin.cons i (x ∘ a.succAbove)) := by
  rw [← cons_comp_succ_succAbove i x a]
  exact inter_le_inter U _ _

/-! ### The presheaf of sections over the intersection with a fixed open -/

variable (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v})

/-- The presheaf `W ↦ P(W ⊓ Z)`, the pushforward of the restriction of `P` to the open `Z`.
Its sections over `W` are the sections of `P` over `W ⊓ Z`. -/
@[reducible]
def shrink (Z : Opens X) : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v} where
  obj W := P.obj (op (W.unop ⊓ Z))
  map f := P.map (homOfLE (inf_le_inf_right Z (leOfHom f.unop))).op
  map_id _ := P.map_id _
  map_comp _ _ := by
    rw [← P.map_comp]
    exact congrArg P.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-! ### Relative Čech cochains -/

/-- The Čech cochain complex of the family `U` with coefficients in `shrink P Z`: its degree-`q`
term is the product, over the tuples `y`, of the sections of `P` over `inter U y ⊓ Z`. -/
abbrev relComplex (Z : Opens X) : CochainComplex AddCommGrpCat.{v} ℕ :=
  (cechComplexFunctor U).obj (shrink P Z)

/-- A degree-`q` Čech cochain of `P` for the family `U`, relative to the open `Z`. -/
abbrev RelCochain (q : ℕ) (Z : Opens X) : Type v := ToType ((relComplex U P Z).X q)

variable {U P}

/-- The component of a relative cochain at a tuple: a section of `P` over `inter U y ⊓ Z`. -/
def rcomp {q : ℕ} {Z : Opens X} (s : RelCochain U P q Z) (y : Fin (q + 1) → ι) :
    ToType (P.obj (op (inter U y ⊓ Z))) :=
  ConcreteCategory.hom (π U (shrink P Z) q y) s

/-- The relative cochain with prescribed components. -/
def rmk {q : ℕ} {Z : Opens X}
    (f : ∀ y : Fin (q + 1) → ι, ToType (P.obj (op (inter U y ⊓ Z)))) : RelCochain U P q Z :=
  ConcreteCategory.hom (lift U (shrink P Z) fun y ↦ ofElt (f y)) (ULift.up 1)

/-- The components of `rmk` are the prescribed sections. -/
@[simp]
theorem rcomp_rmk {q : ℕ} {Z : Opens X}
    (f : ∀ y : Fin (q + 1) → ι, ToType (P.obj (op (inter U y ⊓ Z)))) (y : Fin (q + 1) → ι) :
    rcomp (rmk f) y = f y := by
  rw [rcomp, rmk, ← ConcreteCategory.comp_apply, lift_comp_π, ofElt_apply]

/-- A relative cochain is determined by its components. -/
theorem rcochain_ext {q : ℕ} {Z : Opens X} (s t : RelCochain U P q Z)
    (h : ∀ y, rcomp s y = rcomp t y) : s = t :=
  eq_of_ofElt (hom_ext U (shrink P Z) fun y ↦ by
    rw [ofElt_comp, ofElt_comp]
    exact congrArg ofElt (h y))

/-- Taking components is additive. -/
@[simp]
theorem rcomp_add {q : ℕ} {Z : Opens X} (s t : RelCochain U P q Z) (y : Fin (q + 1) → ι) :
    rcomp (s + t) y = rcomp s y + rcomp t y := map_add _ _ _

/-- Taking components kills the zero cochain. -/
@[simp]
theorem rcomp_zero {q : ℕ} {Z : Opens X} (y : Fin (q + 1) → ι) :
    rcomp (0 : RelCochain U P q Z) y = 0 := map_zero _

/-- The relative Čech differential. -/
def rd {q : ℕ} {Z : Opens X} (s : RelCochain U P q Z) : RelCochain U P (q + 1) Z :=
  ConcreteCategory.hom ((relComplex U P Z).d q (q + 1)) s

/-- **The relative Čech differential, componentwise.** It is the alternating sum of the
restrictions along the face maps of the tuple. -/
theorem rcomp_rd {q : ℕ} {Z : Opens X} (s : RelCochain U P q Z) (x : Fin (q + 2) → ι) :
    rcomp (rd s) x = ∑ a : Fin (q + 2), (-1 : ℤ) ^ (a : ℕ) •
      res P (inf_le_inf_right Z (inter_le_inter U x a.succAbove)) (rcomp s (x ∘ a.succAbove)) := by
  rw [rd, rcomp, ← ConcreteCategory.comp_apply, d_comp_π, hom_sum_apply]
  exact Finset.sum_congr rfl fun a _ ↦ rfl

/-- The relative Čech differential is additive. -/
@[simp]
theorem rd_add {q : ℕ} {Z : Opens X} (s t : RelCochain U P q Z) : rd (s + t) = rd s + rd t :=
  map_add _ _ _

/-- The relative Čech differential squares to zero. -/
theorem rd_rd {q : ℕ} {Z : Opens X} (s : RelCochain U P q Z) : rd (rd s) = 0 := by
  rw [rd, rd, ← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]
  exact AddMonoidHom.zero_apply _

/-! ### The cocycle identity -/

/-- Components of a relative cochain at equal tuples, restricted to a common open, agree. -/
theorem res_rcomp_congr {q : ℕ} {Z W : Opens X} (s : RelCochain U P q Z)
    {y y' : Fin (q + 1) → ι} (hyy' : y = y') (hy : W ≤ inter U y ⊓ Z)
    (hy' : W ≤ inter U y' ⊓ Z) : res P hy (rcomp s y) = res P hy' (rcomp s y') := by
  subst hyy'
  rfl

/-- **The cocycle identity.** If `s` is a relative Čech cocycle of degree `q`, then over the
intersection selected by the tuple `x` with an index `i` prefixed, the component of `s` at `x`
is the alternating sum of its components at the tuples obtained by prefixing `i` to the faces
of `x`. -/
theorem res_rcomp_of_rd_eq_zero {q : ℕ} {Z : Opens X} {s : RelCochain U P q Z} (hs : rd s = 0)
    (i : ι) (x : Fin (q + 1) → ι) :
    res P (inf_le_inf_right Z ((inter_cons_le U i x).trans inf_le_left)) (rcomp s x) =
      ∑ a : Fin (q + 1), (-1 : ℤ) ^ (a : ℕ) • res P (inf_le_inf_right Z
        (inter_cons_le_cons U i x a)) (rcomp s (Fin.cons i (x ∘ a.succAbove))) := by
  have h0 : rcomp (rd s) (Fin.cons i x) = 0 := by rw [hs, rcomp_zero]
  rw [rcomp_rd, Fin.sum_univ_succ] at h0
  have c1 : (-1 : ℤ) ^ (((0 : Fin (q + 2))) : ℕ) • res P
      (inf_le_inf_right Z (inter_le_inter U (Fin.cons i x) (0 : Fin (q + 2)).succAbove))
      (rcomp s ((Fin.cons i x) ∘ (0 : Fin (q + 2)).succAbove)) =
      res P (inf_le_inf_right Z ((inter_cons_le U i x).trans inf_le_left)) (rcomp s x) := by
    rw [res_rcomp_congr s (cons_comp_zero_succAbove i x) _
      (inf_le_inf_right Z ((inter_cons_le U i x).trans inf_le_left))]
    simp
  have c2 : ∀ a : Fin (q + 1), (-1 : ℤ) ^ ((a.succ : Fin (q + 2)) : ℕ) • res P
      (inf_le_inf_right Z (inter_le_inter U (Fin.cons i x) (a.succ).succAbove))
      (rcomp s ((Fin.cons i x) ∘ (a.succ).succAbove)) =
      -((-1 : ℤ) ^ (a : ℕ) • res P (inf_le_inf_right Z (inter_cons_le_cons U i x a))
        (rcomp s (Fin.cons i (x ∘ a.succAbove)))) := by
    intro a
    rw [res_rcomp_congr s (cons_comp_succ_succAbove i x a) _
      (inf_le_inf_right Z (inter_cons_le_cons U i x a)), Fin.val_succ, pow_succ]
    simp
  rw [c1, Finset.sum_congr rfl fun a _ ↦ c2 a, Finset.sum_neg_distrib] at h0
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h0)

/-! ### Flasque sheaves and the two inductive properties -/

variable (U) (F : TopCat.Sheaf AddCommGrpCat.{v} X)

/-- The sections of a flasque sheaf extend along any inclusion of opens. -/
theorem exists_res_eq [F.IsFlasque] {W W' : Opens X} (h : W' ≤ W)
    (s : ToType (F.obj.obj (op W'))) : ∃ t : ToType (F.obj.obj (op W)), res F.obj h t = s := by
  have hepi : Epi (F.obj.map (homOfLE h).op) := inferInstance
  exact (AddCommGrpCat.epi_iff_surjective (F.obj.map (homOfLE h).op)).1 hepi s

/-- `Extends U F Cls` asserts the two extension properties of sections of `F` that the induction
below consumes, for relative opens `Z` in the class `Cls`: a section over `inter U y ⊓ Z`, and a
section over `⨆ i, inter U (single i) ⊓ Z`, each extends along any inclusion of opens. -/
def Extends (Cls : Opens X → Prop) : Prop :=
  (∀ (Z Z' : Opens X), Cls Z → Cls Z' → ∀ {m : ℕ} (y : Fin (m + 1) → ι)
      (h : inter U y ⊓ Z' ≤ inter U y ⊓ Z) (s : ToType (F.obj.obj (op (inter U y ⊓ Z')))),
      ∃ t : ToType (F.obj.obj (op (inter U y ⊓ Z))), res F.obj h t = s) ∧
    ∀ (Z Z' : Opens X), Cls Z → Cls Z' →
      ∀ (h : (⨆ i, inter U (single i) ⊓ Z') ≤ (⨆ i, U i) ⊓ Z)
      (s : ToType (F.obj.obj (op (⨆ i, inter U (single i) ⊓ Z')))),
      ∃ t : ToType (F.obj.obj (op ((⨆ i, U i) ⊓ Z))), res F.obj h t = s

/-- A flasque sheaf has both extension properties, for every class of relative opens. -/
theorem extends_of_isFlasque [F.IsFlasque] (Cls : Opens X → Prop) : Extends U F Cls := by
  constructor
  · intro _ _ _ _ _ _ h s
    exact exists_res_eq F h s
  · intro _ _ _ _ h s
    exact exists_res_eq F h s

/-- `Vanishing U F Cls q` asserts that, over every open subset in the class `Cls`, every relative
Čech cocycle of degree `q + 1` for the family `U` with coefficients in `F` is a relative
coboundary. -/
def Vanishing (Cls : Opens X → Prop) (q : ℕ) : Prop :=
  ∀ (Z : Opens X), Cls Z → ∀ (e : RelCochain U F.obj (q + 1) Z), rd e = 0 →
    ∃ b : RelCochain U F.obj q Z, rd b = e

/-- `CocycleExt U F Cls q` asserts that every relative Čech cocycle of degree `q` over an open
subset `Z'` in the class `Cls` is the restriction of a relative Čech cocycle of degree `q` over
any larger open subset `Z` in the class. -/
def CocycleExt (Cls : Opens X → Prop) (q : ℕ) : Prop :=
  ∀ (Z Z' : Opens X), Cls Z → Cls Z' → Z' ≤ Z → ∀ δ : RelCochain U F.obj q Z', rd δ = 0 →
    ∃ f : RelCochain U F.obj q Z, rd f = 0 ∧
      ∀ (y : Fin (q + 1) → ι) (hy : inter U y ⊓ Z' ≤ inter U y ⊓ Z),
        res F.obj hy (rcomp f y) = rcomp δ y

/-- **The inductive step for cocycle extension.** If relative Čech cocycles of degree `q + 1`
are coboundaries over every open, then they extend from a smaller open to a larger one. -/
theorem cocycleExt_succ {Cls : Opens X → Prop} (hE : Extends U F Cls) {q : ℕ}
    (h : Vanishing U F Cls q) : CocycleExt U F Cls (q + 1) := by
  intro Z Z' hZcls hZ'cls hZ δ hδ
  obtain ⟨ρ, hρ⟩ := h Z' hZ'cls δ hδ
  choose ρ' hρ' using fun y : Fin (q + 1) → ι ↦
    hE.1 Z Z' hZcls hZ'cls y (inf_le_inf_left (inter U y) hZ) (rcomp ρ y)
  refine ⟨rd (rmk ρ'), rd_rd _, fun y hy ↦ ?_⟩
  have hδy : rcomp δ y = rcomp (rd ρ) y := by rw [hρ]
  rw [hδy, rcomp_rd, rcomp_rd, res_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [res_zsmul, rcomp_rmk, res_res, ← hρ' (y ∘ a.succAbove), res_res]

/-- The components of a relative cocycle of degree `0` agree on common opens. -/
private theorem res_rcomp_single_eq {Z : Opens X} {δ : RelCochain U F.obj 0 Z} (hδ : rd δ = 0)
    {j k : ι} {Y : Opens X} (h₁ : Y ≤ inter U (single j) ⊓ Z) (h₂ : Y ≤ inter U (single k) ⊓ Z) :
    res F.obj h₁ (rcomp δ (single j)) = res F.obj h₂ (rcomp δ (single k)) := by
  have hY : Y ≤ inter U (Fin.cons k (single j)) ⊓ Z :=
    le_inf ((le_inf (h₁.trans inf_le_left) ((h₂.trans inf_le_left).trans
      (inter_le U (single k) 0))).trans (le_inter_cons U k (single j))) (h₁.trans inf_le_right)
  have h := congrArg (res F.obj hY) (res_rcomp_of_rd_eq_zero hδ k (single j))
  rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_zsmul, res_res, res_res] at h
  exact h.trans (res_rcomp_congr δ (cons_comp_eq_single k (single j)) _ h₂)

/-- **The base case for cocycle extension.** Relative Čech cocycles of degree `0` extend from a
smaller open to a larger one. -/
theorem cocycleExt_zero {Cls : Opens X → Prop} (hE : Extends U F Cls) :
    CocycleExt U F Cls 0 := by
  intro Z Z' hZcls hZ'cls hZ δ hδ
  obtain ⟨σ, hσ⟩ := exists_res_eq_of_compatible F (fun i ↦ inter U (single i) ⊓ Z')
    (fun i ↦ le_iSup (fun i' ↦ inter U (single i') ⊓ Z') i) le_rfl
    (fun i ↦ rcomp δ (single i)) fun _ _ _ ↦ res_rcomp_single_eq U F hδ
  have hsuple : (⨆ i, (inter U (single i) ⊓ Z')) ≤ (⨆ i, U i) ⊓ Z := by
    refine iSup_le fun i ↦ le_inf ?_ (inf_le_right.trans hZ)
    exact (inf_le_left.trans (inter_le U (single i) 0)).trans (le_iSup U i)
  obtain ⟨σ', hσ'⟩ := hE.2 Z Z' hZcls hZ'cls hsuple σ
  refine ⟨rmk fun y ↦ res F.obj (inf_le_inf_right Z (inter_le_iSup U y)) σ', ?_, ?_⟩
  · refine rcochain_ext _ _ fun x ↦ ?_
    rw [rcomp_rd, rcomp_zero, Fin.sum_univ_two, rcomp_rmk, rcomp_rmk, res_res, res_res]
    simp
  · intro y hy
    have hy0' : inter U y ⊓ Z' ≤ inter U (single (y 0)) ⊓ Z' :=
      inf_le_inf_right Z' (le_of_eq (congrArg (inter U) (eq_single y)))
    have e1 : rcomp δ y = res F.obj hy0' (rcomp δ (single (y 0))) :=
      (res_id F.obj (rcomp δ y)).symm.trans (res_rcomp_congr δ (eq_single y) (le_refl _) hy0')
    rw [rcomp_rmk, res_res, e1, ← hσ (y 0), res_res, ← hσ', res_res]

/-! ### Tools for the main induction -/

/-- The coboundary of a relative cochain, restricted to an open contained in all the relevant
intersections: the alternating sum of the restrictions of the components. -/
theorem res_rcomp_rd {q : ℕ} {Z W : Opens X} (s : RelCochain U F.obj q Z)
    (x : Fin (q + 2) → ι) (hW : W ≤ inter U x ⊓ Z)
    (hWa : ∀ a : Fin (q + 2), W ≤ inter U (x ∘ a.succAbove) ⊓ Z) :
    res F.obj hW (rcomp (rd s) x) =
      ∑ a : Fin (q + 2), (-1 : ℤ) ^ (a : ℕ) • res F.obj (hWa a) (rcomp s (x ∘ a.succAbove)) := by
  rw [rcomp_rd, res_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [res_zsmul, res_res]

/-- The two-element family of opens with values `W₁` and `W₂`. -/
def pair (W₁ W₂ : Opens X) : Fin 2 → Opens X := Fin.cons W₁ fun _ ↦ W₂

/-- The first member of `pair W₁ W₂`. -/
@[simp]
theorem pair_zero (W₁ W₂ : Opens X) : pair W₁ W₂ 0 = W₁ := rfl

/-- The second member of `pair W₁ W₂`. -/
@[simp]
theorem pair_one (W₁ W₂ : Opens X) : pair W₁ W₂ 1 = W₂ := rfl

/-- The members of `pair W₁ W₂` are contained in any open containing both. -/
theorem pair_le {W W₁ W₂ : Opens X} (h₁ : W₁ ≤ W) (h₂ : W₂ ≤ W) (j : Fin 2) :
    pair W₁ W₂ j ≤ W := by
  induction j using Fin.cases with
  | zero => exact h₁
  | succ b => exact h₂

/-- An open contained in the union of two opens is contained in the union of `pair`. -/
theorem le_iSup_pair {W W₁ W₂ : Opens X} (hW : W ≤ W₁ ⊔ W₂) : W ≤ ⨆ j, pair W₁ W₂ j := by
  refine hW.trans (sup_le ?_ ?_)
  · exact le_iSup_of_le 0 (by rw [pair_zero])
  · exact le_iSup_of_le 1 (by rw [pair_one])

/-- **Separatedness for a cover by two opens.** -/
theorem eq_of_res_eq_pair {W W₁ W₂ : Opens X} (h₁ : W₁ ≤ W) (h₂ : W₂ ≤ W) (hW : W ≤ W₁ ⊔ W₂)
    (s t : ToType (F.obj.obj (op W))) (e₁ : res F.obj h₁ s = res F.obj h₁ t)
    (e₂ : res F.obj h₂ s = res F.obj h₂ t) : s = t := by
  refine eq_of_res_eq F (pair W₁ W₂) (pair_le h₁ h₂) (le_iSup_pair hW) s t fun j ↦ ?_
  induction j using Fin.cases with
  | zero => exact e₁
  | succ b => exact e₂

/-- **Gluing for a cover by two opens.** -/
theorem exists_res_eq_pair {W W₁ W₂ : Opens X} (h₁ : W₁ ≤ W) (h₂ : W₂ ≤ W) (hW : W ≤ W₁ ⊔ W₂)
    (s₁ : ToType (F.obj.obj (op W₁))) (s₂ : ToType (F.obj.obj (op W₂)))
    (hc : ∀ (Y : Opens X) (k₁ : Y ≤ W₁) (k₂ : Y ≤ W₂), res F.obj k₁ s₁ = res F.obj k₂ s₂) :
    ∃ t : ToType (F.obj.obj (op W)), res F.obj h₁ t = s₁ ∧ res F.obj h₂ t = s₂ := by
  obtain ⟨t, ht⟩ := exists_res_eq_of_compatible F (pair W₁ W₂) (pair_le h₁ h₂)
    (le_iSup_pair hW)
    (Fin.cases (motive := fun j ↦ ToType (F.obj.obj (op (pair W₁ W₂ j)))) s₁ fun _ ↦ s₂)
    (fun j k Y k₁ k₂ ↦ by
      induction j using Fin.cases with
      | zero =>
        induction k using Fin.cases with
        | zero => rfl
        | succ b => exact hc Y k₁ k₂
      | succ b =>
        induction k using Fin.cases with
        | zero => exact (hc Y k₂ k₁).symm
        | succ b' => rfl)
  exact ⟨t, ht 0, ht 1⟩

/-- The union of the members of the family indexed by a subset of the index set. -/
def part (A : Set ι) : Opens X := ⨆ i ∈ A, U i

/-- A member indexed by an element of the subset is contained in the union. -/
theorem le_part {A : Set ι} {i : ι} (hi : i ∈ A) : U i ≤ part U A :=
  le_iSup_of_le i (le_iSup_of_le hi (le_refl _))

/-- The union over a subset is monotone in the subset. -/
theorem part_mono {A A' : Set ι} (h : A ⊆ A') : part U A ≤ part U A' :=
  iSup₂_le fun _i hi ↦ le_part U (h hi)

/-- The union over the whole index set is the union of the family. -/
theorem part_univ : part U Set.univ = ⨆ i, U i := by
  simp [part]

/-- The union over a union of subsets is the union of the unions. -/
private theorem part_iUnion {κ : Type*} (A : κ → Set ι) : part U (⋃ k, A k) = ⨆ k, part U (A k) :=
  iSup_iUnion _ _

/-- The union over a subset with one more element. -/
theorem part_insert (A : Set ι) (α : ι) : part U (insert α A) = U α ⊔ part U A :=
  show (⨆ i ∈ insert α A, U i) = U α ⊔ ⨆ i ∈ A, U i from iSup_insert

/-- Enlarging the subset enlarges the relative open cut out by the part of the family. -/
private theorem inter_inf_part_le {A A' : Set ι} (h : A ⊆ A') {m : ℕ} (y : Fin m → ι)
    {Z : Opens X} : inter U y ⊓ (Z ⊓ part U A) ≤ inter U y ⊓ (Z ⊓ part U A') :=
  inf_le_inf_left _ (inf_le_inf_left _ (part_mono U h))

/-- If the components of a relative cochain `s` are restrictions of the components of `t`, then
the components of the coboundary of `s` are restrictions of those of the coboundary of `t`. -/
theorem res_rcomp_rd_of_res_eq {q : ℕ} {Z Z' : Opens X} (s : RelCochain U F.obj q Z')
    (t : RelCochain U F.obj q Z)
    (hle : ∀ {m : ℕ} (y : Fin (m + 1) → ι), inter U y ⊓ Z' ≤ inter U y ⊓ Z)
    (hres : ∀ y : Fin (q + 1) → ι, res F.obj (hle y) (rcomp t y) = rcomp s y)
    (x : Fin (q + 2) → ι) :
    res F.obj (hle x) (rcomp (rd t) x) = rcomp (rd s) x := by
  rw [res_rcomp_rd U F t x (hle x)
      fun a ↦ (hle x).trans (inf_le_inf_right Z (inter_le_inter U x a.succAbove)), rcomp_rd]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [← hres (x ∘ a.succAbove), res_res]

/-! ### Partial primitives -/

/-- A partial primitive of a relative Čech cocycle `e` of degree `q + 1`: a relative cochain of
degree `q`, living over the part of `Z` covered by a subset of the index set, whose coboundary
is the restriction of `e` there. -/
structure PartialPrimitive {q : ℕ} (Z : Opens X) (e : RelCochain U F.obj (q + 1) Z) where
  /-- The subset of the index set over which the partial primitive is defined. -/
  support : Set ι
  /-- The partial primitive itself. -/
  val : RelCochain U F.obj q (Z ⊓ part U support)
  /-- Its coboundary is the restriction of `e`. -/
  isPrimitive : ∀ (x : Fin (q + 2) → ι)
    (hx : inter U x ⊓ (Z ⊓ part U support) ≤ inter U x ⊓ Z),
    rcomp (rd val) x = res F.obj hx (rcomp e x)

/-- One partial primitive extends another: its support is larger, and its components restrict to
those of the other one. -/
def PartialPrimitive.Le {q : ℕ} {Z : Opens X} {e : RelCochain U F.obj (q + 1) Z}
    (d d' : PartialPrimitive U F Z e) : Prop :=
  d.support ⊆ d'.support ∧ ∀ (y : Fin (q + 1) → ι)
    (hy : inter U y ⊓ (Z ⊓ part U d.support) ≤ inter U y ⊓ (Z ⊓ part U d'.support)),
    res F.obj hy (rcomp d'.val y) = rcomp d.val y

/-- Extension of partial primitives is transitive. -/
theorem PartialPrimitive.le_trans {q : ℕ} {Z : Opens X} {e : RelCochain U F.obj (q + 1) Z}
    {a b d : PartialPrimitive U F Z e} (hab : PartialPrimitive.Le U F a b)
    (hbd : PartialPrimitive.Le U F b d) : PartialPrimitive.Le U F a d := by
  refine ⟨hab.1.trans hbd.1, fun y hy ↦ ?_⟩
  rw [← hab.2 y (inter_inf_part_le U hab.1 y), ← hbd.2 y (inter_inf_part_le U hbd.1 y), res_res]

/-- The components of two members of a chain of partial primitives agree on common opens. -/
private theorem PartialPrimitive.res_val_eq_of_isChain {q : ℕ} {Z : Opens X}
    {e : RelCochain U F.obj (q + 1) Z} {c : Set (PartialPrimitive U F Z e)}
    (hc : IsChain (fun d d' ↦ PartialPrimitive.Le U F d d') c) (d d' : c) (y : Fin (q + 1) → ι)
    {Y : Opens X} (h₁ : Y ≤ inter U y ⊓ (Z ⊓ part U d.1.support))
    (h₂ : Y ≤ inter U y ⊓ (Z ⊓ part U d'.1.support)) :
    res F.obj h₁ (rcomp d.1.val y) = res F.obj h₂ (rcomp d'.1.val y) := by
  rcases eq_or_ne d d' with rfl | hne
  · rfl
  · rcases hc d.2 d'.2 fun h ↦ hne (Subtype.ext h) with h | h <;>
      rw [← h.2 y (inter_inf_part_le U h.1 y), res_res]

/-- **Chains of partial primitives are bounded.** -/
theorem PartialPrimitive.exists_ub {q : ℕ} {Z : Opens X} {e : RelCochain U F.obj (q + 1) Z}
    (c : Set (PartialPrimitive U F Z e))
    (hc : IsChain (fun d d' : PartialPrimitive U F Z e ↦ PartialPrimitive.Le U F d d') c) :
    ∃ ub, ∀ a ∈ c, PartialPrimitive.Le U F a ub := by
  let A : Set ι := ⋃ d : c, d.1.support
  have hsub (d : c) : d.1.support ⊆ A := Set.subset_iUnion (fun d : c ↦ d.1.support) d
  have hle (d : c) {m : ℕ} (y : Fin (m + 1) → ι) :
      inter U y ⊓ (Z ⊓ part U d.1.support) ≤ inter U y ⊓ (Z ⊓ part U A) :=
    inter_inf_part_le U (hsub d) y
  have hcov {m : ℕ} (y : Fin (m + 1) → ι) :
      inter U y ⊓ (Z ⊓ part U A) ≤ ⨆ d : c, inter U y ⊓ (Z ⊓ part U d.1.support) := by
    rw [part_iUnion, inf_iSup_eq, inf_iSup_eq]
  choose val hval using fun y : Fin (q + 1) → ι ↦
    exists_res_eq_of_compatible F (fun d : c ↦ inter U y ⊓ (Z ⊓ part U d.1.support))
      (fun d ↦ hle d y) (hcov y) (fun d ↦ rcomp d.1.val y)
      fun d d' _ ↦ PartialPrimitive.res_val_eq_of_isChain U F hc d d' y
  refine ⟨⟨A, rmk val, fun x hx ↦ ?_⟩, fun a ha ↦ ⟨hsub ⟨a, ha⟩, fun y hy ↦ ?_⟩⟩
  · refine eq_of_res_eq F (fun d : c ↦ inter U x ⊓ (Z ⊓ part U d.1.support))
      (fun d ↦ hle d x) (hcov x) _ _ fun d ↦ ?_
    rw [res_rcomp_rd_of_res_eq U F d.1.val (rmk val) (hle d)
      (fun y ↦ by rw [rcomp_rmk]; exact hval y d) x,
      d.1.isPrimitive x (inf_le_inf_left _ inf_le_left), res_res]
  · rw [rcomp_rmk]
    exact hval y ⟨a, ha⟩

/-- A relative cocycle of degree `q + 1` has a primitive over each member of the family: its
components are those of the cocycle at the tuples with that index prefixed. -/
private theorem exists_rcomp_rd_eq {q : ℕ} {Z : Opens X} {e : RelCochain U F.obj (q + 1) Z}
    (he : rd e = 0) (α : ι) :
    ∃ c : RelCochain U F.obj q (Z ⊓ U α), ∀ x,
      rcomp (rd c) x = res F.obj (inf_le_inf_left _ inf_le_left) (rcomp e x) := by
  have hle {m : ℕ} (y : Fin m → ι) : inter U y ⊓ (Z ⊓ U α) ≤ inter U (Fin.cons α y) ⊓ Z :=
    le_inf ((inf_le_inf_left _ inf_le_right).trans (le_inter_cons U α y))
      (inf_le_right.trans inf_le_left)
  refine ⟨rmk fun y ↦ res F.obj (hle y) (rcomp e (Fin.cons α y)), fun x ↦ ?_⟩
  have h := congrArg (res F.obj (hle x)) (res_rcomp_of_rd_eq_zero he α x)
  rw [res_res, res_sum] at h
  rw [rcomp_rd, h]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [res_zsmul, res_res, rcomp_rmk, res_res]

/-- If the coboundaries of two relative cochains agree over a smaller open, then the difference of
the two cochains is a cocycle there. -/
private theorem exists_rd_eq_zero_of_res_eq {q : ℕ} {Z₁ Z₂ W : Opens X} (h₁ : W ≤ Z₁) (h₂ : W ≤ Z₂)
    (s₁ : RelCochain U F.obj q Z₁) (s₂ : RelCochain U F.obj q Z₂)
    (h : ∀ x, res F.obj (inf_le_inf_left _ h₁) (rcomp (rd s₁) x) =
      res F.obj (inf_le_inf_left _ h₂) (rcomp (rd s₂) x)) :
    ∃ δ : RelCochain U F.obj q W, rd δ = 0 ∧ ∀ y,
      rcomp δ y + res F.obj (inf_le_inf_left _ h₂) (rcomp s₂ y) =
        res F.obj (inf_le_inf_left _ h₁) (rcomp s₁ y) := by
  let r₁ : RelCochain U F.obj q W := rmk fun y ↦ res F.obj (inf_le_inf_left _ h₁) (rcomp s₁ y)
  let r₂ : RelCochain U F.obj q W := rmk fun y ↦ res F.obj (inf_le_inf_left _ h₂) (rcomp s₂ y)
  have hr : rd r₁ = rd r₂ := rcochain_ext _ _ fun x ↦ by
    rw [← res_rcomp_rd_of_res_eq U F r₁ s₁ (fun _ ↦ inf_le_inf_left _ h₁)
      (fun y ↦ (rcomp_rmk (fun y ↦ res F.obj (inf_le_inf_left _ h₁) (rcomp s₁ y)) y).symm) x, h x,
      res_rcomp_rd_of_res_eq U F r₂ s₂ (fun _ ↦ inf_le_inf_left _ h₂)
      (fun y ↦ (rcomp_rmk (fun y ↦ res F.obj (inf_le_inf_left _ h₂) (rcomp s₂ y)) y).symm) x]
  have hadd : r₁ - r₂ + r₂ = r₁ := sub_add_cancel _ _
  refine ⟨r₁ - r₂, ?_, fun y ↦ ?_⟩
  · have h := rd_add (r₁ - r₂) r₂
    rwa [hadd, hr, right_eq_add] at h
  · have h := rcomp_add (r₁ - r₂) r₂ y
    rw [hadd, rcomp_rmk, rcomp_rmk] at h
    exact h.symm

/-- A partial primitive extends to one more member of the family if a primitive over that member
agrees with it on the overlap. -/
private theorem PartialPrimitive.exists_le_insert {q : ℕ} {Z : Opens X}
    {e : RelCochain U F.obj (q + 1) Z} (d : PartialPrimitive U F Z e) (α : ι)
    (c : RelCochain U F.obj q (Z ⊓ U α))
    (hc : ∀ x, rcomp (rd c) x = res F.obj (inf_le_inf_left _ inf_le_left) (rcomp e x))
    (hdc : ∀ (y : Fin (q + 1) → ι) (Y : Opens X) (h₁ : Y ≤ inter U y ⊓ (Z ⊓ part U d.support))
      (h₂ : Y ≤ inter U y ⊓ (Z ⊓ U α)), res F.obj h₁ (rcomp d.val y) = res F.obj h₂ (rcomp c y)) :
    ∃ d' : PartialPrimitive U F Z e, PartialPrimitive.Le U F d d' ∧ α ∈ d'.support := by
  have h₁ {m : ℕ} (y : Fin (m + 1) → ι) : inter U y ⊓ (Z ⊓ part U d.support) ≤
      inter U y ⊓ (Z ⊓ part U (insert α d.support)) :=
    inter_inf_part_le U (Set.subset_insert _ _) y
  have h₂ {m : ℕ} (y : Fin (m + 1) → ι) : inter U y ⊓ (Z ⊓ U α) ≤
      inter U y ⊓ (Z ⊓ part U (insert α d.support)) :=
    inf_le_inf_left _ (inf_le_inf_left _ (le_part U (Set.mem_insert α d.support)))
  have hcov {m : ℕ} (y : Fin (m + 1) → ι) : inter U y ⊓ (Z ⊓ part U (insert α d.support)) ≤
      inter U y ⊓ (Z ⊓ part U d.support) ⊔ inter U y ⊓ (Z ⊓ U α) := by
    rw [part_insert, inf_sup_left, inf_sup_left, sup_comm]
  choose g hg₁ hg₂ using fun y ↦ exists_res_eq_pair F (h₁ y) (h₂ y) (hcov y) _ _ (hdc y)
  refine ⟨⟨insert α d.support, rmk g, fun x hx ↦ ?_⟩, ⟨Set.subset_insert _ _, fun y _ ↦ ?_⟩,
    Set.mem_insert _ _⟩
  · refine eq_of_res_eq_pair F (h₁ x) (h₂ x) (hcov x) _ _ ?_ ?_
    · rw [res_rcomp_rd_of_res_eq U F d.val (rmk g) h₁ (fun y ↦ by rw [rcomp_rmk, hg₁]) x,
        d.isPrimitive x (inf_le_inf_left _ inf_le_left), res_res]
    · rw [res_rcomp_rd_of_res_eq U F c (rmk g) h₂ (fun y ↦ by rw [rcomp_rmk, hg₂]) x, hc, res_res]
  · rw [rcomp_rmk, hg₁]

/-- If relative cocycles of degree `q` extend, then a partial primitive of a cocycle of degree
`q + 1` extends to every further member of the family. -/
private theorem PartialPrimitive.exists_le_mem {Cls : Opens X → Prop} {q : ℕ}
    (hext : CocycleExt U F Cls q) {Z : Opens X} {e : RelCochain U F.obj (q + 1) Z} (he : rd e = 0)
    (d : PartialPrimitive U F Z e) (α : ι) (hZ : Cls (Z ⊓ U α))
    (hd : Cls (Z ⊓ part U d.support ⊓ U α)) :
    ∃ d' : PartialPrimitive U F Z e, PartialPrimitive.Le U F d d' ∧ α ∈ d'.support := by
  obtain ⟨c, hc⟩ := exists_rcomp_rd_eq U F he α
  have hle : Z ⊓ part U d.support ⊓ U α ≤ Z ⊓ U α := inf_le_inf_right _ inf_le_left
  obtain ⟨δ, hδ, hδc⟩ := exists_rd_eq_zero_of_res_eq U F inf_le_left hle d.val c fun x ↦ by
    rw [d.isPrimitive x (inf_le_inf_left _ inf_le_left), hc, res_res, res_res]
  obtain ⟨f, hf, hfδ⟩ := hext _ _ hZ hd hle δ hδ
  refine d.exists_le_insert U F α (c + f) (fun x ↦ by rw [rd_add, hf, add_zero, hc])
    fun y Y k₁ k₂ ↦ ?_
  have hY : Y ≤ inter U y ⊓ (Z ⊓ part U d.support ⊓ U α) :=
    le_inf (k₁.trans inf_le_left)
      (le_inf (k₁.trans inf_le_right) ((k₂.trans inf_le_right).trans inf_le_right))
  have h := congrArg (res F.obj hY) (hδc y)
  rw [← hfδ y (inf_le_inf_left _ hle), ← res_add, res_res, res_res] at h
  exact h.symm.trans (congrArg _ ((add_comm _ _).trans (rcomp_add c f y).symm))

/-! ### The Zorn step -/

/-- **The Zorn step.** If relative Čech cocycles of degree `q` extend from a smaller open to a
larger one, then every relative Čech cocycle of degree `q + 1` is a coboundary over every open. -/
theorem vanishing_of_cocycleExt {Cls : Opens X → Prop}
    (hinf : ∀ {Z : Opens X}, Cls Z → ∀ α : ι, Cls (Z ⊓ U α))
    (hpart : ∀ {Z : Opens X}, Cls Z → ∀ A : Set ι, Cls (Z ⊓ part U A))
    {q : ℕ} (hext : CocycleExt U F Cls q) : Vanishing U F Cls q := by
  intro Z hZ e he
  obtain ⟨mx, hmx⟩ := exists_maximal_of_chains_bounded
    (r := fun d d' : PartialPrimitive U F Z e ↦ PartialPrimitive.Le U F d d')
    (PartialPrimitive.exists_ub U F) (PartialPrimitive.le_trans U F)
  have hfull (α : ι) : α ∈ mx.support := by
    obtain ⟨d, hd, hα⟩ := mx.exists_le_mem U F hext he α (hinf hZ α) (hinf (hpart hZ _) α)
    exact (hmx d hd).1 hα
  have hsupp : part U mx.support = ⨆ i, U i := by
    rw [Set.eq_univ_of_forall hfull]
    exact part_univ U
  have hb : ∀ {m : ℕ} (y : Fin (m + 1) → ι),
      inter U y ⊓ Z ≤ inter U y ⊓ (Z ⊓ part U mx.support) := by
    intro m y
    refine le_inf inf_le_left (le_inf inf_le_right ?_)
    rw [hsupp]
    exact inf_le_left.trans (inter_le_iSup U y)
  refine ⟨rmk fun y ↦ res F.obj (hb y) (rcomp mx.val y), rcochain_ext _ _ fun x ↦ ?_⟩
  rw [← res_rcomp_rd_of_res_eq U F (rmk fun y ↦ res F.obj (hb y) (rcomp mx.val y)) mx.val hb
      (fun y ↦ (rcomp_rmk (fun y ↦ res F.obj (hb y) (rcomp mx.val y)) y).symm) x,
    mx.isPrimitive x (inf_le_inf_left _ inf_le_left), res_res, res_id]

/-- **Vanishing of the relative Čech cohomology of a flasque sheaf in positive degrees.** -/
theorem vanishing {Cls : Opens X → Prop}
    (hinf : ∀ {Z : Opens X}, Cls Z → ∀ α : ι, Cls (Z ⊓ U α))
    (hpart : ∀ {Z : Opens X}, Cls Z → ∀ A : Set ι, Cls (Z ⊓ part U A))
    (hE : Extends U F Cls) (q : ℕ) : Vanishing U F Cls q := by
  induction q with
  | zero => exact vanishing_of_cocycleExt U F hinf hpart (cocycleExt_zero U F hE)
  | succ n ih => exact vanishing_of_cocycleExt U F hinf hpart (cocycleExt_succ U F hE ih)

/-- **Vanishing of the relative Čech cohomology of a flasque sheaf in positive degrees**, at the
trivial class of relative opens. -/
theorem vanishing_isFlasque [F.IsFlasque] (q : ℕ) : Vanishing U F (fun _ ↦ True) q :=
  vanishing U F (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (extends_of_isFlasque U F _) q

/-! ### The Čech complex of the sheaf itself -/

/-- Restricting to the whole space does nothing: `shrink P ⊤` is isomorphic to `P`. -/
def shrinkTopIso : shrink P ⊤ ≅ P :=
  NatIso.ofComponents (fun W ↦ P.mapIso (eqToIso (congrArg op (inf_top_eq (unop W)))))
    (fun f ↦ by
      dsimp [shrink]
      rw [← P.map_comp, ← P.map_comp]
      exact congrArg P.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

end

section

/-- **Stacks 09SZ.** A flasque sheaf has zero Čech cohomology in every positive degree. -/
@[stacks 09SZ]
public lemma isZero_cechComplex_homology_of_isFlasque
    {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{v} X)
    (V : Opens X) (U : ι → Opens X) (hU : V = ⨆ i, U i) [F.IsFlasque]
    (p : ℕ) (hp : 0 < p) :
    IsZero (((cechComplexFunctor U).obj F.obj).homology p) := by
  -- The covering hypothesis is not needed: the Čech complex of `U` is assembled from the
  -- intersections of the members of `U` alone, and the open `V` does not occur in it.
  have := hU
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp).symm⟩
  have key : IsZero ((relComplex U F.obj ⊤).homology (n + 1)) := by
    rw [← HomologicalComplex.exactAt_iff_isZero_homology,
      HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
      ShortComplex.ab_exact_iff]
    intro s hs
    obtain ⟨b, hb⟩ := vanishing_isFlasque U F n ⊤ trivial s hs
    exact ⟨b, hb⟩
  refine IsZero.of_iso key ?_
  exact (HomologicalComplex.homologyFunctor AddCommGrpCat.{v} (ComplexShape.up ℕ) (n + 1)).mapIso
    ((cechComplexFunctor U).mapIso (shrinkTopIso (P := F.obj)).symm)

end

end DCAG.Cohomology.FlasqueCech

end
