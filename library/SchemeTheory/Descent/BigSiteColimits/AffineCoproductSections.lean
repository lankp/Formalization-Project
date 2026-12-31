/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineCoproductSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Monoidal.Mon
public import SchemeTheory.Descent.BigSiteColimits.CoproductSections

/-!
# Sections of a coproduct of copies of the structure sheaf

Let `N` be the coproduct of copies of the structure sheaf `𝒪` indexed by `I`, in the sheaves of
modules on a ringed site.

## Main definitions

* `CategoryTheory.GrothendieckTopology.HasFiniteSubcovering`: every covering sieve of an object
  contains a finite covering.
* `SheafOfModules.tautGen`: the section of `N` of the unit of the `i`-th copy of `𝒪`.
* `SheafOfModules.tautSpanOn`: the span of the `tautGen` with index in a set.
* `SheafOfModules.localTautSpan`: the submodule of the sections that are locally in the span of the
  `tautGen`.
* `SheafOfModules.tautProj`: the projection to a summand.
* `SheafOfModules.sectionsEquivFinsupp`: over an object with finite subcoverings, the sections of
  `N` are the finitely supported families of sections of `𝒪`.

## Main results

* `SheafOfModules.exists_mem_tautSpan_of_isColimit_cofan`: every section of `N` is locally a linear
  combination of the `tautGen`.
* `SheafOfModules.injective_linearCombination_tautGen`: the `tautGen` are linearly independent.
* `SheafOfModules.tautSpanOn_univ_eq_top`: over an object with finite subcoverings they generate the
  sections.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 0D05](https://stacks.math.columbia.edu/tag/0D05)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w u v r t

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C]

/-- Every covering sieve of `V` contains a finite family that generates a covering sieve. -/
@[sga "4 VI 1.1", sga "6 II 2.1.1"]
def HasFiniteSubcovering (J : GrothendieckTopology C) (V : C) : Prop :=
  ∀ S : Sieve V, S ∈ J V → ∃ (n : ℕ) (W : Fin n → C) (g : ∀ i, W i ⟶ V),
    (∀ i, S (g i)) ∧ Sieve.ofArrows W g ∈ J V

end CategoryTheory.GrothendieckTopology

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}
  {I : Type w} {N : SheafOfModules.{max t r} R}
  (ι : ∀ _ : I, uliftForPresentation.{u, v, r, r, t} (unit R) ⟶ N)

/-- The image of the unit section under the `i`-th morphism from the structure sheaf to `N`. -/
noncomputable def tautGen (i : I) (X : Cᵒᵖ) : N.val.obj X :=
  (ι i).val.app X (uliftUnitGen.{u, v, r, t} R X)

/-- The `i`-th morphism from the structure sheaf to `N` sends `a` to `a • tautGen ι i X`. -/
lemma val_app_eq_smul (i : I) (X : Cᵒᵖ) (a : ULift.{t} (R.obj.obj X)) :
    (ι i).val.app X a = a.down • tautGen ι i X := by
  conv_lhs => rw [← ModuleCat.uliftSelfHom_eq (A := R.obj.obj X) ((ι i).val.app X)]
  rfl

/-- The sections `tautGen` are compatible with restriction. -/
lemma restrict_tautGen (i : I) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    N.val.restrictₛₗ f (tautGen ι i X) = tautGen ι i Y := by
  rw [tautGen, PresheafOfModules.restrictₛₗ_apply, ← PresheafOfModules.naturality_apply,
    uliftForPresentation_unit_val_map_uliftUnitGen.{u, v, r, t}]
  rfl

/-- The submodule of `N(X)` spanned by the `tautGen ι i X` for `i` in `s`. -/
noncomputable def tautSpanOn (s : Set I) (X : Cᵒᵖ) :
    _root_.Submodule (R.obj.obj X) (N.val.obj X) :=
  _root_.Submodule.span _ ((fun i ↦ tautGen ι i X) '' s)

/-- The section `tautGen ι i X` lies in `tautSpanOn ι s X` for `i` in `s`. -/
lemma tautGen_mem_tautSpanOn {s : Set I} {i : I} (hi : i ∈ s) (X : Cᵒᵖ) :
    tautGen ι i X ∈ tautSpanOn ι s X :=
  _root_.Submodule.subset_span ⟨i, hi, rfl⟩

/-- The submodule `tautSpanOn ι s X` is monotone in `s`. -/
lemma tautSpanOn_mono {s s' : Set I} (h : s ⊆ s') (X : Cᵒᵖ) :
    tautSpanOn ι s X ≤ tautSpanOn ι s' X :=
  _root_.Submodule.span_mono (Set.image_mono h)

/-- Restriction maps `tautSpanOn ι s X` to `tautSpanOn ι s Y`. -/
lemma restrict_mem_tautSpanOn (s : Set I) {X Y : Cᵒᵖ} (f : X ⟶ Y) {n : N.val.obj X}
    (hn : n ∈ tautSpanOn ι s X) : N.val.restrictₛₗ f n ∈ tautSpanOn ι s Y := by
  induction hn using _root_.Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [restrict_tautGen]
    exact tautGen_mem_tautSpanOn ι hi Y
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smulₛₗ]; exact _root_.Submodule.smul_mem _ _ hx

/-- The values of the `i`-th morphism lie in `tautSpanOn ι s X` for `i` in `s`. -/
lemma val_app_mem_tautSpanOn {s : Set I} {i : I} (hi : i ∈ s) (X : Cᵒᵖ)
    (a : (uliftForPresentation.{u, v, r, r, t} (unit R)).val.obj X) :
    (ι i).val.app X a ∈ tautSpanOn ι s X := by
  rw [val_app_eq_smul ι i X a]
  exact _root_.Submodule.smul_mem _ _ (tautGen_mem_tautSpanOn ι hi X)

/-- A section in the span of the `tautGen` is a finite linear combination of them. -/
private lemma exists_finsupp_sum_eq_of_mem_tautSpanOn_univ {X : Cᵒᵖ} {n : N.val.obj X}
    (hn : n ∈ tautSpanOn ι Set.univ X) :
    ∃ c : I →₀ R.obj.obj X, (c.sum fun i a ↦ a • tautGen ι i X) = n := by
  rw [tautSpanOn, Set.image_univ] at hn
  exact Finsupp.mem_span_range_iff_exists_finsupp.1 hn

/-- The sieve of the morphisms along which the restriction of `n` is a linear combination of the
`tautGen`. -/
def tautSieve {X : Cᵒᵖ} (n : N.val.obj X) : Sieve X.unop where
  arrows W g := N.val.restrictₛₗ g.op n ∈ tautSpanOn ι Set.univ (op W)
  downward_closed := @fun W W' g hg a ↦ by
    have key : N.val.restrictₛₗ (a ≫ g).op n =
        N.val.restrictₛₗ a.op (N.val.restrictₛₗ g.op n) := by
      simp only [PresheafOfModules.restrictₛₗ_apply, op_comp]
      exact N.val.map_comp_apply _ _ n
    rw [key]
    exact restrict_mem_tautSpanOn ι Set.univ a.op hg

/-- The sieve of a restriction of `n` is the pullback of the sieve of `n`. -/
lemma tautSieve_pullback_iff {X Y : Cᵒᵖ} (f : X ⟶ Y) (n : N.val.obj X) {W : C}
    (g : W ⟶ Y.unop) :
    (tautSieve ι (N.val.restrictₛₗ f n)).arrows g ↔
      ((tautSieve ι n).pullback f.unop).arrows g := by
  refine Iff.of_eq (congrArg (· ∈ tautSpanOn ι Set.univ (op W)) ?_)
  exact (N.val.map_comp_apply f g.op n).symm

/-- The submodule of the sections of `N` that are locally linear combinations of the `tautGen`. -/
noncomputable def localTautSpan : N.Submodule where
  obj X :=
    { carrier := {n | tautSieve ι n ∈ J X.unop}
      add_mem' := @fun n n' hn hn' ↦
        J.superset_covering (fun W g hg ↦ by
          change N.val.restrictₛₗ g.op (n + n') ∈ tautSpanOn ι Set.univ (op W)
          rw [map_add]
          exact add_mem hg.1 hg.2) (J.intersection_covering hn hn')
      zero_mem' :=
        J.superset_covering (fun W g _ ↦ by
          change N.val.restrictₛₗ g.op 0 ∈ tautSpanOn ι Set.univ (op W)
          rw [map_zero]
          exact zero_mem _) (J.top_mem _)
      smul_mem' := fun a n hn ↦
        J.superset_covering (fun W g hg ↦ by
          change N.val.restrictₛₗ g.op (a • n) ∈ tautSpanOn ι Set.univ (op W)
          rw [map_smulₛₗ]
          exact _root_.Submodule.smul_mem _ _ hg) hn }
  map {X Y} f := fun n hn ↦
    J.superset_covering (fun W g hg ↦ (tautSieve_pullback_iff ι f n g).2 hg)
      (J.pullback_stable f.unop hn)
  isSheaf := @fun X s hs ↦
    J.transitive hs _ @fun Y f hf ↦
      J.superset_covering (fun W g hg ↦ (tautSieve_pullback_iff ι f.op s g).1 hg) hf

/-- Linear combinations of the `tautGen` lie in `localTautSpan`. -/
lemma tautSpanOn_univ_le_localTautSpan (X : Cᵒᵖ) :
    tautSpanOn ι Set.univ X ≤ (localTautSpan ι).obj X := fun _ hn ↦
  J.superset_covering (fun _ g _ ↦ restrict_mem_tautSpanOn ι Set.univ g.op hn) (J.top_mem _)

/-- Every section of a coproduct of copies of the structure sheaf is locally a linear combination of
the `tautGen`. -/
theorem exists_mem_tautSpan_of_isColimit_cofan (hN : IsColimit (Cofan.mk N ι)) (V : C)
    (n : N.val.obj (op V)) :
    ∃ S : Sieve V, S ∈ J V ∧ ∀ ⦃W : C⦄ (g : W ⟶ V), S g →
      N.val.restrictₛₗ g.op n ∈ tautSpanOn ι Set.univ (op W) := by
  obtain ⟨k, hk⟩ : ∃ k : N ⟶ (localTautSpan ι).toSheafOfModules,
      k ≫ (localTautSpan ι).ι = 𝟙 N := by
    refine ⟨Cofan.IsColimit.desc hN fun i ↦ (localTautSpan ι).lift (ι i)
      (fun X a ↦ tautSpanOn_univ_le_localTautSpan ι X
        (val_app_mem_tautSpanOn ι (Set.mem_univ i) X a)),
      Cofan.IsColimit.hom_ext hN _ _ fun i ↦ ?_⟩
    rw [← Category.assoc, Cofan.IsColimit.fac hN _ i, Submodule.lift_ι]
    simp
  exact ⟨tautSieve ι n, (localTautSpan ι).mem_of_retraction k hk (op V) n, fun {_} _ hg ↦ hg⟩

section Projections

variable [DecidableEq I] (hN : IsColimit (Cofan.mk N ι))

/-- The projection of the coproduct to the `i`-th summand. -/
noncomputable def tautProj (i : I) : N ⟶ uliftForPresentation.{u, v, r, r, t} (unit R) :=
  Cofan.IsColimit.desc hN fun j ↦ if j = i then 𝟙 _ else 0

/-- The `i`-th projection on the `j`-th summand is the identity for `j = i` and zero otherwise. -/
lemma ι_tautProj (i j : I) : ι j ≫ tautProj ι hN i = if j = i then 𝟙 _ else 0 :=
  Cofan.IsColimit.fac hN _ j

/-- The `i`-th projection sends `tautGen ι j X` to the unit for `j = i` and to zero otherwise. -/
lemma tautProj_tautGen (i j : I) (X : Cᵒᵖ) :
    (tautProj ι hN i).val.app X (tautGen ι j X) =
      if j = i then uliftUnitGen.{u, v, r, t} R X else 0 := by
  by_cases hji : j = i
  · have h : ι j ≫ tautProj ι hN i = 𝟙 _ := (ι_tautProj ι hN i j).trans (ite_eq_left hji)
    rw [ite_eq_left hji]
    exact congrArg (fun φ : uliftForPresentation.{u, v, r, r, t} (unit R) ⟶
      uliftForPresentation.{u, v, r, r, t} (unit R) ↦
        φ.val.app X (uliftUnitGen.{u, v, r, t} R X)) h
  · have h : ι j ≫ tautProj ι hN i = 0 := (ι_tautProj ι hN i j).trans (ite_eq_right hji)
    rw [ite_eq_right hji]
    exact congrArg (fun φ : uliftForPresentation.{u, v, r, r, t} (unit R) ⟶
      uliftForPresentation.{u, v, r, r, t} (unit R) ↦
        φ.val.app X (uliftUnitGen.{u, v, r, t} R X)) h

/-- The linear map of `N(X)` that keeps the summands with index in the finite set `F`. -/
noncomputable def tautTrunc (F : Finset I) (X : Cᵒᵖ) :
    N.val.obj X →ₗ[R.obj.obj X] N.val.obj X :=
  ∑ i ∈ F, ((ι i).val.app X).hom ∘ₗ ((tautProj ι hN i).val.app X).hom

/-- The value of `tautTrunc` as a sum over `F`. -/
lemma tautTrunc_apply (F : Finset I) (X : Cᵒᵖ) (n : N.val.obj X) :
    tautTrunc ι hN F X n = ∑ i ∈ F, (ι i).val.app X ((tautProj ι hN i).val.app X n) := by
  simp [tautTrunc]

/-- The values of `tautTrunc` lie in the span of the `tautGen` with index in `F`. -/
lemma tautTrunc_mem (F : Finset I) (X : Cᵒᵖ) (n : N.val.obj X) :
    tautTrunc ι hN F X n ∈ tautSpanOn ι (F : Set I) X := by
  rw [tautTrunc_apply]
  exact sum_mem fun i hi ↦ val_app_mem_tautSpanOn ι hi X _

/-- The maps `tautTrunc` are compatible with restriction. -/
lemma tautTrunc_restrict (F : Finset I) {X Y : Cᵒᵖ} (f : X ⟶ Y) (n : N.val.obj X) :
    N.val.restrictₛₗ f (tautTrunc ι hN F X n) = tautTrunc ι hN F Y (N.val.restrictₛₗ f n) := by
  rw [tautTrunc_apply, tautTrunc_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PresheafOfModules.restrictₛₗ_apply]
  rw [← PresheafOfModules.naturality_apply (ι i).val f,
    ← PresheafOfModules.naturality_apply (tautProj ι hN i).val f]

/-- The map `tautTrunc` is the identity on the span of the `tautGen` with index in `F`. -/
lemma tautTrunc_eq_self {F : Finset I} {X : Cᵒᵖ} {n : N.val.obj X}
    (hn : n ∈ tautSpanOn ι (F : Set I) X) : tautTrunc ι hN F X n = n := by
  induction hn using _root_.Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have key : ∀ i ∈ F, (ι i).val.app X ((tautProj ι hN i).val.app X (tautGen ι j X)) =
        if j = i then tautGen ι i X else 0 := fun i _ ↦ by
      rw [tautProj_tautGen]
      by_cases hji : j = i
      · rw [ite_eq_left hji, ite_eq_left hji]; rfl
      · rw [ite_eq_right hji, ite_eq_right hji, map_zero]
    rw [tautTrunc_apply, Finset.sum_congr rfl key,
      Finset.sum_ite_eq F j fun i ↦ tautGen ι i X, ite_eq_left (Finset.mem_coe.1 hj)]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, hx]

/-- The `i`-th projection of a linear combination of the `tautGen` is its `i`-th coefficient. -/
lemma tautProj_linearCombination (X : Cᵒᵖ) (c : I →₀ R.obj.obj X) (i : I) :
    (tautProj ι hN i).val.app X
        (Finsupp.linearCombination (R.obj.obj X) (fun j ↦ tautGen ι j X) c) =
      c i • uliftUnitGen.{u, v, r, t} R X := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  have key : ∀ j ∈ c.support, (tautProj ι hN i).val.app X (c j • tautGen ι j X) =
      if j = i then c j • uliftUnitGen.{u, v, r, t} R X else 0 := fun j _ ↦ by
    rw [map_smul, tautProj_tautGen]
    by_cases hji : j = i
    · rw [ite_eq_left hji, ite_eq_left hji]
    · rw [ite_eq_right hji, ite_eq_right hji, smul_zero]
  rw [Finset.sum_congr rfl key,
    Finset.sum_ite_eq' c.support i fun j ↦ c j • uliftUnitGen.{u, v, r, t} R X]
  by_cases hi : i ∈ c.support
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi, Finsupp.notMem_support_iff.1 hi, zero_smul]

end Projections

/-- If the restrictions of `n` to a covering family lie in the span of the `tautGen ι i` with
`i ∈ F`, then `tautTrunc` fixes `n`. -/
private theorem tautTrunc_eq_self_of_ofArrows_mem [DecidableEq I] (hN : IsColimit (Cofan.mk N ι))
    {V : C} {κ : Type*} {W : κ → C} (g : ∀ j, W j ⟶ V) (hcov : Sieve.ofArrows W g ∈ J V)
    {F : Finset I} {n : N.val.obj (op V)}
    (hn : ∀ j, N.val.restrictₛₗ (g j).op n ∈ tautSpanOn ι (F : Set I) (op (W j))) :
    tautTrunc ι hN F (op V) n = n := by
  refine N.isSheaf.isSeparated V _ hcov _ _ ?_
  intro W' a ha
  rw [Sieve.mem_ofArrows_iff] at ha
  obtain ⟨j, b, rfl⟩ := ha
  have key : ∀ x : N.val.obj (op V), N.val.restrictₛₗ (b ≫ g j).op x =
      N.val.restrictₛₗ b.op (N.val.restrictₛₗ (g j).op x) := fun x ↦ by
    simp only [PresheafOfModules.restrictₛₗ_apply, op_comp]
    exact N.val.map_comp_apply _ _ x
  change N.val.restrictₛₗ (b ≫ g j).op (tautTrunc ι hN F (op V) n) =
    N.val.restrictₛₗ (b ≫ g j).op n
  rw [key, key, tautTrunc_restrict, tautTrunc_eq_self ι hN (hn j)]

/-- Over an object with finite subcoverings, the `tautGen` generate the sections of the
coproduct. -/
theorem tautSpanOn_univ_eq_top (hN : IsColimit (Cofan.mk N ι)) {V : C}
    (hV : J.HasFiniteSubcovering V) :
    tautSpanOn ι Set.univ (op V) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro n _
  obtain ⟨S, hS, hspan⟩ := exists_mem_tautSpan_of_isColimit_cofan ι hN V n
  obtain ⟨k, W, g, hgS, hcov⟩ := hV S hS
  have hw : ∀ j, ∃ c : I →₀ R.obj.obj (op (W j)),
      (c.sum fun i a ↦ a • tautGen ι i (op (W j))) = N.val.restrictₛₗ (g j).op n := fun j ↦
    exists_finsupp_sum_eq_of_mem_tautSpanOn_univ ι (hspan (g j) (hgS j))
  choose c hc using hw
  set F : Finset I := Finset.univ.biUnion fun j ↦ (c j).support with hFdef
  have hmemF : ∀ j, N.val.restrictₛₗ (g j).op n ∈ tautSpanOn ι (F : Set I) (op (W j)) := by
    intro j
    rw [← hc j, Finsupp.sum]
    refine sum_mem fun i hi ↦ _root_.Submodule.smul_mem _ _
      (tautGen_mem_tautSpanOn ι (s := (F : Set I)) ?_ _)
    exact Finset.mem_coe.2 (hFdef ▸ Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hi⟩)
  have hfix := tautTrunc_eq_self_of_ofArrows_mem ι hN g hcov hmemF
  rw [← hfix]
  exact tautSpanOn_mono ι (Set.subset_univ _) _ (tautTrunc_mem ι hN F (op V) n)

/-- The `tautGen` are linearly independent over every object. -/
theorem injective_linearCombination_tautGen (hN : IsColimit (Cofan.mk N ι)) (X : Cᵒᵖ) :
    Function.Injective
      (Finsupp.linearCombination (R.obj.obj X) fun i ↦ tautGen ι i X) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ Finsupp.ext fun i ↦ ?_
  have h := tautProj_linearCombination ι hN X c i
  have h2 : c i • uliftUnitGen.{u, v, r, t} R X = ULift.up (c i) :=
    ModuleCat.smul_uliftSelfGen.{r, t} (ULift.up (c i))
  rw [hc, map_zero, h2] at h
  exact congrArg ULift.down h.symm

/-- Over an object with finite subcoverings, the `tautGen` are a basis of the sections of the
coproduct. -/
theorem bijective_linearCombination_tautGen (hN : IsColimit (Cofan.mk N ι)) {V : C}
    (hV : J.HasFiniteSubcovering V) :
    Function.Bijective
      (Finsupp.linearCombination (R.obj.obj (op V)) fun i ↦ tautGen ι i (op V)) := by
  refine ⟨injective_linearCombination_tautGen ι hN (op V), fun n ↦ ?_⟩
  have h : n ∈ tautSpanOn ι Set.univ (op V) := by
    rw [tautSpanOn_univ_eq_top ι hN hV]; exact _root_.Submodule.mem_top
  exact exists_finsupp_sum_eq_of_mem_tautSpanOn_univ ι h

/-- Over an object `V` with finite subcoverings, the sections of the coproduct are the finitely
supported families of sections of the structure sheaf. -/
noncomputable def sectionsEquivFinsupp (hN : IsColimit (Cofan.mk N ι)) {V : C}
    (hV : J.HasFiniteSubcovering V) :
    (I →₀ R.obj.obj (op V)) ≃ₗ[R.obj.obj (op V)] N.val.obj (op V) :=
  LinearEquiv.ofBijective _ (bijective_linearCombination_tautGen ι hN hV)

/-- The isomorphism `sectionsEquivFinsupp` sends a family to the linear combination of the
`tautGen`. -/
lemma sectionsEquivFinsupp_apply (hN : IsColimit (Cofan.mk N ι)) {V : C}
    (hV : J.HasFiniteSubcovering V) (c : I →₀ R.obj.obj (op V)) :
    sectionsEquivFinsupp ι hN hV c =
      Finsupp.linearCombination (R.obj.obj (op V)) (fun i ↦ tautGen ι i (op V)) c := rfl

end SheafOfModules
