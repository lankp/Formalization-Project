/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/InverseSystem/MittagLeffler.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib
public import Mathlib.Algebra.Category.Grp.Zero
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
import Mathlib.Tactic.Basify

/-!
# The Mittag-Leffler condition and the first derived limit

An inverse system of abelian groups indexed by `ℕ` satisfies the Mittag-Leffler condition if and
only if $R^1\lim$ vanishes on it and on the direct sum of countably many copies of it.

## Main results

* `Rlim.epi_delta_of_isMittagLeffler`: for a Mittag-Leffler system `(x_n) ↦ (x_n - f_n(x_{n+1}))` is
  surjective on the product.
* `Rlim.isMittagLeffler_iff_isZero_rightDerivedLim_one_and_countable_coproduct`: the criterion of
  Emmanouil.

## Implementation notes

The vanishing is stated for every right derived functor of the limit, not for a chosen one.  The
direct sum is the coproduct in the category of inverse systems.

## References

* [Emmanouil]
* [Stacks Project, Tag 0CQA](https://stacks.math.columbia.edu/tag/0CQA)
* [Stacks Project, Tag 0CQB](https://stacks.math.columbia.edu/tag/0CQB)
-/

add_to_stacks 0CQB "In a short exact sequence of inverse systems of abelian groups indexed by the
  natural numbers, if the outer two systems are Mittag-Leffler, then the middle system is
  Mittag-Leffler." isMittagLeffler_of_shortExact

@[expose] public noncomputable section

open CategoryTheory Limits DerivedCategory

namespace Rlim

universe u v w t

/-- The direct sum of the copies of `A` indexed by `ι`, by finitely supported functions. -/
private abbrev finsuppDiagram {J : Type u} [Category.{w} J] (ι : Type t)
    (A : J ⥤ Ab.{max v t}) : J ⥤ Ab.{max v t} where
  obj j := AddCommGrpCat.of (ι →₀ A.obj j)
  map f := AddCommGrpCat.ofHom (Finsupp.mapRange.addMonoidHom (A.map f).hom)
  map_id j := by
    ext x i
    simp
  map_comp f g := by
    ext x i
    simp

/-- The inclusion of the copy of `A` with index `i` into the direct sum. -/
private def finsuppDiagramι {J : Type u} [Category.{w} J] (ι : Type t)
    (A : J ⥤ Ab.{max v t}) (i : ι) : A ⟶ finsuppDiagram ι A where
  app j := AddCommGrpCat.ofHom (Finsupp.singleAddHom i)
  naturality {j k} f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change Finsupp.single i ((A.map f).hom x) =
      Finsupp.mapRange (A.map f).hom (map_zero _) (Finsupp.single i x)
    exact Finsupp.mapRange_single.symm

/-- The morphism from the direct sum given by a morphism on each copy of `A`. -/
private def finsuppDiagramDesc {J : Type u} [Category.{w} J] (ι : Type t)
    {A B : J ⥤ Ab.{max v t}} (f : ι → (A ⟶ B)) : finsuppDiagram ι A ⟶ B where
  app j := AddCommGrpCat.ofHom (Finsupp.liftAddHom (fun i ↦ (f i).app j |>.hom))
  naturality {j k} g := by
    apply AddCommGrpCat.hom_ext
    apply Finsupp.addHom_ext
    intro i x
    simp [finsuppDiagram, Finsupp.mapRange_single]

/-- The morphism `finsuppDiagramDesc ι f` is `f i` on the copy with index `i`. -/
private lemma finsuppDiagramι_desc {J : Type u} [Category.{w} J] (ι : Type t)
    {A B : J ⥤ Ab.{max v t}} (f : ι → (A ⟶ B)) (i : ι) :
    finsuppDiagramι ι A i ≫ finsuppDiagramDesc ι f = f i := by
  apply NatTrans.ext
  funext j
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  exact Finsupp.liftAddHom_apply_single _ _ _

/-- Two morphisms from the direct sum are equal if they agree on each copy of `A`. -/
private lemma finsuppDiagram_hom_ext {J : Type u} [Category.{w} J] (ι : Type t)
    {A B : J ⥤ Ab.{max v t}} {f g : finsuppDiagram ι A ⟶ B}
    (h : ∀ i, finsuppDiagramι ι A i ≫ f = finsuppDiagramι ι A i ≫ g) : f = g := by
  apply NatTrans.ext
  funext j
  apply AddCommGrpCat.hom_ext
  apply Finsupp.addHom_ext
  intro i x
  exact ConcreteCategory.congr_hom (congrArg (fun f ↦ f.app j) (h i)) x

/-- The direct sum by finitely supported functions is the coproduct. -/
private def finsuppDiagramIsoCoproduct {J : Type u} [Category.{w} J] (ι : Type t)
    (A : J ⥤ Ab.{max v t}) : finsuppDiagram ι A ≅ ∐ (fun _ : Discrete ι ↦ A) where
  hom := finsuppDiagramDesc ι (fun i ↦ Sigma.ι (fun _ : Discrete ι ↦ A) ⟨i⟩)
  inv := Sigma.desc (fun i ↦ finsuppDiagramι ι A i.as)
  hom_inv_id := by
    apply finsuppDiagram_hom_ext ι
    intro i
    simp [← Category.assoc, finsuppDiagramι_desc]
  inv_hom_id := by
    apply Sigma.hom_ext
    intro i
    simp [finsuppDiagramι_desc]

/-- A direct sum of copies of a Mittag-Leffler system is Mittag-Leffler. -/
private lemma finsuppDiagram_isMittagLeffler {J : Type u} [Category.{w} J]
    (ι : Type t) (A : J ⥤ Ab.{max v t}) (hA : (A ⋙ forget Ab).IsMittagLeffler) :
    (finsuppDiagram ι A ⋙ forget Ab).IsMittagLeffler := by
  classical
  intro j
  obtain ⟨k, f, hf⟩ := hA j
  refine ⟨k, f, fun l g ↦ ?_⟩
  rintro _ ⟨x, rfl⟩
  change ∃ y : ι →₀ A.obj l,
    Finsupp.mapRange (A.map g) (map_zero _) y =
      Finsupp.mapRange (A.map f) (map_zero _) x
  have hlift : ∀ x : A.obj k, ∃ y : A.obj l, A.map g y = A.map f x :=
    fun x ↦ hf g ⟨x, rfl⟩
  induction x using Finsupp.induction with
  | zero => exact ⟨0, by simp⟩
  | @single_add i a x hi ha ih =>
    obtain ⟨b, hb⟩ := hlift a
    obtain ⟨y, hy⟩ := ih
    refine ⟨Finsupp.single i b + y, ?_⟩
    rw [Finsupp.mapRange_add (map_add (A.map g).hom),
      Finsupp.mapRange_add (map_add (A.map f).hom),
      Finsupp.mapRange_single, Finsupp.mapRange_single, hb, hy]

/-- The transition map from the index `n` to the index `m ≤ n`. -/
private abbrev transition (A : Rlim.InvSystemAb.{v}) {m n : ℕ} (h : m ≤ n) :
    A.obj (Opposite.op n) →+ A.obj (Opposite.op m) :=
  (A.map (homOfLE h).op).hom

/-- The transition map from an index to itself is the identity. -/
private lemma transition_self (A : Rlim.InvSystemAb.{v}) (n : ℕ)
    (x : A.obj (Opposite.op n)) : transition A (le_refl n) x = x := by
  simp [transition]

/-- The transition maps compose. -/
private lemma transition_comp (A : Rlim.InvSystemAb.{v}) {l m n : ℕ}
    (h : l ≤ m) (h' : m ≤ n) (x : A.obj (Opposite.op n)) :
    transition A h (transition A h' x) = transition A (h.trans h') x := by
  exact (ConcreteCategory.congr_hom (A.map_comp (homOfLE h').op (homOfLE h).op) x).symm

private lemma isMittagLeffler_iff_ranges (A : Rlim.InvSystemAb.{v}) :
    (A ⋙ forget Ab).IsMittagLeffler ↔
      ∀ m : ℕ, ∃ n : ℕ, ∃ h : m ≤ n, ∀ k : ℕ, ∀ h' : n ≤ k,
        Set.range (transition A h) ⊆ Set.range (transition A (h.trans h')) := by
  rw [Functor.isMittagLeffler_iff_subset_range_comp]
  constructor
  · intro h m
    obtain ⟨n, f, hf⟩ := h (Opposite.op m)
    refine ⟨n.unop, leOfHom f.unop, fun k h' ↦ ?_⟩
    exact hf (homOfLE h').op
  · intro h m
    obtain ⟨n, hn, h⟩ := h m.unop
    refine ⟨Opposite.op n, (homOfLE hn).op, fun k g ↦ ?_⟩
    exact h k.unop (leOfHom g.unop)

/-- If `1 - shift` is surjective, the equations `z_n - f_n(z_{n+1}) = x_n` have a solution. -/
private lemma delta_surjective_equations (A : Rlim.InvSystemAb.{v})
    (h : Epi (Rlim.delta A)) (x : ∀ n : ℕ, A.obj (Opposite.op n)) :
    ∃ z : ∀ n : ℕ, A.obj (Opposite.op n), ∀ n,
      z n - transition A (Nat.le_succ n) (z (n + 1)) = x n := by
  let p : AddCommGrpCat.of (∀ n : ℕ, A.obj (Opposite.op n)) ⟶ Rlim.product A :=
    Pi.lift fun n ↦ AddCommGrpCat.ofHom (Pi.evalAddMonoidHom _ n)
  obtain ⟨z, hz⟩ := (AddCommGrpCat.epi_iff_surjective _).mp h (p x)
  refine ⟨fun n ↦ Pi.π (fun n : ℕ ↦ A.obj (Opposite.op n)) n z, fun n ↦ ?_⟩
  have hp : p ≫ Pi.π (fun n : ℕ ↦ A.obj (Opposite.op n)) n =
      AddCommGrpCat.ofHom (Pi.evalAddMonoidHom _ n) := Pi.lift_comp_π _ _
  exact (ConcreteCategory.congr_hom (Rlim.delta_comp_π A n) z).symm.trans
    ((congrArg (Pi.π (fun n : ℕ ↦ A.obj (Opposite.op n)) n) hz).trans
      (ConcreteCategory.congr_hom hp x))

/-- Let `z_n - f_n(z_{n+1}) = x_n e_n` in the direct sum of countably many copies of `A`. For
`m ≤ i` the coordinate of `z_m` with index `i` is the image of that of `z_k`, plus the image of
`x_i` if `i < k`. -/
private lemma coord_eq_transition_add (A : Rlim.InvSystemAb.{v})
    (x : ∀ n : ℕ, A.obj (Opposite.op n)) (z : ∀ n : ℕ, (finsuppDiagram ℕ A).obj (Opposite.op n))
    (hz : ∀ n i : ℕ, z n i - transition A (Nat.le_succ n) (z (n + 1) i) =
      Finsupp.single n (x n) i) {m k i : ℕ} (hmk : m ≤ k) (hmi : m ≤ i) :
    z m i = transition A hmk (z k i) + if i < k then transition A hmi (x i) else 0 := by
  induction k, hmk using Nat.le_induction with
  | base => simp [hmi.not_gt, transition_self]
  | succ k hmk ih =>
    rw [ih, sub_eq_iff_eq_add.mp (hz k i), map_add, transition_comp]
    obtain rfl | hik := eq_or_ne k i
    · simp [add_comm]
    · simp [hik, show i < k + 1 ↔ i < k by lia]

/-- If a system is not Mittag-Leffler at the index `m`, there are elements `x_n` whose images in
`A_m` do not come from all later terms. -/
private lemma exists_notMem_range_transition (A : Rlim.InvSystemAb.{v})
    (hA : ¬ (A ⋙ forget Ab).IsMittagLeffler) :
    ∃ (m : ℕ) (x : ∀ n : ℕ, A.obj (Opposite.op n)), ∀ (n : ℕ) (hn : m ≤ n), ∃ (k : ℕ) (hk : n ≤ k),
      transition A hn (x n) ∉ Set.range (transition A (hn.trans hk)) := by
  rw [isMittagLeffler_iff_ranges] at hA
  push Not at hA
  obtain ⟨m, hm⟩ := hA
  have bad (n : ℕ) : ∃ x : A.obj (Opposite.op n), ∀ hn : m ≤ n, ∃ (k : ℕ) (hk : n ≤ k),
      transition A hn x ∉ Set.range (transition A (hn.trans hk)) := by
    by_cases hn : m ≤ n
    · obtain ⟨k, hk, hbad⟩ := hm n hn
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Set.not_subset.mp hbad
      exact ⟨x, fun _ ↦ ⟨k, hk, hx⟩⟩
    · exact ⟨0, fun h ↦ (hn h).elim⟩
  choose x hx using bad
  exact ⟨m, x, hx⟩

/-- If `1 - shift` is surjective on the direct sum of countably many copies of `A`, then `A` is
Mittag-Leffler. -/
private lemma isMittagLeffler_of_epi_delta_finsupp (A : Rlim.InvSystemAb.{v})
    (hδ : Epi (Rlim.delta (finsuppDiagram ℕ A))) :
    (A ⋙ forget Ab).IsMittagLeffler := by
  by_contra hA
  obtain ⟨m, x, hx⟩ := exists_notMem_range_transition A hA
  obtain ⟨z, hz⟩ := delta_surjective_equations (finsuppDiagram ℕ A) hδ
    fun n ↦ Finsupp.single n (x n)
  have hz' (n i : ℕ) : z n i - transition A (Nat.le_succ n) (z (n + 1) i) =
      Finsupp.single n (x n) i :=
    congrArg (fun t : ℕ →₀ A.obj (Opposite.op n) ↦ t i) (hz n)
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset ((z m).support ∪ Finset.range m)
  rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finset.mem_range, not_lt] at hi
  obtain ⟨k, hik, hbad⟩ := hx i hi.2
  obtain ⟨h0, hmi⟩ := hi
  have h := coord_eq_transition_add A x z hz' (hmi.trans hik) hmi
  obtain rfl | hik := hik.eq_or_lt
  · exact hbad ⟨x i, rfl⟩
  · rw [h0, ite_eq_left hik] at h
    exact hbad ⟨-z k i, by rw [map_neg, neg_eq_iff_add_eq_zero, ← h]⟩

/-- The standard model of the derived category of abelian groups. -/
noncomputable local instance proofHasDerivedCategoryAb : HasDerivedCategory Ab.{v} :=
  HasDerivedCategory.standard _

/-- The standard model of the derived category of inverse systems. -/
noncomputable local instance proofHasDerivedCategoryInvSystemAb :
    HasDerivedCategory Rlim.InvSystemAb.{v} :=
  HasDerivedCategory.standard _

/-- The limit of inverse systems is an additive functor. -/
noncomputable local instance proofLimAdditive :
    (lim : Rlim.InvSystemAb.{v} ⥤ Ab.{v}).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The first derived limit of `A` vanishes if and only if `1 - shift` is surjective. -/
private lemma isZero_homology_one_iff_epi_delta
    (RF : DerivedCategory Rlim.InvSystemAb.{v} ⥤ DerivedCategory Ab.{v})
    (α : (lim : Rlim.InvSystemAb.{v} ⥤ Ab.{v}).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
    (hRF : RF.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso Rlim.InvSystemAb.{v} (ComplexShape.up ℤ)))
    (A : Rlim.InvSystemAb.{v}) :
    IsZero ((DerivedCategory.homologyFunctor Ab.{v} 1).obj
      (RF.obj ((DerivedCategory.singleFunctor Rlim.InvSystemAb.{v} 0).obj A))) ↔
        Epi (Rlim.delta A) := by
  obtain ⟨e⟩ := Rlim.firstDerivedLimit_iso_cokernel_of_isRightDerivedFunctor RF α hRF A
  exact e.isZero_iff.trans (Preadditive.epi_iff_isZero_cokernel _).symm

/-- For a Mittag-Leffler system the endomorphism `1 - shift` is surjective. -/
lemma epi_delta_of_isMittagLeffler (A : Rlim.InvSystemAb.{v})
    (hA : (A ⋙ forget Ab).IsMittagLeffler) : Epi (Rlim.delta A) := by
  obtain ⟨RF, α, hRF, _, _, hML, _⟩ :=
    Rlim.lim_hasRightDerivedFunctor_and_computations.{v}
  exact (isZero_homology_one_iff_epi_delta RF α hRF A).mp (hML A hA)

/-- An inverse system `A` of abelian groups is Mittag-Leffler if and only if the first derived limit
vanishes on `A` and on the direct sum of countably many copies of `A`. -/
@[stacks 0CQA]
theorem isMittagLeffler_iff_isZero_rightDerivedLim_one_and_countable_coproduct
    (A : Rlim.InvSystemAb.{v}) :
    let F : Rlim.InvSystemAb.{v} ⥤ Ab.{v} := lim
    ∀ (RF : DerivedCategory Rlim.InvSystemAb.{v} ⥤ DerivedCategory Ab.{v})
      (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
        DerivedCategory.Qh ⋙ RF),
      RF.IsRightDerivedFunctor α
          (HomotopyCategory.quasiIso Rlim.InvSystemAb.{v} (ComplexShape.up ℤ)) →
        ((A ⋙ forget Ab).IsMittagLeffler ↔
          (IsZero ((DerivedCategory.homologyFunctor Ab.{v} 1).obj
            (RF.obj ((DerivedCategory.singleFunctor Rlim.InvSystemAb.{v} 0).obj A))) ∧
          IsZero ((DerivedCategory.homologyFunctor Ab.{v} 1).obj
            (RF.obj ((DerivedCategory.singleFunctor Rlim.InvSystemAb.{v} 0).obj
              (∐ fun _ : Discrete ℕ ↦ A)))))) := by
  intro F RF α hRF
  let e := finsuppDiagramIsoCoproduct ℕ A
  let eH := (DerivedCategory.homologyFunctor Ab.{v} 1).mapIso
    (RF.mapIso ((DerivedCategory.singleFunctor Rlim.InvSystemAb.{v} 0).mapIso e))
  constructor
  · intro hA
    refine ⟨(isZero_homology_one_iff_epi_delta RF α hRF A).mpr
      (epi_delta_of_isMittagLeffler A hA), ?_⟩
    apply eH.isZero_iff.mp
    exact (isZero_homology_one_iff_epi_delta RF α hRF _).mpr
      (epi_delta_of_isMittagLeffler _ (finsuppDiagram_isMittagLeffler ℕ A hA))
  · intro h
    apply isMittagLeffler_of_epi_delta_finsupp A
    exact (isZero_homology_one_iff_epi_delta RF α hRF _).mp (eH.isZero_iff.mpr h.2)

end Rlim
