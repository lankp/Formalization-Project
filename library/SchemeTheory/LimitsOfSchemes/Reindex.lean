/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitApproxClose/Reindex.lean,
StacksFrontier/AlgebraicGeometry/LimitApproxFinish/Comp.lean (in part)
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.CategoryTheory.Filtered.Final

/-!
# Reindexing of cofiltered diagrams

The slices of a thin category, the upper sets of a directed preorder and cofinal monotone maps give
initial functors, so that a limit cone of schemes stays a limit cone after reindexing.

## Main results

* `CategoryTheory.Over.initial_map`: over a thin cofiltered category, `Over.map` is initial.
* `AlgebraicGeometry.isLimitWhiskerOfCofinal`: a limit cone stays one after restriction along a
  cofinal monotone map.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

/-! ### Over categories -/

namespace CategoryTheory

namespace Over

/-- A slice of a thin category is thin. -/
instance isThin {C : Type*} [Category C] [Quiver.IsThin C] (X : C) :
    Quiver.IsThin (Over X) :=
  fun _ _ ↦ ⟨fun _ _ ↦ by ext; exact Subsingleton.elim _ _⟩

/-- In a thin cofiltered category, restriction of slices along `g : X ⟶ Y` is initial. -/
instance initial_map {C : Type*} [Category C] [Quiver.IsThin C] [IsCofiltered C] {X Y : C}
    (g : X ⟶ Y) : (Over.map g).Initial := by
  refine Functor.initial_of_exists_of_isCofiltered _ (fun d ↦ ?_) (fun {_ c} s s' ↦ ?_)
  · exact ⟨Over.mk (IsCofiltered.minToLeft X d.left),
      ⟨Over.homMk (IsCofiltered.minToRight X d.left) (Subsingleton.elim _ _)⟩⟩
  · exact ⟨c, 𝟙 _, by rw [Subsingleton.elim s s']⟩

end Over

/-- The morphism to a constant diagram which a cone over a cofiltered diagram induces is the same
through all stages. -/
lemma Limits.Cone.π_app_comp_eq {J : Type*} [Category* J] [IsCofilteredOrEmpty J] {C : Type*}
    [Category* C] {D : J ⥤ C} {Y : C} (t : D ⟶ (Functor.const J).obj Y) (s : Cone D) (i j : J) :
    s.π.app i ≫ t.app i = s.π.app j ≫ t.app j := by
  obtain ⟨k, a, b, -⟩ := IsCofilteredOrEmpty.cone_objs i j
  rw [← s.w a, ← s.w b]
  simp only [Category.assoc, NatTrans.naturality, Functor.const_obj_map]

end CategoryTheory

/-- An upper set of a directed preorder is directed. -/
lemma DCAG.Order.isDirected_Ici {I : Type v} [Preorder I] [IsDirected I (· ≤ ·)] (i₀ : I) :
    IsDirected ↥(Set.Ici i₀) (· ≤ ·) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨c, hac, hbc⟩ := directed_of (· ≤ ·) a.1 b.1
  exact ⟨⟨c, le_trans a.2 hac⟩, hac, hbc⟩

/-- The inclusion of an upper set `Set.Ici i₀` of a directed preorder is a final functor. -/
lemma DCAG.Order.final_Ici {I : Type v} [Preorder I] [IsDirected I (· ≤ ·)] (i₀ : I) :
    (Subtype.mono_coe (· ∈ Set.Ici i₀)).functor.Final := by
  have := DCAG.Order.isDirected_Ici i₀
  rw [Monotone.final_functor_iff]
  intro i
  obtain ⟨j, hi, hj⟩ := directed_of (· ≤ ·) i i₀
  exact ⟨⟨j, hj⟩, hi⟩

namespace AlgebraicGeometry

/-! ### Cofinal monotone maps -/

/-- Two cofinal monotone maps compose to a cofinal one. -/
lemma exists_le_comp {L M N : Type u} [Preorder L] [Preorder M] [Preorder N] (f : L →o M)
    (g : M →o N) (hf : ∀ m, ∃ l, m ≤ f l) (hg : ∀ n, ∃ m, n ≤ g m) :
    ∀ n, ∃ l, n ≤ (g.comp f) l := by
  intro n
  obtain ⟨m, hm⟩ := hg n
  obtain ⟨l, hl⟩ := hf m
  exact ⟨l, hm.trans (g.monotone hl)⟩

/-- A monotone map between preorders whose image is cofinal induces an initial functor between the
opposite categories, provided the source is directed and nonempty. -/
lemma initial_dual_functor_of_cofinal {I J : Type u} [Preorder I] [Preorder J]
    [Nonempty J] [IsDirected J (· ≤ ·)] (α : J →o I)
    (hα : ∀ i, ∃ j, i ≤ α j) : (α.monotone.dual.functor).Initial := by
  refine Functor.initial_of_exists_of_isCofiltered _ (fun d ↦ ?_) (fun {d c} s s' ↦ ?_)
  · obtain ⟨j, hj⟩ := hα (OrderDual.ofDual d)
    exact ⟨OrderDual.toDual j, ⟨CategoryTheory.homOfLE hj⟩⟩
  · exact ⟨c, 𝟙 c, by rw [Subsingleton.elim s s']⟩

/-- A limiting cone stays limiting after restriction along a cofinal monotone map. -/
noncomputable def isLimitWhiskerOfCofinal {L M : Type u} [Preorder L] [Preorder M] [Nonempty L]
    [IsDirected L (· ≤ ·)] (γ : L →o M) (hγ : ∀ m, ∃ l, m ≤ γ l) {D : Mᵒᵈ ⥤ Scheme.{u}}
    {c : Cone D} (hc : IsLimit c) : IsLimit (c.whisker γ.monotone.dual.functor) :=
  have : (γ.monotone.dual.functor).Initial := initial_dual_functor_of_cofinal γ hγ
  (Functor.Initial.isLimitWhiskerEquiv _ _).symm hc

/-! ### Schemes over a base -/

/-- An open subscheme of a scheme locally of finite type over the terminal scheme is locally of
finite type over it. -/
lemma locallyOfFiniteType_terminal_from_opens {X : Scheme.{u}} (U : X.Opens)
    [LocallyOfFiniteType (terminal.from X)] :
    LocallyOfFiniteType (terminal.from (U : Scheme.{u})) := by
  rw [← terminal.comp_from U.ι]
  infer_instance

end AlgebraicGeometry
