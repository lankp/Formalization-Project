/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MeromorphicGenericPointDecomposition/Coproduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Direct sums that are products

## Main definitions

* `CategoryTheory.Limits.toPiSingle`: the morphism from a member of a family to the product that is
  the identity in its own coordinate and zero in the others.
* `CategoryTheory.Limits.sigmaPiComparison`: the morphism from the direct sum of a family to its
  product.

## Main results

* `CategoryTheory.Limits.isIso_sigmaPiComparison_of_isZero`: if all but finitely many members of a
  family are zero, then its direct sum is its product.
* `CategoryTheory.Limits.isIso_map_sigmaPiComparison`: Let `G` preserve the direct sum and the
  product of the family `M`. If the direct sum of the images is their product, then `G` sends
  `sigmaPiComparison M` to an isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe v u

namespace CategoryTheory.Limits

/-! ### The comparison morphism from a coproduct to a product -/

variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type*} [DecidableEq ι]

/-- The morphism from a member of a family to the product that is the identity in its own coordinate
and zero in the others. -/
noncomputable def toPiSingle (M : ι → C) [HasProduct M] (i : ι) : M i ⟶ ∏ᶜ M :=
  Pi.lift fun j ↦ if h : i = j then eqToHom (congrArg M h) else 0

/-- The coordinates of `toPiSingle`. -/
@[reassoc (attr := simp)]
lemma toPiSingle_comp_π (M : ι → C) [HasProduct M] (i j : ι) :
    toPiSingle M i ≫ Pi.π M j = if h : i = j then eqToHom (congrArg M h) else 0 :=
  Pi.lift_comp_π _ _

/-- The morphism from the direct sum of a family to its product. -/
noncomputable def sigmaPiComparison (M : ι → C) [HasProduct M] [HasCoproduct M] :
    ∐ M ⟶ ∏ᶜ M :=
  Sigma.desc (toPiSingle M)

/-- On a summand, `sigmaPiComparison` is `toPiSingle`. -/
@[reassoc (attr := simp)]
lemma ι_comp_sigmaPiComparison (M : ι → C) [HasProduct M] [HasCoproduct M] (i : ι) :
    Sigma.ι M i ≫ sigmaPiComparison M = toPiSingle M i :=
  Sigma.ι_comp_desc _ _

/-- The entries of `sigmaPiComparison` are those of the identity matrix. -/
lemma ι_comp_sigmaPiComparison_comp_π (M : ι → C) [HasProduct M] [HasCoproduct M] (i j : ι) :
    Sigma.ι M i ≫ sigmaPiComparison M ≫ Pi.π M j =
      if h : i = j then eqToHom (congrArg M h) else 0 := by
  rw [ι_comp_sigmaPiComparison_assoc, toPiSingle_comp_π]

/-- If all but finitely many members of a family are zero, then its direct sum is its product. -/
lemma isIso_sigmaPiComparison_of_isZero (M : ι → C) [HasProduct M] [HasCoproduct M]
    (p : ι → Prop) [Finite {i // p i}] (hz : ∀ i, ¬ p i → IsZero (M i)) :
    IsIso (sigmaPiComparison M) := by
  cases nonempty_fintype {i // p i}
  have key : ∀ (i : ι) {A B : C} (f : {k // p k} → (A ⟶ B)) (g : A ⟶ B),
      (∀ s : {k // p k}, (s : ι) ≠ i → f s = 0) → (∀ h : p i, f ⟨i, h⟩ = g) → (¬ p i → g = 0) →
      ∑ s, f s = g := by
    intro i A B f g h0 h1 h2
    by_cases hi : p i
    · exact (Finset.sum_eq_single_of_mem ⟨i, hi⟩ (Finset.mem_univ _)
        fun s _ hs ↦ h0 s fun h ↦ hs (Subtype.ext h)).trans (h1 hi)
    · refine (Finset.sum_eq_zero fun s _ ↦ h0 s fun h ↦ hi (h ▸ s.2)).trans (h2 hi).symm
  refine ⟨∑ s : {i // p i}, Pi.π M s.1 ≫ Sigma.ι M s.1, ?_, ?_⟩
  · refine Sigma.hom_ext _ _ fun i ↦ ?_
    rw [Category.comp_id, ← Category.assoc, Preadditive.comp_sum]
    refine key i _ _ (fun s hs ↦ ?_) (fun _ ↦ ?_) fun hi ↦ (hz i hi).eq_zero_of_src _
    · simp [Ne.symm hs]
    · simp
  · refine Pi.hom_ext _ _ fun j ↦ ?_
    rw [Category.id_comp, Category.assoc, Preadditive.sum_comp]
    refine key j _ _ (fun s hs ↦ ?_) (fun _ ↦ ?_) fun hj ↦ (hz j hj).eq_zero_of_tgt _
    · simp [hs]
    · simp

variable {D : Type*} [Category D] [Preadditive D] (G : C ⥤ D) [G.PreservesZeroMorphisms]

/-- A functor that preserves zero morphisms sends the morphism `sigmaPiComparison` of a family to
that of the images. -/
lemma sigmaComparison_comp_map_sigmaPiComparison (M : ι → C) [HasProduct M] [HasCoproduct M]
    [HasProduct fun i ↦ G.obj (M i)] [HasCoproduct fun i ↦ G.obj (M i)] :
    sigmaComparison G M ≫ G.map (sigmaPiComparison M) ≫ piComparison G M =
      sigmaPiComparison fun i ↦ G.obj (M i) := by
  refine Sigma.hom_ext _ _ fun i ↦ Pi.hom_ext _ _ fun j ↦ ?_
  simp only [Category.assoc, ι_comp_sigmaPiComparison_comp_π, ι_comp_sigmaComparison_assoc,
    piComparison_comp_π, ← Functor.map_comp]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- Let `G` preserve the direct sum and the product of the family `M`.  If the direct sum of the
images is their product, then `G` sends `sigmaPiComparison M` to an isomorphism. -/
lemma isIso_map_sigmaPiComparison (M : ι → C) [HasProduct M] [HasCoproduct M]
    [HasProduct fun i ↦ G.obj (M i)] [HasCoproduct fun i ↦ G.obj (M i)]
    [PreservesLimit (Discrete.functor M) G] [PreservesColimit (Discrete.functor M) G]
    (h : IsIso (sigmaPiComparison fun i ↦ G.obj (M i))) :
    IsIso (G.map (sigmaPiComparison M)) := by
  have key : G.map (sigmaPiComparison M) = inv (sigmaComparison G M) ≫
      (sigmaPiComparison fun i ↦ G.obj (M i)) ≫ inv (piComparison G M) := by
    rw [← sigmaComparison_comp_map_sigmaPiComparison G M]
    simp
  rw [key]
  have := h
  exact IsIso.comp_isIso

end CategoryTheory.Limits

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-! ### Locally finite families of modules on a scheme -/

/-- A module on a scheme is zero if all its groups of sections are. -/
lemma isZero_of_subsingleton_sections {Y : Scheme.{u}} {M : Y.Modules}
    (h : ∀ U : Y.Opens, Subsingleton (ToType Γ(M, U))) : IsZero M := by
  rw [Limits.IsZero.iff_id_eq_zero]
  exact Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun _x ↦ (h U).elim _ _

end AlgebraicGeometry
