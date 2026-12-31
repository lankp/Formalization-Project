/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Abelian/DeltaFunctor/FilteredColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
import Preliminaries.Categories.Limits.FunctorCategory.ShortExactColimit
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Basic

/-!
# Cohomological δ-functors that commute with colimits

Let `D` be a cohomological δ-functor from a Grothendieck abelian category `A` to an abelian category
`B`, and let `I` be a category such that the colimits of shape `I` in `A` and in `B` exist and are
exact. If `D⁰` commutes with colimits of shape `I` and the functors `Dⁿ⁺¹` are zero on the colimits
of diagrams of injective objects, then every `Dⁿ` commutes with colimits of shape `I`.

## Main results

* `exists_mono_pointwise_injective`: a diagram in `A` embeds into a diagram of injective objects
* `DeltaFunctor.isIso_colimit_post_of_isIso_zero`: `colimᵢ Dⁿ(Gᵢ) ⟶ Dⁿ(colimᵢ Gᵢ)` is an isomorphism

## References

* [Stacks Project, Tag 010Q](https://stacks.math.columbia.edu/tag/010Q)
* [Stacks Project, Tag 01FF](https://stacks.math.columbia.edu/tag/01FF)
* [Stacks Project, Tag 079H](https://stacks.math.columbia.edu/tag/079H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty ZeroObject

universe v₁ u₁ v₂ u₂ v₃ u₃ w

namespace CategoryTheory

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {I : Type u₃} [Category.{v₃} I]

/-! ### Generalities on diagrams -/

/-- Every diagram `G : I ⥤ A` in a Grothendieck abelian category admits a morphism into a diagram of
injective objects that is a monomorphism at every index. -/
theorem exists_mono_pointwise_injective [IsGrothendieckAbelian.{w} A] (G : I ⥤ A) :
    ∃ (E : I ⥤ A) (α : G ⟶ E), (∀ i, Mono (α.app i)) ∧ ∀ i, Injective (E.obj i) := by
  let fac := (functorialFactorizationData ((monomorphisms A).functorCategory I)
    ((monomorphisms A).rlp.functorCategory I)).factorizationData (0 : G ⟶ 0)
  refine ⟨fac.Z, fac.i, fun i ↦ fac.hi i, fun i ↦ ?_⟩
  exact (injective_iff_rlp_monomorphisms_of_isZero (fac.p.app i)
    ((isZero_zero (I ⥤ A)).obj i)).2 (fac.hp i)

/-- Whether the comparison morphism `colimᵢ H(Kᵢ) ⟶ H(colimᵢ Kᵢ)` is an isomorphism depends
only on the isomorphism class of `H`. -/
theorem Limits.isIso_colimit_post_of_natIso {C' : Type*} [Category* C'] {D' : Type*}
    [Category* D'] {J : Type*} [Category* J] (K : J ⥤ C') {H H' : C' ⥤ D'} (e : H ≅ H')
    [HasColimit K] [HasColimit (K ⋙ H)] [HasColimit (K ⋙ H')] [IsIso (colimit.post K H')] :
    IsIso (colimit.post K H) :=
  have : PreservesColimit K H' := preservesColimit_of_isIso_post H' K
  have : PreservesColimit K H := preservesColimit_of_natIso K e.symm
  inferInstance

namespace DeltaFunctor

/-! ### The levelwise long exact sequences of a diagram of short exact sequences -/

variable (D : DeltaFunctor A B) (S : ShortComplex (I ⥤ A))
  (hS : ∀ i, (S.map ((evaluation I A).obj i)).ShortExact)

/-- The connecting morphisms `δ : Dⁿ(X₃ᵢ) ⟶ Dⁿ⁺¹(X₁ᵢ)` of a short exact sequence of diagrams, as a
natural transformation. -/
def deltaNat (n : ℕ) : S.X₃ ⋙ D.functor n ⟶ S.X₁ ⋙ D.functor (n + 1) where
  app i := D.δ (hS i) n
  naturality i j f := D.δ_naturality (hS i) (hS j) (S.mapNatTrans ((evaluation I A).map f)) n

/-- The short complex of diagrams whose value at `i` is the three-term stretch
`Dⁿ(X₂ᵢ) → Dⁿ(X₃ᵢ) → Dⁿ⁺¹(X₁ᵢ)` of the long exact sequence, i.e. `DeltaFunctor.scδ₁`. -/
def topδ₁ (n : ℕ) : ShortComplex (I ⥤ B) :=
  ShortComplex.mk (Functor.whiskerRight S.g (D.functor n)) (deltaNat D S hS n)
    (by ext i; exact D.map_g_δ (hS i) n)

/-- The short complex of diagrams whose value at `i` is the three-term stretch
`Dⁿ(X₃ᵢ) → Dⁿ⁺¹(X₁ᵢ) → Dⁿ⁺¹(X₂ᵢ)` of the long exact sequence, i.e. `DeltaFunctor.scδ₂`. -/
def topδ₂ (n : ℕ) : ShortComplex (I ⥤ B) :=
  ShortComplex.mk (deltaNat D S hS n) (Functor.whiskerRight S.f (D.functor (n + 1)))
    (by ext i; exact D.δ_map_f (hS i) n)

/-! ### The comparison ladders -/

variable [HasColimitsOfShape I A] [HasColimitsOfShape I B]

/-- The morphism from the colimit of the exact sequences `Dⁿ(X₂) → Dⁿ(X₃) → Dⁿ⁺¹(X₁)` to the exact
sequence of the colimits. -/
def ladder₁ (hScol : (S.map colim).ShortExact) (n : ℕ) :
    (topδ₁ D S hS n).map colim ⟶ D.scδ₁ hScol n where
  τ₁ := colimit.post S.X₂ (D.functor n)
  τ₂ := colimit.post S.X₃ (D.functor n)
  τ₃ := colimit.post S.X₁ (D.functor (n + 1))
  comm₁₂ := colimit.map_post (α := S.g) (D.functor n)
  comm₂₃ := by
    dsimp only [topδ₁, ShortComplex.map_X₂, ShortComplex.map_g]
    refine colimit.hom_ext fun i ↦ ?_
    have h := D.δ_naturality (hS i) hScol (S.mapNatTrans (colim.ι i)) n
    simp only [colimit.ι_post_assoc, colimit.ι_map_assoc, colimit.ι_post]
    exact h

/-- The comparison ladder from the colimit of the levelwise stretches
`Dⁿ(X₃) → Dⁿ⁺¹(X₁) → Dⁿ⁺¹(X₂)` to the corresponding stretch for the colimit short exact
sequence. -/
def ladder₂ (hScol : (S.map colim).ShortExact) (n : ℕ) :
    (topδ₂ D S hS n).map colim ⟶ D.scδ₂ hScol n where
  τ₁ := colimit.post S.X₃ (D.functor n)
  τ₂ := colimit.post S.X₁ (D.functor (n + 1))
  τ₃ := colimit.post S.X₂ (D.functor (n + 1))
  comm₁₂ := by
    dsimp only [topδ₂, ShortComplex.map_X₁, ShortComplex.map_f]
    refine colimit.hom_ext fun i ↦ ?_
    have h := D.δ_naturality (hS i) hScol (S.mapNatTrans (colim.ι i)) n
    simp only [colimit.ι_post_assoc, colimit.ι_map_assoc, colimit.ι_post]
    exact h
  comm₂₃ := colimit.map_post (α := S.f) (D.functor (n + 1))

/-! ### The induction -/

variable [IsGrothendieckAbelian.{w} A] [HasExactColimitsOfShape I A]
  [HasExactColimitsOfShape I B]

omit [IsGrothendieckAbelian.{w} A] in
/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence of diagrams such that `Dⁿ⁺¹` is zero on the
values and on the colimit of `X₂`. If the comparison morphisms of `X₂` and `X₃` in degree `n` are
isomorphisms, then so is that of `X₁` in degree `n + 1`. -/
private theorem isIso_colimit_post_succ {S : ShortComplex (I ⥤ A)} (hSE : S.ShortExact) (n : ℕ)
    (hzTop : ∀ i, IsZero ((D.functor (n + 1)).obj (S.X₂.obj i)))
    (hzBot : IsZero ((D.functor (n + 1)).obj (colimit S.X₂)))
    (hI₂ : IsIso (colimit.post S.X₂ (D.functor n)))
    (hI₃ : IsIso (colimit.post S.X₃ (D.functor n))) :
    IsIso (colimit.post S.X₁ (D.functor (n + 1))) := by
  have hS : ∀ i, (S.map ((evaluation I A).obj i)).ShortExact := fun i ↦ hSE.map_of_exact _
  have hScol : (S.map colim).ShortExact := hSE.map_of_exact _
  have hz : IsZero (colimit (S.X₂ ⋙ D.functor (n + 1))) :=
    Functor.map_isZero colim (Functor.isZero _ hzTop)
  have hEpiTop : Epi (colim.map (deltaNat D S hS n)) :=
    (ShortComplex.exact_iff_epi ((topδ₂ D S hS n).map colim) (hz.eq_of_tgt _ 0)).1
      ((ShortComplex.exact_of_app (topδ₂ D S hS n) fun i ↦
        D.scδ₂_exact (hS i) n).map colim)
  have hEpiδ : Epi (D.δ hScol n) := D.epi_δ_of_map_f_eq_zero hScol n (hzBot.eq_of_tgt _ 0)
  have hEpi₂ : Epi (colimit.post S.X₃ (D.functor n)) := inferInstance
  have hmono : Mono (colimit.post S.X₁ (D.functor (n + 1))) :=
    ShortComplex.mono_of_epi_of_epi_of_mono (ladder₁ D S hS hScol n) (D.scδ₁_exact hScol n)
      hEpiTop (inferInstanceAs (Epi (colimit.post S.X₂ (D.functor n))))
      (inferInstanceAs (Mono (colimit.post S.X₃ (D.functor n))))
  have hsq : colimit.post S.X₃ (D.functor n) ≫ D.δ hScol n =
      colim.map (deltaNat D S hS n) ≫ colimit.post S.X₁ (D.functor (n + 1)) :=
    (ladder₂ D S hS hScol n).comm₁₂
  have hepi : Epi (colim.map (deltaNat D S hS n) ≫ colimit.post S.X₁ (D.functor (n + 1))) :=
    hsq ▸ epi_comp' hEpi₂ hEpiδ
  have := epi_of_epi (colim.map (deltaNat D S hS n)) (colimit.post S.X₁ (D.functor (n + 1)))
  exact isIso_of_mono_of_epi _

/-- Let `D` be a cohomological δ-functor from a Grothendieck abelian category `A` to an abelian
category `B`, and let `I` be a category such that the colimits of shape `I` in `A` and in `B` exist
and are exact. Suppose that `colimᵢ D⁰(Gᵢ) ⟶ D⁰(colimᵢ Gᵢ)` is an isomorphism for every diagram
`G : I ⥤ A`, and that the functors `Dⁿ⁺¹` are zero on injective objects and on the colimits of
diagrams of injective objects. Then `colimᵢ Dⁿ(Gᵢ) ⟶ Dⁿ(colimᵢ Gᵢ)` is an isomorphism for every `n`.
This is the induction in [Stacks, Tag 01FF]. -/
theorem isIso_colimit_post_of_isIso_zero
    (h0 : ∀ G : I ⥤ A, IsIso (colimit.post G (D.functor 0)))
    (hinj : ∀ X : A, Injective X → ∀ n : ℕ, IsZero ((D.functor (n + 1)).obj X))
    (hvan : ∀ E : I ⥤ A, (∀ i, Injective (E.obj i)) → ∀ n : ℕ,
      IsZero ((D.functor (n + 1)).obj (colimit E)))
    (q : ℕ) (G : I ⥤ A) : IsIso (colimit.post G (D.functor q)) := by
  induction q generalizing G with
  | zero => exact h0 G
  | succ n ih =>
    obtain ⟨E, α, hmono, hE⟩ := exists_mono_pointwise_injective G
    have : Mono α := NatTrans.mono_of_mono_app α
    exact isIso_colimit_post_succ D (S := ShortComplex.cokernelSequence α)
      { exact := ShortComplex.cokernelSequence_exact α
        mono_f := ‹Mono α› } n (fun i ↦ hinj _ (hE i) n)
      (hvan E hE n) (ih _) (ih _)

end DeltaFunctor

end CategoryTheory

end
