/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/CandidateEtaleDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Morphisms of presheaves of sets that factor through a locally surjective one

A morphism `t : F ⟶ H` to a sheaf factors through a locally surjective morphism `κ : F ⟶ G` if it
identifies the sections of `F` that `κ` identifies.  The factorization is unique.

## Main results

* `CategoryTheory.Subfunctor.exists_comp_eq_of_range_le`: factorization through a monomorphism.
* `CategoryTheory.Presheaf.exists_comp_eq_of_isLocallySurjective`: factorization through a locally
  surjective morphism.
* `CategoryTheory.Presheaf.isLocallySurjective_of_forall_yoneda`,
  `CategoryTheory.Presheaf.isLocallyInjective_of_forall_yoneda`: criteria on sections `h_T ⟶ F`.
* `CategoryTheory.Presheaf.isIso_of_isLocallyInjective_of_isLocallySurjective`: a locally injective
  and locally surjective morphism of sheaves is an isomorphism.
-/

@[expose] public section

open Opposite

universe w v u

namespace CategoryTheory

namespace Subfunctor

variable {D : Type u} [Category.{v} D] {F G H : D ⥤ Type w}

/-- A morphism `t : F ⟶ H` that identifies all sections with the same image under `p : F ⟶ G`
factors through the range of `p`. -/
theorem exists_hom_range_of_invariant (p : F ⟶ G) (t : F ⟶ H)
    (hinv : ∀ (W : D) (z₁ z₂ : F.obj W), p.app W z₁ = p.app W z₂ → t.app W z₁ = t.app W z₂) :
    ∃ t' : (Subfunctor.range p).toFunctor ⟶ H, Subfunctor.toRange p ≫ t' = t := by
  refine ⟨{ app := fun W ↦ ↾fun y ↦ t.app W y.2.choose, naturality := fun W W' g ↦ ?_ }, ?_⟩
  · ext y
    refine Eq.trans (hinv W' _ _ ?_) (NatTrans.naturality_apply t g y.2.choose)
    exact (((Subfunctor.range p).toFunctor.map g y).2.choose_spec.trans
      (congrArg (G.map g) y.2.choose_spec).symm).trans (NatTrans.naturality_apply p g _).symm
  · ext W z
    exact hinv W _ z ((Subfunctor.toRange p).app W z).2.choose_spec

/-- A morphism whose range lies in the range of a monomorphism `i` factors through `i`. -/
theorem exists_comp_eq_of_range_le (p : F ⟶ H) (i : G ⟶ H) [Mono i]
    (h : Subfunctor.range p ≤ Subfunctor.range i) : ∃ l : F ⟶ G, l ≫ i = p :=
  ⟨Subfunctor.lift p h ≫ inv (Subfunctor.toRange i), by
    rw [Category.assoc, (IsIso.inv_comp_eq _).2 (Subfunctor.toRange_ι i).symm,
      Subfunctor.lift_ι]⟩

end Subfunctor

namespace Presheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {F G H : Cᵒᵖ ⥤ Type w}

/-- Two morphisms from `G` to a sheaf are equal if their composites with a locally surjective
morphism `κ : F ⟶ G` are. -/
theorem hom_ext_of_isLocallySurjective (κ : F ⟶ G) [IsLocallySurjective J κ]
    (hH : Presieve.IsSheaf J H) {l l' : G ⟶ H} (h : κ ≫ l = κ ≫ l') : l = l' := by
  refine NatTrans.ext (funext fun U ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine (hH.isSeparated _ (imageSieve_mem J κ x)).ext ?_
  rintro V g ⟨y, hy⟩
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← hy, ← NatTrans.comp_app_apply,
    ← NatTrans.comp_app_apply, h]

/-- A morphism `t : F ⟶ H` to a sheaf that identifies all sections with the same image under a
locally surjective morphism `κ : F ⟶ G` factors through `κ`. -/
theorem exists_comp_eq_of_isLocallySurjective (κ : F ⟶ G) [IsLocallySurjective J κ]
    (hH : Presieve.IsSheaf J H) (t : F ⟶ H)
    (hinv : ∀ (W : Cᵒᵖ) (z₁ z₂ : F.obj W), κ.app W z₁ = κ.app W z₂ → t.app W z₁ = t.app W z₂) :
    ∃ l : G ⟶ H, κ ≫ l = t := by
  obtain ⟨t', ht'⟩ := Subfunctor.exists_hom_range_of_invariant κ t hinv
  have : IsIso ((Subfunctor.range κ).sheafify J).ι := (Subfunctor.eq_top_iff_isIso _).1
    ((isLocallySurjective_iff_range_sheafify_eq_top' _ κ).1 inferInstance)
  have h : κ ≫ inv ((Subfunctor.range κ).sheafify J).ι =
      Subfunctor.toRange κ ≫ Subfunctor.homOfLe ((Subfunctor.range κ).le_sheafify J) := by
    rw [IsIso.comp_inv_eq, Category.assoc, Subfunctor.homOfLe_ι, Subfunctor.toRange_ι]
  exact ⟨inv ((Subfunctor.range κ).sheafify J).ι ≫ (Subfunctor.range κ).sheafifyLift t' hH, by
    rw [← Category.assoc, h, Category.assoc, Subfunctor.to_sheafifyLift, ht']⟩

/-- A locally injective and locally surjective morphism of sheaves of sets is an isomorphism. -/
theorem isIso_of_isLocallyInjective_of_isLocallySurjective (hF : IsSheaf J F) (hG : IsSheaf J G)
    (φ : F ⟶ G) [IsLocallyInjective J φ] [IsLocallySurjective J φ] : IsIso φ :=
  have : IsIso (⟨φ⟩ : (⟨F, hF⟩ : Sheaf J (Type w)) ⟶ ⟨G, hG⟩) :=
    (Sheaf.isLocallyBijective_iff_isIso _).1 ⟨‹_›, ‹_›⟩
  (sheafToPresheaf J (Type w)).map_isIso (⟨φ⟩ : (⟨F, hF⟩ : Sheaf J (Type w)) ⟶ ⟨G, hG⟩)

section Yoneda

variable {C : Type u} [Category.{v} C] {F G : Cᵒᵖ ⥤ Type v}

/-- A morphism `l : F ⟶ G` is locally surjective if every section `h_T ⟶ G` lifts to `F` after
restriction along a morphism `T' ⟶ T` that generates a covering sieve. -/
theorem isLocallySurjective_of_forall_yoneda (J : GrothendieckTopology C) (l : F ⟶ G)
    (hl : ∀ ⦃T : C⦄ (x : yoneda.obj T ⟶ G), ∃ (T' : C) (p : T' ⟶ T) (α : yoneda.obj T' ⟶ F),
      Sieve.generate (Presieve.singleton p) ∈ J T ∧ α ≫ l = yoneda.map p ≫ x) :
    IsLocallySurjective J l := by
  refine ⟨fun {T} x ↦ ?_⟩
  obtain ⟨T', p, α, hp, hα⟩ := hl (yonedaEquiv.symm x)
  refine J.superset_covering ?_ hp
  rintro Z _ ⟨_, u, _, ⟨⟩, rfl⟩
  refine ⟨yonedaEquiv (yoneda.map u ≫ α), ?_⟩
  rw [← yonedaEquiv_comp, Category.assoc, hα, ← Category.assoc, ← Functor.map_comp,
    ← yonedaEquiv_naturality, Equiv.apply_symm_apply]

/-- A morphism `l : F ⟶ G` is locally injective if any two sections `h_T ⟶ F` with the same image
agree after restriction along a morphism `T' ⟶ T` that generates a covering sieve. -/
theorem isLocallyInjective_of_forall_yoneda (J : GrothendieckTopology C) (l : F ⟶ G)
    (hl : ∀ ⦃T : C⦄ (x y : yoneda.obj T ⟶ F), x ≫ l = y ≫ l → ∃ (T' : C) (p : T' ⟶ T),
      Sieve.generate (Presieve.singleton p) ∈ J T ∧ yoneda.map p ≫ x = yoneda.map p ≫ y) :
    IsLocallyInjective J l := by
  refine ⟨fun {T} x y hxy ↦ ?_⟩
  obtain ⟨T', p, hp, h⟩ := hl (yonedaEquiv.symm x) (yonedaEquiv.symm y) (by
    rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right]
    exact congrArg _ hxy)
  refine J.superset_covering ?_ hp
  rintro Z _ ⟨_, u, _, ⟨⟩, rfl⟩
  have h' := congrArg (fun z ↦ yonedaEquiv (yoneda.map u ≫ z)) h
  simpa [← Category.assoc, ← Functor.map_comp, ← yonedaEquiv_naturality] using h'

/-- A morphism of presheaves of sets is a monomorphism if it is injective on the sections
`h_T ⟶ F`. -/
theorem mono_of_forall_yoneda (l : F ⟶ G)
    (hl : ∀ ⦃T : C⦄ (x y : yoneda.obj T ⟶ F), x ≫ l = y ≫ l → x = y) : Mono l := by
  have (T : Cᵒᵖ) : Mono (l.app T) := by
    refine (mono_iff_injective _).2 fun x y hxy ↦ yonedaEquiv.symm.injective (hl _ _ ?_)
    rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right]
    exact congrArg _ hxy
  exact NatTrans.mono_of_mono_app _

end Yoneda

end Presheaf

end CategoryTheory
