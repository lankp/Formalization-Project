/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.Duality.AffineVanishing.UpperBounds
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero

/-!
# Morphisms induced by the extreme cohomology objects

Let $\mathcal{A}$ be an abelian category and $E$ an object of $D(\mathcal{A})$ with cohomology in
the degrees $a, \dots, b$. A nonzero morphism $H^b(E) \to H^a(E)$ induces, with the truncation
morphisms, a nonzero morphism $E \to H^b(E)[-b] \to H^a(E)[-b] \to E[a - b]$. Hence an object
without nonzero morphisms to its negative shifts whose endomorphism ring is a field and whose
extreme cohomology objects have $\kappa$ as a quotient and as a subobject is a shift of $\kappa$.

## Main results

* `DerivedCategory.exists_hom_shift_ne_zero_of_homology`: the induced morphism is not zero.
* `DerivedCategory.nonempty_iso_singleFunctor_obj_of_isField_end`: the object is a shift of
  $\kappa$.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The cohomology functor in degree $b$ inverts the shift by $n$ of every morphism which the
cohomology functor in degree $a = b + n$ inverts. -/
private theorem isIso_homologyFunctor_map_shift {E F : DerivedCategory C} (g : E ⟶ F)
    {n b a : ℤ} (h : n + b = a) (hg : IsIso ((homologyFunctor C a).map g)) :
    IsIso ((homologyFunctor C b).map (g⟦n⟧')) :=
  (NatIso.isIso_map_iff ((homologyFunctor C 0).shiftIso n b a h) g).2 hg

/-- A morphism is zero if it is on cohomology as a morphism of complexes in one degree. -/
private theorem eq_zero_of_homologyFunctor_map_singleFunctor_map (b : ℤ) {M N : C} {f : M ⟶ N}
    (h : (homologyFunctor C b).map ((singleFunctor C b).map f) = 0) : f = 0 := by
  have := (NatIso.naturality_1 (singleFunctorCompHomologyFunctorIso C b) f).symm
  rw [Functor.comp_map, h] at this
  simpa using this

/-- Let $E$ be an object of $D(\mathcal{A})$ with cohomology in the degrees $a, \dots, b$. A nonzero
morphism $H^b(E) \to H^a(E)$ induces a nonzero morphism $E \to E[a - b]$. -/
theorem exists_hom_shift_ne_zero_of_homology (E : DerivedCategory C) (a b : ℤ) [E.IsGE a]
    [E.IsLE b] (f : (homologyFunctor C b).obj E ⟶ (homologyFunctor C a).obj E) (hf : f ≠ 0) :
    ∃ g : E ⟶ E⟦a - b⟧, g ≠ 0 := by
  let t := TStructure.t (C := C)
  let V := (t.truncGE b).obj E
  let W := (t.truncLE a).obj E
  have : t.IsGE V b := by dsimp [V]; infer_instance
  have : t.IsLE V b := by dsimp [V]; infer_instance
  have : t.IsGE W a := by dsimp [W]; infer_instance
  have : t.IsLE W a := by dsimp [W]; infer_instance
  obtain ⟨M, ⟨eV⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE V b
  obtain ⟨N, ⟨eW⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE W a
  let p : E ⟶ (singleFunctor C b).obj M := (t.truncGEπ b).app E ≫ eV.hom
  let q : (singleFunctor C a).obj N ⟶ E := eW.inv ≫ (t.truncLEι a).app E
  have hp : IsIso ((homologyFunctor C b).map p) := by
    have := DerivedCategory.isIso_homologyMap_truncGEπ_app b b le_rfl E
    rw [Functor.map_comp]
    infer_instance
  have hq : IsIso ((homologyFunctor C a).map q) := by
    have := DerivedCategory.isIso_homologyMap_truncLEι_app a a le_rfl E
    rw [Functor.map_comp]
    infer_instance
  let α := asIso ((homologyFunctor C b).map p) ≪≫ (singleFunctorCompHomologyFunctorIso C b).app M
  let β := ((singleFunctorCompHomologyFunctorIso C a).app N).symm ≪≫
    asIso ((homologyFunctor C a).map q)
  let s := ((singleFunctors C).shiftIso (a - b) b a (by lia)).app N
  refine ⟨p ≫ (singleFunctor C b).map (α.inv ≫ f ≫ β.inv) ≫ s.inv ≫ q⟦a - b⟧', fun h ↦ hf ?_⟩
  have := isIso_homologyFunctor_map_shift q (n := a - b) (b := b) (by lia) hq
  have h0 : (homologyFunctor C b).map ((singleFunctor C b).map (α.inv ≫ f ≫ β.inv)) = 0 := by
    have := congrArg (homologyFunctor C b).map h
    simpa only [Functor.map_comp, Functor.map_zero, Preadditive.IsIso.comp_left_eq_zero,
      Preadditive.IsIso.comp_right_eq_zero] using this
  simpa using eq_zero_of_homologyFunctor_map_singleFunctor_map b h0

/-- Let $E$ be an object of $D(\mathcal{A})$ with cohomology in the degrees $a, \dots, b$, without
nonzero morphisms $E \to E[i]$ for $i < 0$ and whose endomorphism ring is a field. If a nonzero
object $\kappa$ is a quotient of $H^b(E)$ and a subobject of $H^a(E)$, then $E \cong \kappa[-b]$. -/
theorem nonempty_iso_singleFunctor_obj_of_isField_end (E : DerivedCategory C) (a b : ℤ) [E.IsGE a]
    [E.IsLE b] (hab : a ≤ b) (hneg : ∀ i : ℤ, i < 0 → ∀ g : E ⟶ E⟦i⟧, g = 0)
    (hEnd : IsField (End E)) {κ : C} (hκ : ¬ IsZero κ) (p : (homologyFunctor C b).obj E ⟶ κ) [Epi p]
    (i : κ ⟶ (homologyFunctor C a).obj E) [Mono i] :
    Nonempty (E ≅ (singleFunctor C b).obj κ) := by
  have hpi : p ≫ i ≠ 0 := fun h ↦ hκ ((IsZero.iff_id_eq_zero _).2 (by
    rw [← cancel_epi p, ← cancel_mono i]
    simpa using h))
  obtain rfl : a = b := by
    by_contra hne
    obtain ⟨g, hg⟩ := exists_hom_shift_ne_zero_of_homology E a b (p ≫ i) hpi
    exact hg (hneg _ (by lia) g)
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE E a
  let c : (homologyFunctor C a).obj E ≅ M :=
    (homologyFunctor C a).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso C a).app M
  let g : End E := .of (e.hom ≫ (singleFunctor C a).map (c.inv ≫ (p ≫ i) ≫ c.hom) ≫ e.inv)
  have hg : g ≠ 0 := fun h ↦ hpi (by
    have h0 : e.hom ≫ (singleFunctor C a).map (c.inv ≫ (p ≫ i) ≫ c.hom) ≫ e.inv = 0 :=
      congrArg End.asHom h
    have h1 : (singleFunctor C a).map (c.inv ≫ (p ≫ i) ≫ c.hom) = (singleFunctor C a).map 0 := by
      simpa only [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero,
        Functor.map_zero] using h0
    simpa only [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero]
      using (singleFunctor C a).map_injective h1)
  obtain ⟨g', hg'⟩ := hEnd.mul_inv_cancel hg
  have : IsIso g.asHom := (isUnit_iff_isIso g).1
    ⟨⟨g, g', hg', (hEnd.mul_comm _ _).trans hg'⟩, rfl⟩
  have h2 : IsIso (c.inv ≫ (p ≫ i) ≫ c.hom) := by
    have : IsIso (e.hom ≫ (singleFunctor C a).map (c.inv ≫ (p ≫ i) ≫ c.hom) ≫ e.inv) := this
    rw [isIso_comp_left_iff, isIso_comp_right_iff] at this
    exact isIso_of_reflects_iso _ (singleFunctor C a)
  rw [isIso_comp_left_iff, isIso_comp_right_iff] at h2
  have : Mono p := mono_of_mono p i
  have : IsIso p := isIso_of_mono_of_epi p
  exact ⟨e ≪≫ (singleFunctor C a).mapIso (c.symm ≪≫ asIso p)⟩

end DerivedCategory
