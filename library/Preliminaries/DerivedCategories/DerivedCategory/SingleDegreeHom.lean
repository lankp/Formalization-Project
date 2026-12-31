/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/SingleDegreeHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

/-
Copyright (c) 2026 AxiomMath. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Morphisms between objects with cohomology in one degree

## Main results

* `DerivedCategory.bijective_homologyFunctor_map`: for objects `Y`, `Z` of the derived category with
  cohomology only in degree `a`, the map `Hom(Y, Z) → Hom(H^a(Y), H^a(Z))` is a bijection.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  DerivedCategory.TStructure

universe w v u v' u'

namespace DerivedCategory

variable {𝒜 : Type u'} [Category.{v'} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

/-- If a functor `F` is bijective on the morphisms `Y' ⟶ Z'`, then it is bijective on the morphisms
`Y ⟶ Z` for `Y ≅ Y'` and `Z ≅ Z'`. -/
theorem bijective_map_of_iso {C : Type u} [Category.{v} C] {D : Type u'}
    [Category.{v'} D] (F : C ⥤ D) {Y Y' Z Z' : C} (eY : Y ≅ Y') (eZ : Z ≅ Z')
    (h : Function.Bijective (fun f : Y' ⟶ Z' ↦ F.map f)) :
    Function.Bijective (fun f : Y ⟶ Z ↦ F.map f) := by
  have h' : (fun f : Y ⟶ Z ↦ F.map f) = (Iso.homCongr (F.mapIso eY) (F.mapIso eZ)).symm ∘
      (fun f : Y' ⟶ Z' ↦ F.map f) ∘ Iso.homCongr eY eZ := by
    ext f
    simp only [Function.comp_apply, Iso.homCongr_apply, Iso.homCongr_symm, Iso.symm_hom,
      Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv, ← F.map_comp, Category.assoc,
      Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id]
  rw [h']
  exact (Equiv.bijective _).comp (h.comp (Equiv.bijective _))

/-- For objects `Y`, `Z` with cohomology only in degree `a`, the map `Hom(Y, Z) → Hom(H^a(Y),
H^a(Z))` is a bijection. -/
theorem bijective_homologyFunctor_map (a : ℤ) (Y Z : DerivedCategory 𝒜)
    (hY : t.IsLE Y a) (hY' : t.IsGE Y a) (hZ : t.IsLE Z a) (hZ' : t.IsGE Z a) :
    Function.Bijective (fun f : Y ⟶ Z ↦ (homologyFunctor 𝒜 a).map f) := by
  obtain ⟨Y₀, ⟨eY⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Y a
  obtain ⟨Z₀, ⟨eZ⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Z a
  refine bijective_map_of_iso _ eY eZ ?_
  set ε := singleFunctorCompHomologyFunctorIso 𝒜 a with hε
  have key : ∀ {P Q : 𝒜} (g : P ⟶ Q), (homologyFunctor 𝒜 a).map ((singleFunctor 𝒜 a).map g) =
      ε.hom.app P ≫ g ≫ ε.inv.app Q := by
    intro P Q g
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (ε.app Q)).2 (ε.hom.naturality g)
  refine ⟨fun f g hfg ↦ ?_, fun m ↦ ?_⟩
  · obtain ⟨f', rfl⟩ := (singleFunctor 𝒜 a).map_surjective f
    obtain ⟨g', rfl⟩ := (singleFunctor 𝒜 a).map_surjective g
    simp only [key] at hfg
    exact congrArg _ ((cancel_mono (ε.inv.app Z₀)).mp ((cancel_epi (ε.hom.app Y₀)).mp hfg))
  · refine ⟨(singleFunctor 𝒜 a).map (ε.inv.app Y₀ ≫ m ≫ ε.hom.app Z₀), ?_⟩
    dsimp only
    rw [key]
    simp

end DerivedCategory

end
