/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/SingleDegreeHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

/-
Copyright (c) 2026 AxiomMath. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Cohomology computes the morphisms between objects in a single degree

For objects of `D(𝒜)` concentrated in the degree `a`, the functor `H^a` is a bijection on
morphisms, so such a system of objects is naturally the `singleFunctor` of its cohomology there.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  DerivedCategory.TStructure

universe w v u v' u'

namespace DerivedCategory

variable {𝒜 : Type u'} [Category.{v'} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

/-- Bijectivity of `F` on a `Hom` group is invariant under isomorphisms of the two objects. -/
public theorem bijective_map_of_iso {C : Type u} [Category.{v} C] {D : Type u'}
    [Category.{v'} D] (F : C ⥤ D) {Y Y' Z Z' : C} (eY : Y ≅ Y') (eZ : Z ≅ Z')
    (h : Function.Bijective (fun f : Y' ⟶ Z' => F.map f)) :
    Function.Bijective (fun f : Y ⟶ Z => F.map f) := by
  refine ⟨fun f₁ f₂ hf => ?_, fun m => ?_⟩
  · have h' : F.map (eY.inv ≫ f₁ ≫ eZ.hom) = F.map (eY.inv ≫ f₂ ≫ eZ.hom) := by
      simp only [Functor.map_comp]
      rw [show F.map f₁ = F.map f₂ from hf]
    have h'' := h.injective h'
    exact (cancel_mono eZ.hom).mp ((cancel_epi eY.inv).mp h'')
  · obtain ⟨f, hf⟩ := h.surjective (F.map eY.inv ≫ m ≫ F.map eZ.hom)
    dsimp only at hf
    refine ⟨eY.hom ≫ f ≫ eZ.inv, ?_⟩
    dsimp only
    rw [Functor.map_comp, Functor.map_comp, hf]
    simp [← Functor.map_comp]

/-- `H^a` computes the morphisms between two objects concentrated in degree `a`. -/
public theorem bijective_homologyFunctor_map (a : ℤ) (Y Z : DerivedCategory 𝒜)
    (hY : t.IsLE Y a) (hY' : t.IsGE Y a) (hZ : t.IsLE Z a) (hZ' : t.IsGE Z a) :
    Function.Bijective (fun f : Y ⟶ Z => (homologyFunctor 𝒜 a).map f) := by
  have := hY; have := hY'; have := hZ; have := hZ'
  obtain ⟨Y₀, ⟨eY⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Y a
  obtain ⟨Z₀, ⟨eZ⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Z a
  refine bijective_map_of_iso _ eY eZ ?_
  set ε := singleFunctorCompHomologyFunctorIso 𝒜 a with hε
  have key : ∀ {P Q : 𝒜} (g : P ⟶ Q), (homologyFunctor 𝒜 a).map ((singleFunctor 𝒜 a).map g) =
      ε.hom.app P ≫ g ≫ ε.inv.app Q := by
    intro P Q g
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (ε.app Q)).2 (ε.hom.naturality g)
  refine ⟨fun f g hfg => ?_, fun m => ?_⟩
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
