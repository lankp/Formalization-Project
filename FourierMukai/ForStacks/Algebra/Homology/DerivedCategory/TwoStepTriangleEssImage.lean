/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.TwoStepTriangleExactFunctor
import StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveCorepresents

/-!
# The truncation triangle of a complex in the image of a full exact functor

Let `F` be a full exact functor between abelian categories, `P` a projective object and `X` a
complex with cohomology in the degrees `-1` and `0` only, with `H⁰(X) ≅ F(P)`.  If `X` is isomorphic
to the image under `F` of a complex, the truncation triangle of `X` splits.

## Main results

* `CategoryTheory.Functor.exists_section_twoStepTriangle_of_iso_mapDerivedCategory`
-/

open CategoryTheory Category DerivedCategory

namespace CategoryTheory.Functor

variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] [Abelian C₁] [Abelian C₂]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂] (F : C₁ ⥤ C₂) [F.Additive]
  [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]

/-- The diagram chase in the proof of `exists_section_twoStepTriangle_of_iso_mapDerivedCategory`. -/
private lemma exists_section_diagram {𝒟 : Type*} [Category* 𝒟] {S B K' X' Q V W : 𝒟} (ji : S ⟶ B)
    (jh : B ⟶ S) (df : B ⟶ K') (ei : K' ⟶ X') (eh : X' ⟶ K') (m : X' ⟶ S) (s : S ⟶ Q) (r₁ : B ⟶ V)
    (r₂ : K' ⟶ W) [Mono r₂] (t : V ⟶ Q) (g : Q ⟶ W) (h : X' ⟶ Q) (h' : Q ⟶ X') (w₁ : ji ≫ jh = 𝟙 S)
    (w₂ : eh ≫ ei = 𝟙 X') (w₃ : h' ≫ h = 𝟙 Q) (w₄ : g = h' ≫ eh ≫ r₂) (w₅ : df ≫ r₂ = r₁ ≫ t ≫ g)
    (w₆ : jh ≫ s = r₁ ≫ t) (w₇ : m ≫ s = h) : (ji ≫ df ≫ ei ≫ m) ≫ s = 𝟙 S ≫ s := by
  have w₈ : df = jh ≫ s ≫ h' ≫ eh := by
    rw [← cancel_mono r₂, w₅, w₄, ← reassoc_of% w₆]
    simp only [assoc]
  simp only [w₈, assoc, w₇, reassoc_of% w₁, reassoc_of% w₂, w₃, comp_id, id_comp]

/-- Let `F` be a full exact functor and `P` a projective object.  If a complex `X` with cohomology
in the degrees `-1` and `0` only, with `H⁰(X) ≅ F(P)`, is isomorphic to the image of a complex
under `F`, the morphism `X ⟶ H⁰(X)` of its truncation triangle has a section.  This rests on
AxiomMath's `bijective_homologyFromSingle_of_projective`. -/
theorem exists_section_twoStepTriangle_of_iso_mapDerivedCategory [F.Full] {P : C₁} [Projective P]
    {X : DerivedCategory C₂} [X.IsLE 0] [X.IsGE (-1)] {A₁ : C₂}
    (h₀ : (homologyFunctor C₂ 0).obj X ≅ F.obj P) (h₁ : (homologyFunctor C₂ (-1)).obj X ≅ A₁)
    {K : DerivedCategory C₁} (e : X ≅ F.mapDerivedCategory.obj K) :
    ∃ s : (singleFunctor C₂ 0).obj (F.obj P) ⟶ X, s ≫ (twoStepTriangle X h₀ h₁).mor₂ = 𝟙 _ := by
  let D := F.mapDerivedCategory
  let σ := singleFunctorCompHomologyFunctorIso C₁ 0
  let σ' := singleFunctorCompHomologyFunctorIso C₂ 0
  let ρ := F.mapDerivedCategoryHomologyIso 0
  let j := (F.mapDerivedCategorySingleFunctor 0).app P
  let g : P ⟶ (homologyFunctor C₁ 0).obj K :=
    F.preimage (h₀.inv ≫ (homologyFunctor C₂ 0).map e.hom ≫ ρ.hom.app K)
  have hg : F.map g = h₀.inv ≫ (homologyFunctor C₂ 0).map e.hom ≫ ρ.hom.app K := F.map_preimage _
  obtain ⟨f, hf⟩ := (bijective_homologyFromSingle_of_projective P K 0).2 g
  have hf' : (homologyFunctor C₁ 0).map f = σ.hom.app P ≫ g := by
    rw [← hf]
    exact (Iso.hom_inv_id_app_assoc σ P _).symm
  let m : X ⟶ (singleFunctor C₂ 0).obj (F.obj P) := (twoStepTriangle X h₀ h₁).mor₂
  let H := homologyFunctor C₂ 0
  have n₁ : (homologyFunctor C₂ 0).map (D.map f) ≫ ρ.hom.app K =
      ρ.hom.app _ ≫ F.map ((homologyFunctor C₁ 0).map f) := ρ.hom.naturality f
  have n₂ : (homologyFunctor C₂ 0).map j.hom ≫ σ'.hom.app (F.obj P) =
      ρ.hom.app _ ≫ F.map (σ.hom.app P) :=
    F.homologyFunctor_map_mapDerivedCategorySingleFunctor_hom_app 0 P
  have n₃ : H.map m ≫ σ'.hom.app (F.obj P) = h₀.hom :=
    homologyFunctor_map_twoStepTriangle_mor₂ X h₀ h₁
  have key : H.map ((j.inv ≫ D.map f ≫ e.inv) ≫ m) = H.map (𝟙 _) := by
    rw [← cancel_mono (σ'.hom.app (F.obj P)), H.map_comp, H.map_comp, H.map_comp, H.map_id, assoc,
      assoc, assoc, ← assoc (H.map e.inv), ← assoc (H.map (D.map f)), ← assoc (H.map j.inv)]
    refine exists_section_diagram (H.map j.inv) (H.map j.hom) (H.map (D.map f)) (H.map e.inv)
      (H.map e.hom) (H.map m) (σ'.hom.app (F.obj P)) (ρ.hom.app _) (ρ.hom.app K)
      (F.map (σ.hom.app P)) (F.map g) h₀.hom h₀.inv ?_ ?_ h₀.inv_hom_id hg ?_ n₂ n₃
    · rw [← H.map_comp, j.inv_hom_id, H.map_id]
    · rw [← H.map_comp, e.hom_inv_id, H.map_id]
    · rw [← F.map_comp, ← hf']
      exact n₁
  exact ⟨j.inv ≫ D.map f ≫ e.inv, hom_ext_of_homologyFunctor_map
    (X := (singleFunctor C₂ 0).obj (F.obj P)) (Y := (singleFunctor C₂ 0).obj (F.obj P)) 0 key⟩

end CategoryTheory.Functor
