/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AffineHomEtaleDatum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# The descent datum of a representable morphism of presheaves

Let `f : X ⟶ Y` be a morphism of presheaves on the big fppf site of `S`, `a` a scheme with a
morphism to `Y`, and `q : c ⟶ a` a morphism of schemes.

## Main definitions

* `AlgebraicGeometry.Scheme.appTopIso`: the isomorphism of rings of global sections of isomorphic
  schemes.
* `AlgebraicGeometry.Space.descentObjIso`: the scheme that represents the base change of `f` to `c`.

## Main results

* `AlgebraicGeometry.Space.exists_descentIso_of_isPullback`: the base changes along two morphisms to
  `c` with the same composite to `a` are isomorphic.
* `AlgebraicGeometry.Space.exists_descentDatum_of_isPullback`: if the base change of `f` to `c` is
  representable, then the scheme that represents it has a descent datum relative to `q`.

## References

* [Stacks Project, Tag 0245](https://stacks.math.columbia.edu/tag/0245)
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct CommRingCat

namespace AlgebraicGeometry

/-! ### The transition isomorphism of an algebra descent datum -/

/-- The isomorphism of rings of global sections of isomorphic schemes. -/
noncomputable def Scheme.appTopIso {X Y : Scheme.{u}} (e : X ≅ Y) : Γ(X, ⊤) ≅ Γ(Y, ⊤) where
  hom := e.inv.appTop
  inv := e.hom.appTop
  hom_inv_id := by rw [← Scheme.Hom.comp_appTop, e.hom_inv_id]; simp
  inv_hom_id := by rw [← Scheme.Hom.comp_appTop, e.inv_hom_id]; simp

/-! ### The scheme-level descent datum of a presheaf-level one -/

namespace Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    {a c : BigFppfOver B S hS} {h : yoneda.obj a ⟶ Y} {q : c ⟶ a}
    {A₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m : A₀ ⟶ X} {r : A₀ ⟶ yoneda.obj c}

/-- A presheaf that is representable over `c` is represented by a scheme. -/
noncomputable def descentObjIso (hrep : yoneda.relativelyRepresentable r) :
    A₀ ≅ yoneda.obj (hrep.pullback (𝟙 (yoneda.obj c))) :=
  (IsPullback.id_horiz r).isoIsPullback A₀ (yoneda.obj c) (hrep.isPullback (𝟙 _))

/-- The isomorphism `descentObjIso` lies over `c`. -/
@[simp]
lemma descentObjIso_hom_comp (hrep : yoneda.relativelyRepresentable r) :
    (descentObjIso hrep).hom ≫ yoneda.map (hrep.snd (𝟙 (yoneda.obj c))) = r :=
  (IsPullback.id_horiz r).isoIsPullback_hom_snd _ _ (hrep.isPullback (𝟙 _))

/-- The base change of a presheaf representable over `c` along `g : d ⟶ c` is represented by the
fibre product with `d`. -/
theorem isPullback_descentBaseChange (hrep : yoneda.relativelyRepresentable r)
    {d : BigFppfOver B S hS} (g : d ⟶ c) :
    IsPullback (yoneda.preimage (hrep.fst (yoneda.map g) ≫ (descentObjIso hrep).hom))
      (hrep.snd (yoneda.map g)) (hrep.snd (𝟙 (yoneda.obj c))) g := by
  have sq2 : IsPullback (descentObjIso hrep).hom r
      (yoneda.map (hrep.snd (𝟙 (yoneda.obj c)))) (𝟙 (yoneda.obj c)) :=
    IsPullback.of_horiz_isIso ⟨by rw [descentObjIso_hom_comp, Category.comp_id]⟩
  have hp := (hrep.isPullback (yoneda.map g)).paste_horiz sq2
  rw [Category.comp_id] at hp
  refine IsPullback.of_map_of_faithful yoneda ?_
  rwa [Functor.map_preimage]

/-- Let the base change of `f` to `c` be representable, and let `g₁, g₂ : d ⟶ c` have the same
composite to `a`. The base changes along `g₁` and `g₂` are isomorphic over `d`. -/
theorem exists_descentIso_of_isPullback (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hrep : yoneda.relativelyRepresentable r)
    {d : BigFppfOver B S hS} (g₁ g₂ : d ⟶ c) (hg : g₁ ≫ q = g₂ ≫ q) :
    ∃ φ : hrep.pullback (yoneda.map g₁) ≅ hrep.pullback (yoneda.map g₂),
      φ.hom ≫ hrep.snd (yoneda.map g₂) = hrep.snd (yoneda.map g₁) := by
  have big : ∀ g : d ⟶ c,
      IsPullback (hrep.fst (yoneda.map g) ≫ m)
        (yoneda.map (hrep.snd (yoneda.map g))) f (yoneda.map g ≫ yoneda.map q ≫ h) :=
    fun g ↦ (hrep.isPullback (yoneda.map g)).paste_horiz sq
  have hcond : yoneda.map g₁ ≫ yoneda.map q ≫ h = yoneda.map g₂ ≫ yoneda.map q ≫ h := by
    rw [← Category.assoc, ← Functor.map_comp, hg, Functor.map_comp, Category.assoc]
  have e1 : IsPullback (hrep.fst (yoneda.map g₁) ≫ m)
      (yoneda.map (hrep.snd (yoneda.map g₁))) f (yoneda.map g₂ ≫ yoneda.map q ≫ h) :=
    hcond ▸ big g₁
  set θ := e1.isoIsPullback X (yoneda.obj d) (big g₂) with hθ
  have hθs : θ.hom ≫ yoneda.map (hrep.snd (yoneda.map g₂))
      = yoneda.map (hrep.snd (yoneda.map g₁)) := e1.isoIsPullback_hom_snd _ _ (big g₂)
  set pre := yoneda.preimage θ.hom with hpre
  have hmap : yoneda.map pre = θ.hom := yoneda.map_preimage _
  have hiso : IsIso pre := by
    have h' : IsIso (yoneda.map pre) := by rw [hmap]; infer_instance
    exact isIso_of_reflects_iso _ yoneda
  refine ⟨asIso pre, yoneda.map_injective ?_⟩
  rw [Functor.map_comp, asIso_hom, hmap, hθs]

/-- Let the base change of `f` to `c` be representable by morphisms with `P`. Then it is represented
by a morphism `v ⟶ c` with `P` and with an isomorphism of `v ×[a] c` and `c ×[a] v` over
`c ×[a] c`. -/
theorem exists_descentDatum_of_isPullback {P : MorphismProperty Scheme.{u}}
    (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hr : (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf r) :
    ∃ (v : BigFppfOver B S hS) (w : v ⟶ c) (e : A₀ ≅ yoneda.obj v),
      P ((BigFppfOver.toScheme B S hS).map w) ∧
      e.hom ≫ yoneda.map w = r ∧
      ∃ (P₁ P₂ : BigFppfOver B S hS) (π₁ : P₁ ⟶ v) (π₂ : P₁ ⟶ c)
        (ρ₁ : P₂ ⟶ c) (ρ₂ : P₂ ⟶ v) (φ : P₁ ≅ P₂),
        IsPullback π₁ π₂ (w ≫ q) q ∧ IsPullback ρ₁ ρ₂ q (w ≫ q) ∧
        φ.hom ≫ ρ₁ = π₁ ≫ w ∧ φ.hom ≫ ρ₂ ≫ w = π₂ := by
  have hrep := hr.rep
  have hsq : IsPullback (pullback.fst q q) (pullback.snd q q) q q := IsPullback.of_hasPullback q q
  have b₁ := isPullback_descentBaseChange hrep (pullback.fst q q)
  have b₂ := isPullback_descentBaseChange hrep (pullback.snd q q)
  obtain ⟨φ, hφ⟩ := exists_descentIso_of_isPullback sq hrep (pullback.fst q q)
    (pullback.snd q q) pullback.condition
  refine ⟨_, hrep.snd (𝟙 (yoneda.obj c)), descentObjIso hrep,
    hr.property_snd (𝟙 (yoneda.obj c)), descentObjIso_hom_comp hrep,
    _, _, _, _, _, _, φ, (b₁.flip.paste_horiz hsq.flip).flip, b₂.flip.paste_horiz hsq, ?_, ?_⟩
  · rw [← Category.assoc, hφ, b₁.w]
  · rw [b₂.w, ← Category.assoc, hφ]

end Space

end AlgebraicGeometry
