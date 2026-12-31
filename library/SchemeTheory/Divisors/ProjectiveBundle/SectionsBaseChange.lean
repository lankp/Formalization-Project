/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/SectionsBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Coherence of iterated pullbacks along a section

Let `σ` be a section of `π : P ⟶ Y` and `σ'` a section of `π' : P' ⟶ X`, compatible with morphisms
`g : X ⟶ Y` and `b : P' ⟶ P`. The two identifications of `g^*M` with the pullback of `M` along `X ⟶
P' ⟶ P ⟶ Y` agree.

## Main results

* `DCAG.Modules.pullbackComp_congr_assoc`: associativity of the comparison of iterated pullbacks.
* `DCAG.Modules.sectionSquare_coherence`, `DCAG.Modules.sectionSquare_coherence_inv`: the
  identifications agree.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01O3](https://stacks.math.columbia.edu/tag/01O3)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace DCAG.Modules

variable {A B C D : Scheme.{u}}

/-- The comparison isomorphisms of iterated pullbacks are associative, with names for the
composites. -/
theorem pullbackComp_congr_assoc (f : A ⟶ B) (h : B ⟶ C) (k : C ⟶ D)
    (c : A ⟶ C) (hc : f ≫ h = c) (d : B ⟶ D) (hd : h ≫ k = d) (e : A ⟶ D)
    (he : c ≫ k = e) (M : D.Modules) :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp h k).hom.app M ≫
          (Scheme.Modules.pullbackCongr hd).hom.app M) ≫
        (Scheme.Modules.pullbackComp f d).hom.app M ≫
        (Scheme.Modules.pullbackCongr
          (show f ≫ d = e by rw [← hd, ← hc, Category.assoc] at *; exact he)).hom.app M =
      ((Scheme.Modules.pullbackComp f h).hom.app ((Scheme.Modules.pullback k).obj M) ≫
          (Scheme.Modules.pullbackCongr hc).hom.app ((Scheme.Modules.pullback k).obj M)) ≫
        ((Scheme.Modules.pullbackComp c k).hom.app M ≫
          (Scheme.Modules.pullbackCongr he).hom.app M) := by
  subst hc hd he
  have key := NatTrans.congr_app
    (Scheme.Modules.pseudofunctor_associativity (f := f) (g := h) (h := k)) M
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp, eqToHom_app] at key
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_refl]
  rw [← key]
  simp

section Coherence

variable {X Y P P' : Scheme.{u}} (g : X ⟶ Y) (σ : Y ⟶ P) (π : P ⟶ Y) (σ' : X ⟶ P')
  (π' : P' ⟶ X) (b : P' ⟶ P)

/-- The comparison of `g^*` after the pullback along the identity of `Y` with `g^*`. -/
private lemma pullback_map_pullbackId_hom_app {X Y : Scheme.{u}} (g : X ⟶ Y) (M : Y.Modules) :
    (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackId Y).hom.app M) =
      (Scheme.Modules.pullbackComp g (𝟙 Y)).hom.app M ≫ eqToHom (by simp) := by
  have h := NatTrans.congr_app (Scheme.Modules.pseudofunctor_left_unitality (f := g)) M
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    eqToHom_app] at h
  rw [← h]
  simp

/-- The comparison of the pullback along the identity of `X` after `g^*` with `g^*`. -/
private lemma pullbackId_hom_app_pullback_obj {X Y : Scheme.{u}} (g : X ⟶ Y) (M : Y.Modules) :
    (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback g).obj M) =
      (Scheme.Modules.pullbackComp (𝟙 X) g).hom.app M ≫ eqToHom (by simp) := by
  have h := NatTrans.congr_app (Scheme.Modules.pseudofunctor_right_unitality (f := g)) M
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    eqToHom_app] at h
  rw [← h]
  simp

/-- Let `σ` and `σ'` be sections of `π` and `π'` with `σ' ≫ b = g ≫ σ` and `b ≫ π = π' ≫ g`. The
morphisms from `g^*σ^*π^*M` to `g^*M` by way of `σ'` and by way of `σ` agree. -/
theorem sectionSquare_coherence (hσ : σ ≫ π = 𝟙 Y) (hσ' : σ' ≫ π' = 𝟙 X)
    (hb : b ≫ π = π' ≫ g) (hbc : σ' ≫ b = g ≫ σ) (M : Y.Modules) :
    (Scheme.Modules.pullbackComp g σ).hom.app ((Scheme.Modules.pullback π).obj M) ≫
        (Scheme.Modules.pullbackCongr hbc).inv.app ((Scheme.Modules.pullback π).obj M) ≫
        (Scheme.Modules.pullbackComp σ' b).inv.app ((Scheme.Modules.pullback π).obj M) ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackComp b π).hom.app M) ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackCongr hb).hom.app M) ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackComp π' g).inv.app M) ≫
        (Scheme.Modules.pullbackComp σ' π').hom.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackCongr hσ').hom.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback g).obj M) =
      (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackComp σ π).hom.app M) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackCongr hσ).hom.app M) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackId Y).hom.app M) := by
  have he : (g ≫ σ) ≫ π = g := by rw [Category.assoc, hσ, Category.comp_id]
  have h1 := pullbackComp_congr_assoc g σ π (g ≫ σ) rfl (𝟙 Y) hσ g he M
  have h2 := pullbackComp_congr_assoc σ' b π (g ≫ σ) hbc (π' ≫ g) hb g he M
  have h3 := pullbackComp_congr_assoc σ' π' g (𝟙 X) hσ' (π' ≫ g) rfl g (Category.id_comp g) M
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_refl,
    Functor.map_comp, Category.assoc] at h1 h2 h3 ⊢
  rw [pullback_map_pullbackId_hom_app, pullbackId_hom_app_pullback_obj, h1, ← h3]
  simp only [NatTrans.id_app]
  have cancel : ∀ {W : X.Modules}
      (t : (Scheme.Modules.pullback σ').obj ((Scheme.Modules.pullback (π' ≫ g)).obj M) ⟶ W),
      (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackComp π' g).inv.app M) ≫
          (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackComp π' g).hom.app M) ≫
          (Scheme.Modules.pullback σ').map
            (𝟙 ((Scheme.Modules.pullback (π' ≫ g)).obj M)) ≫ t = t := by
    intro W t
    rw [(Scheme.Modules.pullback σ').map_id, Category.id_comp, ← Functor.map_comp_assoc,
      Iso.inv_hom_id_app, (Scheme.Modules.pullback σ').map_id, Category.id_comp]
  rw [cancel, h2]
  simp

/-- The statement of `sectionSquare_coherence` for the inverse morphisms from `g^*M` to
`g^*σ^*π^*M`. -/
theorem sectionSquare_coherence_inv (hσ : σ ≫ π = 𝟙 Y) (hσ' : σ' ≫ π' = 𝟙 X)
    (hb : b ≫ π = π' ≫ g) (hbc : σ' ≫ b = g ≫ σ) (M : Y.Modules) :
    (Scheme.Modules.pullbackId X).inv.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackCongr hσ').inv.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackComp σ' π').inv.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackComp π' g).hom.app M) ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackCongr hb).inv.app M) ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackComp b π).inv.app M) ≫
        (Scheme.Modules.pullbackComp σ' b).hom.app ((Scheme.Modules.pullback π).obj M) ≫
        (Scheme.Modules.pullbackCongr hbc).hom.app ((Scheme.Modules.pullback π).obj M) ≫
        (Scheme.Modules.pullbackComp g σ).inv.app ((Scheme.Modules.pullback π).obj M) =
      (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackId Y).inv.app M) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackCongr hσ).inv.app M) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackComp σ π).inv.app M) := by
  have h := IsIso.inv_eq_inv.2 (sectionSquare_coherence g σ π σ' π' b hσ hσ' hb hbc M)
  simpa only [IsIso.inv_comp, Category.assoc, ← Functor.map_inv, NatIso.inv_inv_app,
    NatIso.inv_hom_app] using h

end Coherence

end DCAG.Modules

end
