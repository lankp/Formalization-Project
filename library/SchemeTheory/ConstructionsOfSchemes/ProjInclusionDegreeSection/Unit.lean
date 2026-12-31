/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjInclusionDegreeSection/Unit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Pulled back global sections

A global section of a sheaf of modules `M` on `Y` has an image in the global sections of `f^* M`, by
the unit of the adjunction of pullback and pushforward. This operation is compatible with morphisms
of modules and with the isomorphisms for the identity, for composites and for equal morphisms.

## Main definitions

* `pullbackSection`: the image of a global section in the global sections of the pullback.

## Main results

* `pullback_map_pullbackSection`: naturality in the module.
* `pullback_map_comp_pullbackSection`: compatibility with a morphism `P^* M ⟶ N` defined by a
  morphism over a scheme through which both factor.
* `pullbackId_hom_pullbackSection`, `pullbackComp_inv_pullbackSection`,
  `pullbackComp_hom_pullbackSection`, `pullbackCongr_hom_pullbackSection`,
  `pullbackCongr_inv_pullbackSection`: compatibility with the isomorphisms of pullbacks.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

namespace DCAG.AlgebraicGeometry.PullbackUnit

universe u v w uc vc

variable {X Y Z : Scheme.{u}}

/-- The two components of a natural isomorphism of functors to sheaves of modules are inverse to
each other on sections. -/
theorem natIso_hom_inv_app {C : Type*} [Category C] {W : Scheme.{u}}
    {F G : C ⥤ W.Modules} (ε : F ≅ G) (c : C) (V : W.Opens) (x : (G.obj c).val.obj (op V)) :
    (ε.hom.app c).val.app (op V) ((ε.inv.app c).val.app (op V) x) = x :=
  congrArg (fun ρ : G ⟶ G ↦ (ρ.app c).val.app (op V) x) ε.inv_hom_id

/-- Equal morphisms of sheaves of modules are equal on sections. -/
theorem val_app_congr {C : Type uc} [Category.{vc} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} {M N : SheafOfModules.{v} R} {a b : M ⟶ N} (hab : a = b)
    (V : Cᵒᵖ) (s : (M.val.obj V : Type v)) : a.val.app V s = b.val.app V s := by
  subst hab
  rfl

/-- If `a` carries the section `x` to `y`, then `a ≫ b` carries `x` to the image of `y` under `b`.
-/
theorem comp_app_of {W : Scheme.{u}} {M₀ M₁ M₂ : W.Modules} (a : M₀ ⟶ M₁) (b : M₁ ⟶ M₂)
    (V : W.Opens) {x : M₀.val.obj (op V)} {y : M₁.val.obj (op V)}
    (he : a.val.app (op V) x = y) :
    (a ≫ b).val.app (op V) x = b.val.app (op V) y :=
  congrArg (b.val.app (op V)) he

/-- The image of a global section of `M` in the global sections of `f^* M`, under the unit of the
adjunction of pullback and pushforward. -/
def pullbackSection (f : X ⟶ Y) (M : Y.Modules) (s : M.val.obj (op ⊤)) :
    ((Scheme.Modules.pullback f).obj M).val.obj (op ⊤) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op ⊤) s

/-- The pullback of a morphism of modules carries the pullback of a section to the pullback of its
image. -/
theorem pullback_map_pullbackSection (f : X ⟶ Y) {M N : Y.Modules} (φ : M ⟶ N)
    (s : M.val.obj (op ⊤)) :
    ((Scheme.Modules.pullback f).map φ).val.app (op ⊤) (pullbackSection f M s) =
      pullbackSection f N (φ.val.app (op ⊤) s) :=
  val_app_congr ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality φ).symm _ s

/-- The isomorphism of the pullbacks along equal morphisms `f` and `g` carries the pullback of a
section along `f` to that along `g`. -/
theorem pullbackCongr_hom_pullbackSection {f g : X ⟶ Y} (hf : f = g) (M : Y.Modules)
    (s : M.val.obj (op ⊤)) :
    ((Scheme.Modules.pullbackCongr hf).hom.app M).val.app (op ⊤) (pullbackSection f M s) =
      pullbackSection g M s := by
  subst hf
  rfl

/-- The inverse of the isomorphism of the pullbacks along equal morphisms `f` and `g` carries the
pullback of a section along `g` to that along `f`. -/
theorem pullbackCongr_inv_pullbackSection {f g : X ⟶ Y} (hf : f = g) (M : Y.Modules)
    (s : M.val.obj (op ⊤)) :
    ((Scheme.Modules.pullbackCongr hf).inv.app M).val.app (op ⊤) (pullbackSection g M s) =
      pullbackSection f M s := by
  subst hf
  rfl

/-- The isomorphism of the pullback along the identity with the identity functor carries the
pullback of a section to the section. -/
theorem pullbackId_hom_pullbackSection (W : Scheme.{u}) (M : W.Modules)
    (s : M.val.obj (op ⊤)) :
    ((Scheme.Modules.pullbackId W).hom.app M).val.app (op ⊤) (pullbackSection (𝟙 W) M s) = s := by
  have h := unit_conjugateEquiv (Adjunction.id)
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 W))
    (Scheme.Modules.pullbackId W).hom M
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at h
  exact (val_app_congr h _ s).symm

/-- The inverse of `pullbackComp` carries the pullback of a section along `f ≫ g` to its pullback
along `g` and then along `f`. -/
theorem pullbackComp_inv_pullbackSection (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules)
    (s : M.val.obj (op ⊤)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).val.app (op ⊤)
        (pullbackSection (f ≫ g) M s) =
      pullbackSection f ((Scheme.Modules.pullback g).obj M) (pullbackSection g M s) := by
  have h := unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Scheme.Modules.pullbackComp f g).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at h
  exact (val_app_congr h _ s).symm

/-- The isomorphism `pullbackComp` carries the pullback of a section along `g` and then along `f` to
its pullback along `f ≫ g`. -/
theorem pullbackComp_hom_pullbackSection (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules)
    (s : M.val.obj (op ⊤)) :
    ((Scheme.Modules.pullbackComp f g).hom.app M).val.app (op ⊤)
        (pullbackSection f ((Scheme.Modules.pullback g).obj M) (pullbackSection g M s)) =
      pullbackSection (f ≫ g) M s :=
  (congrArg (((Scheme.Modules.pullbackComp f g).hom.app M).val.app (op ⊤))
      (pullbackComp_inv_pullbackSection f g M s).symm).trans
    (natIso_hom_inv_app (Scheme.Modules.pullbackComp f g) M ⊤ _)

/-- Let `s ≫ q = P` and `s ≫ i = 𝟙`, and let `τ : q^* M ⟶ i^* N` carry the pullback of a global
section `m` to the pullback of `t`. The morphism `P^* M ≅ s^* q^* M ⟶ s^* i^* N ≅ N` defined by `τ`
carries the pullback of `m` to `t`. -/
theorem pullback_map_comp_pullbackSection {D : Scheme.{u}} {P : X ⟶ Y} (s : X ⟶ D) (q : D ⟶ Y)
    (i : D ⟶ X) (hP : s ≫ q = P) (hs : s ≫ i = 𝟙 X) {M : Y.Modules} {N : X.Modules}
    (τ : (Scheme.Modules.pullback q).obj M ⟶ (Scheme.Modules.pullback i).obj N)
    {m : M.val.obj (op ⊤)} {t : N.val.obj (op ⊤)}
    (hτ : τ.val.app (op ⊤) (pullbackSection q M m) = pullbackSection i N t) :
    (((Scheme.Modules.pullbackCongr hP).inv.app M ≫
          (Scheme.Modules.pullbackComp s q).inv.app M ≫ (Scheme.Modules.pullback s).map τ) ≫
        ((Scheme.Modules.pullbackComp s i).hom.app N ≫
          (Scheme.Modules.pullbackCongr hs).hom.app N ≫
          (Scheme.Modules.pullbackId X).hom.app N)).val.app (op ⊤) (pullbackSection P M m) = t := by
  refine Eq.trans (comp_app_of _ _ ⊤ (y := pullbackSection s _ (pullbackSection i N t)) ?_) ?_
  · refine (comp_app_of _ _ ⊤ (pullbackCongr_inv_pullbackSection hP M m)).trans ?_
    refine (comp_app_of _ _ ⊤ (pullbackComp_inv_pullbackSection s q M m)).trans ?_
    exact (pullback_map_pullbackSection s τ _).trans (congrArg (pullbackSection s _) hτ)
  · refine (comp_app_of _ _ ⊤ (pullbackComp_hom_pullbackSection s i N t)).trans ?_
    refine (comp_app_of _ _ ⊤ (pullbackCongr_hom_pullbackSection hs N t)).trans ?_
    exact pullbackId_hom_pullbackSection X N t

end DCAG.AlgebraicGeometry.PullbackUnit

end
