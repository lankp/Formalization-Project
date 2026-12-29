/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTilde.GlobalSections

/-!
# Sections over an affine open subset as global sections on its spectrum

For an affine open subset $V$ of a scheme $Y$ and a module $M$ on $Y$, the module of global
sections of the restriction of $M$ to $\operatorname{Spec}(\Gamma(V, \mathcal{O}_Y))$ is
$\Gamma(V, M)$.

## Main results

* `AlgebraicGeometry.smul_globalSectionsOver_restrictFunctor_fromSpec`: the two actions of
  $\Gamma(V, \mathcal{O}_Y)$ agree.
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry

/-- Let $V$ be an affine open subset of a scheme $Y$ and $M$ a module on $Y$.  The action of
$\Gamma(V, \mathcal{O}_Y)$ on the sections over $V$, given as the global sections of the restriction
of $M$ to $\operatorname{Spec}(\Gamma(V, \mathcal{O}_Y))$, is the action on $\Gamma(V, M)$. -/
theorem smul_globalSectionsOver_restrictFunctor_fromSpec {Y : Scheme.{u}} {V : Y.Opens}
    (hV : IsAffineOpen V) (M : Y.Modules) (s : Γ(Y, V)) (m : Γ(M, V)) :
    (M.presheaf.map (homOfLE (hV.fromSpec_image_top.le)).op (s • m) :
        Γ(M, hV.fromSpec ''ᵁ ⊤)) =
      (s • (show (globalSectionsOver (𝟙 (Spec Γ(Y, V)))).obj
        ((Scheme.Modules.restrictFunctor hV.fromSpec).obj M) from
          M.presheaf.map (homOfLE (hV.fromSpec_image_top.le)).op m) :
        (globalSectionsOver (𝟙 (Spec Γ(Y, V)))).obj
          ((Scheme.Modules.restrictFunctor hV.fromSpec).obj M)) := by
  have h : (Scheme.ΓSpecIso Γ(Y, V)).inv ≫ (𝟙 (Spec Γ(Y, V)) : _ ⟶ _).appTop ≫
      (hV.fromSpec.appIso ⊤).inv =
      Y.presheaf.map (homOfLE (hV.fromSpec_image_top.le)).op := by
    rw [← cancel_mono (hV.fromSpec.appIso ⊤).hom]
    simp only [Scheme.Hom.id_app, Category.id_comp, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, Scheme.Hom.appLE,
      hV.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    exact ((congrArg (_ ≫ ·) ((congrArg _ (Subsingleton.elim _ (𝟙 _))).trans
      ((Spec Γ(Y, V)).presheaf.map_id _))).trans (Category.comp_id _)).symm
  exact (M.map_smul _ s m).trans (congrArg (fun t : Γ(Y, V) ⟶ Γ(Y, hV.fromSpec ''ᵁ ⊤) ↦
    t.hom s • (M.presheaf.map (homOfLE (hV.fromSpec_image_top.le)).op m :
      Γ(M, hV.fromSpec ''ᵁ ⊤))) h).symm

end AlgebraicGeometry
