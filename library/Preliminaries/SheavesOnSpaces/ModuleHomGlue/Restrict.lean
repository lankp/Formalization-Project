/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleHomGlue/Restrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.ModuleHomGlue.Basic

/-!
# Glueing morphisms of sheaves of modules along open immersions

Let `f : X ⟶ Y` be an open immersion of schemes, `M` and `N` sheaves of modules on `Y` and
`ψ : f^*M ⟶ f^*N`.

## Main definitions

* `DCAG.AlgebraicGeometry.ModuleHomGlue.localApp`: the map `Γ(M, V) ⟶ Γ(N, V)` given by `ψ`, for
  `V` the image of an open subset of `X`.

## Main results

* `DCAG.AlgebraicGeometry.ModuleHomGlue.existsUnique_hom_of_restrict_cover`: let the images of
  open immersions `g i` cover `Y`. Morphisms from `M` to `N` on the sources that agree on the
  intersections come from a unique morphism `M ⟶ N`.

## References

* [Stacks Project, Tag 00AN](https://stacks.math.columbia.edu/tag/00AN)
* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry

namespace DCAG.AlgebraicGeometry.ModuleHomGlue

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] {M N : Y.Modules}
  (ψ : M.restrict f ⟶ N.restrict f)

/-- An open subset contained in the image of an open immersion is the image of its preimage. -/
theorem image_preimage_eq_self {V : Y.Opens} (hV : V ≤ f ''ᵁ ⊤) : f ''ᵁ (f ⁻¹ᵁ V) = V := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, ← Scheme.Hom.image_top_eq_opensRange]
  exact inf_eq_right.mpr hV

/-- The map `Γ(M, f(W)) ⟶ Γ(N, f(W))` given by `ψ`. -/
def appImage (W : X.Opens) : Γ(M, f ''ᵁ W) ⟶ Γ(N, f ''ᵁ W) :=
  (M.restrictAppIso f W).inv ≫ ψ.app W ≫ (N.restrictAppIso f W).hom

/-- The map `Γ(M, f(W)) ⟶ Γ(N, f(W))` is the component of `ψ` at `W`. -/
theorem appImage_eq_app (W : X.Opens) : appImage f ψ W = ψ.app W := rfl

/-- The map `Γ(M, f(W)) ⟶ Γ(N, f(W))` is linear over `Γ(Y, f(W))`. -/
theorem appImage_smul (W : X.Opens) (r : Γ(Y, f ''ᵁ W)) (s : Γ(M, f ''ᵁ W)) :
    appImage f ψ W (r • s) = r • appImage f ψ W s := by
  simp [appImage]

/-- The maps `Γ(M, f(W)) ⟶ Γ(N, f(W))` are compatible with restriction. -/
theorem appImage_map {W₁ W₂ : X.Opens} (h : W₂ ≤ W₁) (s : Γ(M, f ''ᵁ W₁)) :
    appImage f ψ W₂ (M.presheaf.map (homOfLE (Scheme.Hom.image_mono f h)).op s) =
      N.presheaf.map (homOfLE (Scheme.Hom.image_mono f h)).op (appImage f ψ W₁ s) :=
  congr($(ψ.mapPresheaf.naturality (homOfLE h).op) s)

/-- For the restriction of `φ : M ⟶ N`, the map `Γ(M, f(W)) ⟶ Γ(N, f(W))` is that of `φ`. -/
theorem appImage_restrictFunctor_map (φ : M ⟶ N) (W : X.Opens) :
    appImage f ((Scheme.Modules.restrictFunctor f).map φ) W = φ.app (f ''ᵁ W) :=
  appImage_eq_app f _ W

/-- The map `Γ(M, V) ⟶ Γ(N, V)` given by `ψ`, for `V = f(W)`. -/
def localApp {W : X.Opens} {V : Y.Opens} (hWV : f ''ᵁ W = V) : Γ(M, V) ⟶ Γ(N, V) :=
  hWV ▸ appImage f ψ W

/-- For `V = f(W)` by definition, `localApp` is `appImage`. -/
theorem localApp_image (W : X.Opens) :
    localApp f ψ (rfl : f ''ᵁ W = f ''ᵁ W) = appImage f ψ W := rfl

/-- The map `Γ(M, V) ⟶ Γ(N, V)` does not depend on `W` with `V = f(W)`. -/
theorem localApp_congr {W₁ W₂ : X.Opens} {V : Y.Opens}
    (h₁ : f ''ᵁ W₁ = V) (h₂ : f ''ᵁ W₂ = V) : localApp f ψ h₁ = localApp f ψ h₂ := by
  obtain rfl : W₁ = W₂ := f.image_injective (h₁.trans h₂.symm)
  rfl

/-- The map `Γ(M, V) ⟶ Γ(N, V)` is linear over `Γ(Y, V)`. -/
theorem localApp_smul {W : X.Opens} {V : Y.Opens} (hWV : f ''ᵁ W = V)
    (r : Γ(Y, V)) (s : Γ(M, V)) : localApp f ψ hWV (r • s) = r • localApp f ψ hWV s := by
  subst hWV
  exact appImage_smul f ψ W r s

/-- The maps `Γ(M, V) ⟶ Γ(N, V)` are compatible with restriction. -/
theorem localApp_map {W₁ W₂ : X.Opens} {V₁ V₂ : Y.Opens}
    (h₁ : f ''ᵁ W₁ = V₁) (h₂ : f ''ᵁ W₂ = V₂) (hV : V₂ ≤ V₁) (s : Γ(M, V₁)) :
    localApp f ψ h₂ (M.presheaf.map (homOfLE hV).op s) =
      N.presheaf.map (homOfLE hV).op (localApp f ψ h₁ s) := by
  subst h₁
  subst h₂
  exact appImage_map f ψ ((Scheme.Hom.image_le_image_iff f W₂ W₁).mp hV) s

/-- For the restriction of `φ : M ⟶ N`, the map `Γ(M, V) ⟶ Γ(N, V)` is that of `φ`. -/
theorem localApp_restrictFunctor_map (φ : M ⟶ N) {W : X.Opens} {V : Y.Opens}
    (hWV : f ''ᵁ W = V) :
    localApp f ((Scheme.Modules.restrictFunctor f).map φ) hWV = φ.app V := by
  subst hWV
  exact appImage_restrictFunctor_map f φ W

/-- Let `g i : Z i ⟶ Y` be open immersions whose images cover `Y`. Morphisms from the restriction of
`M` to that of `N` on all `Z i` that agree on the open subsets of two images come from a unique
morphism `M ⟶ N`. -/
theorem existsUnique_hom_of_restrict_cover {ι : Type u} {Z : ι → Scheme.{u}}
    (g : ∀ i, Z i ⟶ Y) [∀ i, IsOpenImmersion (g i)]
    (hg : ⨆ i, g i ''ᵁ (⊤ : (Z i).Opens) = ⊤) {M N : Y.Modules}
    (ψ : ∀ i, M.restrict (g i) ⟶ N.restrict (g i))
    (hψ : ∀ (i j : ι) (W₁ : (Z i).Opens) (W₂ : (Z j).Opens) (V : Y.Opens)
      (h₁ : g i ''ᵁ W₁ = V) (h₂ : g j ''ᵁ W₂ = V),
        localApp (g i) (ψ i) h₁ = localApp (g j) (ψ j) h₂) :
    ∃! φ : M ⟶ N, ∀ i, (Scheme.Modules.restrictFunctor (g i)).map φ = ψ i := by
  have key (i : ι) := @image_preimage_eq_self _ _ (g i) _
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_hom_of_cover_app hg
    (fun i V hV ↦ localApp (g i) (ψ i) (key i hV))
    (fun i _ hV ↦ localApp_smul (g i) (ψ i) (key i hV))
    (fun i _ _ hV hWV ↦ localApp_map (g i) (ψ i) (key i hV)
      (key i (hWV.trans hV)) hWV)
    (fun i j V hVi hVj ↦ hψ i j _ _ V (key i hVi)
      (key j hVj))
  refine ⟨φ, fun i ↦ Scheme.Modules.hom_ext _ _ fun W ↦ ?_, fun φ' hφ' ↦ huniq φ' fun i V hV ↦
    ?_⟩
  · exact (hφ i (g i ''ᵁ W) (Scheme.Hom.image_mono (g i) le_top)).trans
      (localApp_congr (g i) (ψ i) _ rfl)
  · rw [← hφ' i]
    exact (localApp_restrictFunctor_map (g i) φ' (key i hV)).symm

end DCAG.AlgebraicGeometry.ModuleHomGlue
