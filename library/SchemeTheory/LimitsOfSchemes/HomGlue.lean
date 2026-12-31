/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/HomGlue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Zariski glueing of a morphism of sheaves of modules

A family of maps on the sections over the opens contained in the members of a covering, additive,
homogeneous and compatible with restriction, comes from a morphism of sheaves of modules.

## Main definitions

* `DCAG.AlgebraicGeometry.ModuleLimits.homOfSections`: a morphism of sheaves of modules given by its
  action on sections.

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.exists_hom_app_eq_of_cover`: the glueing.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace DCAG.AlgebraicGeometry.ModuleLimits

/-! ### Composing two restriction maps of a presheaf on a space -/

/-- Restricting twice along inclusions of opens is restricting once. -/
theorem presheaf_map_homOfLE_comp {Y : TopCat.{u}} (P : TopCat.Presheaf Ab.{u} Y)
    {U V Z : Opens Y} (h₁ : V ≤ U) (h₂ : Z ≤ V) (s : P.obj (op U)) :
    P.map (homOfLE h₂).op (P.map (homOfLE h₁).op s) = P.map (homOfLE (h₂.trans h₁)).op s := by
  rw [← ConcreteCategory.comp_apply, ← P.map_comp]
  congr 2

section

variable {X : Scheme.{u}} {M N : X.Modules}

/-! ### A morphism of sheaves of modules from its action on sections -/

/-- The morphism of sheaves of modules on `X` acting on sections over each open `U` by `g U`, for a
family `g` of additive, `Γ(X, U)`-homogeneous maps that commute with restriction. -/
noncomputable def homOfSections (g : ∀ U : X.Opens, Γ(M, U) → Γ(N, U))
    (hadd : ∀ (U : X.Opens) (m m' : Γ(M, U)), g U (m + m') = g U m + g U m')
    (hsmul : ∀ (U : X.Opens) (r : Γ(X, U)) (m : Γ(M, U)), g U (r • m) = r • g U m)
    (hres : ∀ (U V : X.Opens) (h : U ≤ V) (m : Γ(M, V)),
      g U (M.presheaf.map (homOfLE h).op m) = N.presheaf.map (homOfLE h).op (g V m)) :
    M ⟶ N :=
  (⟨{ app := fun U ↦ ModuleCat.ofHom
        { toFun := g U.unop
          map_add' := hadd U.unop
          map_smul' := hsmul U.unop }
      naturality := by
        intro U V f
        ext (x : Γ(M, U.unop))
        have h := hres V.unop U.unop (leOfHom f.unop) x
        rw [Subsingleton.elim (homOfLE (leOfHom f.unop)) f.unop] at h
        exact h }⟩ : SheafOfModules.Hom M N)

/-- The sections of `homOfSections g` over `U` act by `g U`. -/
@[simp]
theorem homOfSections_app (g) (hadd) (hsmul) (hres) (U : X.Opens) (m : Γ(M, U)) :
    (homOfSections (M := M) (N := N) g hadd hsmul hres).app U m = g U m :=
  rfl

/-! ### Existence: the glueing -/

/-- Sections over the intersections of an open `U` with the members of a covering that agree on the
overlaps come from a unique section over `U`. -/
private theorem existsUnique_section_of_cover {ι : Type u} (W : ι → X.Opens)
    (hW : ∀ x : X, ∃ a, x ∈ W a) (U : X.Opens) (s : ∀ a, Γ(N, U ⊓ W a))
    (hs : ∀ a b, N.presheaf.map (homOfLE (inf_le_left :
        (U ⊓ W a) ⊓ (U ⊓ W b) ≤ U ⊓ W a)).op (s a) =
      N.presheaf.map (homOfLE (inf_le_right : (U ⊓ W a) ⊓ (U ⊓ W b) ≤ U ⊓ W b)).op (s b)) :
    ∃! x : Γ(N, U), ∀ a, N.presheaf.map (homOfLE (inf_le_left : U ⊓ W a ≤ U)).op x = s a := by
  have hcov : U ≤ ⨆ a, U ⊓ W a := fun x hx ↦
    have ⟨a, ha⟩ := hW x
    Opens.mem_iSup.mpr ⟨a, hx, ha⟩
  exact TopCat.Sheaf.existsUnique_gluing' (F := (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf Ab.{u} X))
    (fun a ↦ U ⊓ W a) U (fun a ↦ homOfLE inf_le_left) hcov s hs

/-- Zariski glueing of a morphism of sheaves of modules: a compatible family of additive,
homogeneous maps over the members of a covering comes from a morphism. -/
theorem exists_hom_app_eq_of_cover {ι : Type u} (W : ι → X.Opens) (hW : ∀ x : X, ∃ a, x ∈ W a)
    (t : ∀ (a : ι) (U : X.Opens), U ≤ W a → Γ(M, U) → Γ(N, U))
    (hadd : ∀ (a : ι) (U : X.Opens) (h : U ≤ W a) (m m' : Γ(M, U)),
      t a U h (m + m') = t a U h m + t a U h m')
    (hsmul : ∀ (a : ι) (U : X.Opens) (h : U ≤ W a) (r : Γ(X, U)) (m : Γ(M, U)),
      t a U h (r • m) = r • t a U h m)
    (hres : ∀ (a : ι) (U V : X.Opens) (hUV : U ≤ V) (hV : V ≤ W a) (m : Γ(M, V)),
      t a U (hUV.trans hV) (M.presheaf.map (homOfLE hUV).op m)
        = N.presheaf.map (homOfLE hUV).op (t a V hV m))
    (hagree : ∀ (a b : ι) (U : X.Opens) (ha : U ≤ W a) (hb : U ≤ W b) (m : Γ(M, U)),
      t a U ha m = t b U hb m) :
    ∃ φ : M ⟶ N, ∀ (a : ι) (U : X.Opens) (h : U ≤ W a) (m : Γ(M, U)), φ.app U m = t a U h m := by
  have key (U : X.Opens) (m : Γ(M, U)) : ∃! s : Γ(N, U), ∀ a : ι,
      N.presheaf.map (homOfLE (inf_le_left : U ⊓ W a ≤ U)).op s
        = t a (U ⊓ W a) inf_le_right (M.presheaf.map (homOfLE inf_le_left).op m) := by
    refine existsUnique_section_of_cover W hW U _ fun a b ↦ ?_
    rw [← hres a _ _ inf_le_left inf_le_right, ← hres b _ _ inf_le_right inf_le_right,
      presheaf_map_homOfLE_comp, presheaf_map_homOfLE_comp]
    exact hagree a b _ _ _ _
  choose g hg hgu using key
  have hlocal (a : ι) (U : X.Opens) (h : U ≤ W a) (m : Γ(M, U)) : g U m = t a U h m := by
    refine (hgu U m _ fun b ↦ ?_).symm
    rw [← hres a _ _ (inf_le_left : U ⊓ W b ≤ U) h]
    exact hagree a b _ _ _ _
  have hadd' (U : X.Opens) (m m' : Γ(M, U)) : g U (m + m') = g U m + g U m' := by
    refine (hgu U _ _ fun a ↦ ?_).symm
    rw [map_add, hg, hg, map_add, hadd]
  have hsmul' (U : X.Opens) (r : Γ(X, U)) (m : Γ(M, U)) : g U (r • m) = r • g U m := by
    refine (hgu U _ _ fun a ↦ ?_).symm
    rw [Scheme.Modules.map_smul, hg, Scheme.Modules.map_smul, hsmul]
  have hres' (U V : X.Opens) (h : U ≤ V) (m : Γ(M, V)) :
      g U (M.presheaf.map (homOfLE h).op m) = N.presheaf.map (homOfLE h).op (g V m) := by
    refine (hgu U _ _ fun a ↦ ?_).symm
    rw [presheaf_map_homOfLE_comp,
      ← presheaf_map_homOfLE_comp (h₁ := (inf_le_left : V ⊓ W a ≤ V))
        (h₂ := inf_le_inf h (le_refl (W a))), hg,
      ← hres a (U ⊓ W a) (V ⊓ W a) (inf_le_inf h (le_refl (W a))) inf_le_right,
      presheaf_map_homOfLE_comp, presheaf_map_homOfLE_comp]
  exact ⟨homOfSections g hadd' hsmul' hres', hlocal⟩

end

end DCAG.AlgebraicGeometry.ModuleLimits
