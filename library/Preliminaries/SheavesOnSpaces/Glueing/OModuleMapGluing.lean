/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Glueing/OModuleMapGluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Preliminaries.SheavesOnSpaces.Glueing.Sheaf

/-!
# Glueing morphisms of sheaves of modules

Let `𝒪` be a presheaf of rings on a space `X` with an open covering `U i`, `M` a presheaf and `N`
a sheaf of `𝒪`-modules.

## Main definitions

* `PresheafOfModules.resLE`: the restriction from `V` to `W ≤ V`, as a semilinear map.
* `TopCat.Sheaf.LocalModuleHom`: a morphism `M|_U ⟶ N|_U`.

## Main results

* `TopCat.Sheaf.existsUnique_hom_of_localModuleHom`: morphisms `M|_{U i} ⟶ N|_{U i}` that agree on
  the intersections come from a unique morphism `M ⟶ N`.

## References

* [Stacks Project, Tag 00AN](https://stacks.math.columbia.edu/tag/00AN)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace PresheafOfModules

variable {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}

/-- The restriction of a presheaf of modules from `V` to `W ≤ V`, as a semilinear map. -/
noncomputable def resLE (M : PresheafOfModules.{u} 𝒪) {V W : Opens X} (h : W ≤ V) :
    M.obj (op V) →ₛₗ[(𝒪.map (homOfLE h).op).hom] M.obj (op W) :=
  M.restrictₛₗ (homOfLE h).op

/-- The map `resLE` is the restriction map. -/
@[simp]
theorem resLE_apply (M : PresheafOfModules.{u} 𝒪) {V W : Opens X} (h : W ≤ V)
    (s : M.obj (op V)) : M.resLE h s = M.map (homOfLE h).op s :=
  rfl

/-- The restriction from `V` to `W` and then to `Z` is that from `V` to `Z`. -/
theorem resLE_resLE (M : PresheafOfModules.{u} 𝒪) {V W Z : Opens X} (hWV : W ≤ V) (hZW : Z ≤ W)
    (s : M.obj (op V)) :
    M.resLE hZW (M.resLE hWV s) = M.resLE (hZW.trans hWV) s := by
  rw [resLE_apply, resLE_apply, resLE_apply, ← M.map_comp_apply]
  exact M.congr_map_apply (Subsingleton.elim _ _) s

/-- A morphism of presheaves of modules is compatible with restriction. -/
theorem app_resLE {M N : PresheafOfModules.{u} 𝒪} (ψ : M ⟶ N) {V W : Opens X} (h : W ≤ V)
    (s : M.obj (op V)) : ψ.app (op W) (M.resLE h s) = N.resLE h (ψ.app (op V) s) :=
  naturality_apply ψ (homOfLE h).op s

end PresheafOfModules

namespace TopCat.Sheaf

variable {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}

/-- The presheaf of sets of a sheaf of modules, as a presheaf on the whole space, is a sheaf. -/
theorem isSheaf_toLocalPresheaf_presheaf {N : PresheafOfModules.{u} 𝒪}
    (hN : CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X) N.presheaf) :
    (TopCat.Presheaf.toLocalPresheaf
      (N.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}) (⊤ : Opens X)).IsSheaf :=
  TopCat.Presheaf.isSheaf_toLocalPresheaf
    (CategoryTheory.Presheaf.isSheaf_comp_of_isSheaf _ _
      (CategoryTheory.forget AddCommGrpCat.{u}) hN) ⊤

/-- Sections of a sheaf of modules on the members of a covering of `V` that agree on the
intersections come from a unique section over `V`. -/
theorem existsUnique_gluing_of_isSheafPresheaf {N : PresheafOfModules.{u} 𝒪}
    (hN : CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X) N.presheaf)
    {ι : Type u} {V : Opens X} (W : ι → Opens X) (hWV : ∀ k, W k ≤ V) (hcov : V ≤ ⨆ k, W k)
    (s : ∀ k, N.obj (op (W k)))
    (hs : ∀ k l, N.resLE (inf_le_left : W k ⊓ W l ≤ W k) (s k)
      = N.resLE (inf_le_right : W k ⊓ W l ≤ W l) (s l)) :
    ∃! t : N.obj (op V), ∀ k, N.resLE (hWV k) t = s k :=
  isSheaf_toLocalPresheaf_presheaf hN le_top W hWV hcov s hs

/-- Two sections of a sheaf of modules that agree on the members of a covering are equal. -/
theorem eq_of_locally_eq_of_isSheafPresheaf {N : PresheafOfModules.{u} 𝒪}
    (hN : CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X) N.presheaf)
    {ι : Type u} {V : Opens X} (W : ι → Opens X) (hWV : ∀ k, W k ≤ V) (hcov : V ≤ ⨆ k, W k)
    {a b : N.obj (op V)} (h : ∀ k, N.resLE (hWV k) a = N.resLE (hWV k) b) : a = b :=
  (isSheaf_toLocalPresheaf_presheaf hN).eq_of_locally_eq (hV := le_top) W hWV hcov h

/-- A morphism `M|_U ⟶ N|_U`: linear maps `M(V) ⟶ N(V)` for the open subsets `V ≤ U` that are
compatible with restriction. -/
structure LocalModuleHom (M N : PresheafOfModules.{u} 𝒪) (U : Opens X) where
  /-- The `𝒪(V)`-linear map on sections over an open `V ≤ U`. -/
  app : ∀ (V : Opens X), V ≤ U → (M.obj (op V) ⟶ N.obj (op V))
  /-- Compatibility with the restriction maps of `M` and `N`. -/
  naturality : ∀ {V W : Opens X} (hV : V ≤ U) (hWV : W ≤ V) (s : M.obj (op V)),
    app W (hWV.trans hV) (M.resLE hWV s) = N.resLE hWV (app V hV s)

/-- If the `U i` cover `X`, then the `V ⊓ U i` cover `V`. -/
theorem le_iSup_inf {ι : Type u} {U : ι → Opens X} (hU : ⨆ i, U i = ⊤) (V : Opens X) :
    V ≤ ⨆ i, V ⊓ U i := by
  have h : V ⊓ ⨆ i, U i = ⨆ i, V ⊓ U i := inf_iSup_eq V U
  rw [hU, inf_top_eq] at h
  exact h.le

namespace LocalModuleHom

variable {M N : PresheafOfModules.{u} 𝒪} {ι : Type u} {U : ι → Opens X}

/-- The image under `f i` of the restriction of `s ∈ M(V)` to `V ⊓ U i`. -/
noncomputable def localValue (f : ∀ i, LocalModuleHom M N (U i)) {V : Opens X}
    (s : M.obj (op V)) (i : ι) :
    N.obj (op (V ⊓ U i)) :=
  (f i).app (V ⊓ U i) inf_le_right (M.resLE (inf_le_left : V ⊓ U i ≤ V) s)

/-- The images under the `f i` of the restrictions of `s` agree on the intersections. -/
theorem resLE_localValue_eq (f : ∀ i, LocalModuleHom M N (U i))
    (hf : ∀ (i j : ι) (V : Opens X) (hVi : V ≤ U i) (hVj : V ≤ U j),
      (f i).app V hVi = (f j).app V hVj)
    {V : Opens X} (s : M.obj (op V)) (i j : ι) {Z : Opens X} (hi : Z ≤ V ⊓ U i)
    (hj : Z ≤ V ⊓ U j) :
    N.resLE hi (localValue f s i) = N.resLE hj (localValue f s j) := by
  rw [localValue, localValue, ← (f i).naturality inf_le_right hi,
    ← (f j).naturality inf_le_right hj, M.resLE_resLE, M.resLE_resLE,
    hf i j Z (hi.trans inf_le_right) (hj.trans inf_le_right)]

variable (hU : ⨆ i, U i = ⊤)
  (hN : CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X) N.presheaf)
  (f : ∀ i, LocalModuleHom M N (U i))
  (hf : ∀ (i j : ι) (V : Opens X) (hVi : V ≤ U i) (hVj : V ≤ U j),
    (f i).app V hVi = (f j).app V hVj)

/-- The section of `N` over `V` that restricts to `localValue f s i` on `V ⊓ U i`. -/
noncomputable def gluedValue (V : Opens X) (s : M.obj (op V)) : N.obj (op V) :=
  (existsUnique_gluing_of_isSheafPresheaf hN (fun i ↦ V ⊓ U i) (fun _ ↦ inf_le_left)
    (le_iSup_inf hU V) (localValue f s)
    (fun k l ↦ resLE_localValue_eq f hf s k l inf_le_left inf_le_right)).choose

/-- The restriction of `gluedValue` to `V ⊓ U i` is `localValue f s i`. -/
theorem resLE_gluedValue (V : Opens X) (s : M.obj (op V)) (i : ι) :
    N.resLE (inf_le_left : V ⊓ U i ≤ V) (gluedValue hU hN f hf V s) = localValue f s i := by
  unfold gluedValue
  generalize_proofs _ _ h
  exact h.choose_spec.1 i

/-- A section that restricts to `localValue f s i` on every `V ⊓ U i` is `gluedValue`. -/
theorem eq_gluedValue {V : Opens X} {s : M.obj (op V)} (y : N.obj (op V))
    (hy : ∀ i, N.resLE (inf_le_left : V ⊓ U i ≤ V) y = localValue f s i) :
    y = gluedValue hU hN f hf V s :=
  eq_of_locally_eq_of_isSheafPresheaf hN (fun i ↦ V ⊓ U i) (fun _ ↦ inf_le_left)
    (le_iSup_inf hU V) fun i ↦ (hy i).trans (resLE_gluedValue hU hN f hf V s i).symm

/-- The section `gluedValue` is additive in `s`. -/
theorem gluedValue_add {V : Opens X} (s t : M.obj (op V)) :
    gluedValue hU hN f hf V (s + t)
      = gluedValue hU hN f hf V s + gluedValue hU hN f hf V t :=
  (eq_gluedValue hU hN f hf _ fun i ↦ by
    rw [map_add, resLE_gluedValue hU hN f hf V s i, resLE_gluedValue hU hN f hf V t i,
      localValue, localValue, localValue, map_add, map_add]).symm

/-- The section `gluedValue` is linear in `s`. -/
theorem gluedValue_smul {V : Opens X} (r : 𝒪.obj (op V)) (s : M.obj (op V)) :
    gluedValue hU hN f hf V (r • s) = r • gluedValue hU hN f hf V s :=
  (eq_gluedValue hU hN f hf _ fun i ↦ by
    rw [map_smulₛₗ, resLE_gluedValue hU hN f hf V s i, localValue, localValue, map_smulₛₗ,
      map_smul]).symm

/-- The section `gluedValue` is compatible with restriction. -/
theorem gluedValue_resLE {V W : Opens X} (hWV : W ≤ V) (s : M.obj (op V)) :
    gluedValue hU hN f hf W (M.resLE hWV s)
      = N.resLE hWV (gluedValue hU hN f hf V s) := by
  refine (eq_gluedValue hU hN f hf _ fun i ↦ ?_).symm
  have hk : W ⊓ U i ≤ V ⊓ U i := inf_le_inf_right (U i) hWV
  have h1 : N.resLE (inf_le_left : W ⊓ U i ≤ W) (N.resLE hWV (gluedValue hU hN f hf V s))
      = N.resLE hk (N.resLE (inf_le_left : V ⊓ U i ≤ V) (gluedValue hU hN f hf V s)) := by
    rw [N.resLE_resLE, N.resLE_resLE]
  rw [h1, resLE_gluedValue hU hN f hf V s i, localValue, localValue,
    ← (f i).naturality inf_le_right hk, M.resLE_resLE, M.resLE_resLE]

/-- For `V ≤ U i` the section `gluedValue` is the image of `s` under `f i`. -/
theorem gluedValue_eq_app {i : ι} {V : Opens X} (hV : V ≤ U i) (s : M.obj (op V)) :
    gluedValue hU hN f hf V s = (f i).app V hV s :=
  (eq_gluedValue hU hN f hf _ fun j ↦ by
    rw [← (f i).naturality hV (inf_le_left : V ⊓ U j ≤ V), localValue,
      hf i j (V ⊓ U j) (inf_le_left.trans hV) inf_le_right]).symm

/-- The morphism of abelian presheaves given by `gluedValue`. -/
noncomputable def gluedAddHom : M.presheaf ⟶ N.presheaf where
  app Y := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (gluedValue hU hN f hf Y.unop) (gluedValue_add hU hN f hf))
  naturality Y Z g := by
    ext s
    rw [show g = (homOfLE (Quiver.Hom.unop g).le).op from Subsingleton.elim _ _]
    exact gluedValue_resLE hU hN f hf (Quiver.Hom.unop g).le s

/-- The morphism `M ⟶ N` given by morphisms `f i : M|_{U i} ⟶ N|_{U i}` that agree on the
intersections. -/
noncomputable def gluedHom : M ⟶ N :=
  PresheafOfModules.homMk (gluedAddHom hU hN f hf) fun _ ↦ gluedValue_smul hU hN f hf

/-- The restriction of `gluedHom` to `U i` is `f i`. -/
theorem gluedHom_app (i : ι) (V : Opens X) (hV : V ≤ U i) :
    (gluedHom hU hN f hf).app (op V) = (f i).app V hV :=
  ModuleCat.hom_ext (LinearMap.ext fun s ↦ gluedValue_eq_app hU hN f hf hV s)

end LocalModuleHom

/-- Two morphisms from a presheaf to a sheaf of modules with the same restrictions to the members of
a covering are equal. -/
theorem eq_hom_of_restrict {ι : Type u} {U : ι → Opens X} (hU : ⨆ i, U i = ⊤)
    {M N : PresheafOfModules.{u} 𝒪}
    (hN : CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X) N.presheaf)
    (g : ∀ (i : ι) (V : Opens X), V ≤ U i → (M.obj (op V) ⟶ N.obj (op V))) {ψ ψ' : M ⟶ N}
    (hψ : ∀ (i : ι) (V : Opens X) (hV : V ≤ U i), ψ.app (op V) = g i V hV)
    (hψ' : ∀ (i : ι) (V : Opens X) (hV : V ≤ U i), ψ'.app (op V) = g i V hV) :
    ψ = ψ' := by
  refine PresheafOfModules.hom_ext fun Y ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
  refine eq_of_locally_eq_of_isSheafPresheaf hN (fun i ↦ Y.unop ⊓ U i) (fun _ ↦ inf_le_left)
    (le_iSup_inf hU Y.unop) fun i ↦ ?_
  rw [← PresheafOfModules.app_resLE ψ (inf_le_left : Y.unop ⊓ U i ≤ Y.unop) s,
    ← PresheafOfModules.app_resLE ψ' (inf_le_left : Y.unop ⊓ U i ≤ Y.unop) s,
    hψ i (Y.unop ⊓ U i) inf_le_right, hψ' i (Y.unop ⊓ U i) inf_le_right]

/-- Let `U i` be an open covering of `X`, `M` a presheaf and `N` a sheaf of `𝒪`-modules. Morphisms
`M|_{U i} ⟶ N|_{U i}` that agree on the intersections come from a unique morphism `M ⟶ N`. -/
theorem existsUnique_hom_of_localModuleHom {ι : Type u} (U : ι → Opens X) (hU : ⨆ i, U i = ⊤)
    (M N : PresheafOfModules.{u} 𝒪)
    (hN : CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X) N.presheaf)
    (f : ∀ i, LocalModuleHom M N (U i))
    (hf : ∀ (i j : ι) (V : Opens X) (hVi : V ≤ U i) (hVj : V ≤ U j),
      (f i).app V hVi = (f j).app V hVj) :
    ∃! ψ : M ⟶ N, ∀ (i : ι) (V : Opens X) (hV : V ≤ U i), ψ.app (op V) = (f i).app V hV :=
  ⟨LocalModuleHom.gluedHom hU hN f hf, LocalModuleHom.gluedHom_app hU hN f hf,
    fun _ hψ ↦ eq_hom_of_restrict hU hN (fun i V hV ↦ (f i).app V hV) hψ
      (LocalModuleHom.gluedHom_app hU hN f hf)⟩

end TopCat.Sheaf
