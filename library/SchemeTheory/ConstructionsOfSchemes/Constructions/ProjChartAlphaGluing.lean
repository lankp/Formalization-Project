/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartAlphaGluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.SheavesOnSpaces.Glueing.OModuleMapGluing
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjSectionsUniqueness
public import SchemeTheory.PropertiesOfSchemes.TensorPowerTrivialize.Basic

/-!
# Glueing an isomorphism of invertible modules out of matching trivialising sections

Let `Y` be a scheme and let `M` and `L` be invertible `𝒪_Y`-modules. Let `m i` be global sections of
`M`, `t i` global sections of `L`, and `W i` opens that cover `Y` such that `m i` and `t i` do not
vanish on `W i`. If the two families have the same transition functions, there is an isomorphism `α
: M ≅ L` with `α (m i) = t i` ([Stacks, Tag 01N8]).

## Main definitions

* `DCAG.AlgebraicGeometry.ProjChartAlpha.Matching`: Two families of global sections, `m i` of `M`
  and `t i` of `L`, match on a family of opens `W` if for all `i` and `j` the restrictions of `m i`
  and of `t i` to `W j` are the same multiple of the restrictions of `m j` and of `t j`.
* `DCAG.AlgebraicGeometry.ProjChartAlpha.localApp`: The isomorphism `α_i` on sections over an open
  `V` on which the global section `m` of `M` and the global section `t` of `L` do not vanish: the
  `Γ(Y, V)`-linear equivalence `Γ(M, V) ≃ Γ(L, V)` that divides by `m` and multiplies by `t`.
* `DCAG.AlgebraicGeometry.ProjChartAlpha.localHom`: The isomorphism `α_i` as a local morphism of
  sheaves of modules on `W i`.
* `DCAG.AlgebraicGeometry.ProjChartAlpha.glueHom`: The morphism `M ⟶ L` glued from the isomorphisms
  `α_i`.
* `DCAG.AlgebraicGeometry.ProjChartAlpha.glueIso`: The glued isomorphism `α : M ≅ L` of [Stacks, Tag
  01N8].

## Main results

* `DCAG.AlgebraicGeometry.ProjChartAlpha.localApp_eq_of_eq_smul` and
  `DCAG.AlgebraicGeometry.ProjChartAlpha.localApp_resTop`: `α_i` sends `a · m i|_V` to `a · t i|_V`,
  and `m i|_V` to `t i|_V`.
* `DCAG.AlgebraicGeometry.ProjChartAlpha.glueHom_app_of_le`: Over an open inside `W i` the glued
  morphism is `α_i`.
* `DCAG.AlgebraicGeometry.ProjChartAlpha.glueIso_hom_app_top`: `α (m i) = t i` for every `i`.

## References

* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Section 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 00AN](https://stacks.math.columbia.edu/tag/00AN)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.TensorPowerTrivialize (resTop trivEquiv)
open DCAG.NonvanishingOpen (nonvanishingOpen)

namespace DCAG.AlgebraicGeometry.ProjChartAlpha

universe u

variable {Y : Scheme.{u}} {M L : Y.Modules} {ι : Type u}

/-! ### Matching families of trivialising sections -/

/-- Two families of global sections, `m i` of `M` and `t i` of `L`, match on a family of opens `W`
if for all `i` and `j` the restrictions of `m i` and of `t i` to `W j` are the same multiple of the
restrictions of `m j` and of `t j`. If `m j` and `t j` do not vanish on `W j`, this means that the
transition functions `m i / m j` and `t i / t j` agree. -/
def Matching (m : ι → Γ(M, ⊤)) (t : ι → Γ(L, ⊤)) (W : ι → Y.Opens) : Prop :=
  ∀ i j : ι, ∃ c : Γ(Y, W j),
    resTop M (m i) (W j) = c • resTop M (m j) (W j) ∧
      resTop L (t i) (W j) = c • resTop L (t j) (W j)

/-- Matching is symmetric in the two families: the condition is a conjunction of two clauses that
are exchanged by swapping `(M, m)` with `(L, t)`. -/
theorem Matching.symm {m : ι → Γ(M, ⊤)} {t : ι → Γ(L, ⊤)} {W : ι → Y.Opens}
    (h : Matching m t W) : Matching t m W :=
  fun i j ↦ (h i j).imp fun _ hc ↦ ⟨hc.2, hc.1⟩

section Invertible

variable [DCAG.Ample.IsInvertibleModule Y M] [DCAG.Ample.IsInvertibleModule Y L]

/-! ### The per-chart isomorphism -/

/-- The isomorphism `α_i` on sections over an open `V` on which the global section `m` of `M` and
the global section `t` of `L` do not vanish: the `Γ(Y, V)`-linear equivalence `Γ(M, V) ≃ Γ(L, V)`
that divides by `m` and multiplies by `t`. -/
def localApp (m : Γ(M, ⊤)) (t : Γ(L, ⊤)) {V : Y.Opens}
    (hM : V ≤ nonvanishingOpen Y M m) (hL : V ≤ nonvanishingOpen Y L t) :
    Γ(M, V) ≃ₗ[Γ(Y, V)] Γ(L, V) :=
  (trivEquiv M m hM).symm.trans (trivEquiv L t hL)

/-- `α_i` sends a section `a · m|_V` to `a · t|_V`. -/
theorem localApp_eq_of_eq_smul {m : Γ(M, ⊤)} {t : Γ(L, ⊤)} {V : Y.Opens}
    (hM : V ≤ nonvanishingOpen Y M m) (hL : V ≤ nonvanishingOpen Y L t) {x : Γ(M, V)}
    {a : Γ(Y, V)} (hx : x = a • resTop M m V) :
    localApp m t hM hL x = a • resTop L t V := by
  have ha : (trivEquiv M m hM).symm x = a :=
    (LinearEquiv.symm_apply_eq _).mpr (hx.trans rfl)
  exact congrArg (trivEquiv L t hL) ha

/-- `α_i` commutes with restriction to a smaller open: the ratio of a restricted section is the
restriction of the ratio. -/
theorem map_localApp {m : Γ(M, ⊤)} {t : Γ(L, ⊤)} {V V' : Y.Opens}
    (hM : V ≤ nonvanishingOpen Y M m) (hL : V ≤ nonvanishingOpen Y L t) (hV : V' ≤ V)
    (x : Γ(M, V)) :
    L.presheaf.map (homOfLE hV).op (localApp m t hM hL x) =
      localApp m t (hV.trans hM) (hV.trans hL) (M.presheaf.map (homOfLE hV).op x) := by
  set a : Γ(Y, V) := (trivEquiv M m hM).symm x with ha
  have hx : x = a • resTop M m V := (DCAG.TensorPowerTrivialize.trivEquiv_symm_smul M m hM x).symm
  have hx' : M.presheaf.map (homOfLE hV).op x =
      Y.presheaf.map (homOfLE hV).op a • resTop M m V' := by
    rw [hx, DCAG.TensorPowerTrivialize.map_smul_resTop]
  rw [localApp_eq_of_eq_smul hM hL hx, localApp_eq_of_eq_smul _ _ hx',
    DCAG.TensorPowerTrivialize.map_smul_resTop]

/-- A relation `n = c • n'` between restricted sections persists on a smaller open. -/
private theorem resTop_eq_smul_of_le {N : Y.Modules} {n n' : Γ(N, ⊤)} {V V' : Y.Opens}
    (hV : V ≤ V') {c : Γ(Y, V')} (h : resTop N n V' = c • resTop N n' V') :
    resTop N n V = Y.presheaf.map (homOfLE hV).op c • resTop N n' V := by
  rw [← DCAG.TensorPowerTrivialize.map_smul_resTop, ← h,
    DCAG.TensorPowerTrivialize.res_resTop]

/-- Over an open inside both `W i` and `W j`, the maps `α_i` and `α_j` of matching families are
equal. -/
theorem localApp_congr {m : ι → Γ(M, ⊤)} {t : ι → Γ(L, ⊤)} {W : ι → Y.Opens}
    (hM : ∀ i, W i ≤ nonvanishingOpen Y M (m i))
    (hL : ∀ i, W i ≤ nonvanishingOpen Y L (t i)) (hmatch : Matching m t W) (i j : ι)
    {V : Y.Opens} (hVi : V ≤ W i) (hVj : V ≤ W j) (x : Γ(M, V)) :
    localApp (m i) (t i) (hVi.trans (hM i)) (hVi.trans (hL i)) x =
      localApp (m j) (t j) (hVj.trans (hM j)) (hVj.trans (hL j)) x := by
  obtain ⟨c, hcM, hcL⟩ := hmatch i j
  set c' : Γ(Y, V) := Y.presheaf.map (homOfLE hVj).op c with hc'
  have hmres := resTop_eq_smul_of_le hVj hcM
  have htres := resTop_eq_smul_of_le hVj hcL
  set a : Γ(Y, V) := (trivEquiv M (m i) (hVi.trans (hM i))).symm x with ha
  have hx : x = a • resTop M (m i) V :=
    (DCAG.TensorPowerTrivialize.trivEquiv_symm_smul M (m i) (hVi.trans (hM i)) x).symm
  have hxj : x = (a * c') • resTop M (m j) V := by
    rw [hx, hmres, mul_smul]
  rw [localApp_eq_of_eq_smul _ _ hx, localApp_eq_of_eq_smul _ _ hxj, htres, mul_smul]

/-! ### The local morphisms of sheaves of modules -/

/-- The isomorphism `α_i` as a local morphism of sheaves of modules on `W i`. -/
def localHom (m : ι → Γ(M, ⊤)) (t : ι → Γ(L, ⊤)) (W : ι → Y.Opens)
    (hM : ∀ i, W i ≤ nonvanishingOpen Y M (m i))
    (hL : ∀ i, W i ≤ nonvanishingOpen Y L (t i)) (i : ι) :
    TopCat.Sheaf.LocalModuleHom M.val L.val (W i) where
  app _V hV :=
    ModuleCat.ofHom (localApp (m i) (t i) (hV.trans (hM i)) (hV.trans (hL i))).toLinearMap
  naturality _hV hV' s := (map_localApp _ _ hV' s).symm

/-- On an open `V ≤ W i`, the `i`-th local morphism acts on sections as `localApp`. -/
@[simp] theorem localHom_app_apply (m : ι → Γ(M, ⊤)) (t : ι → Γ(L, ⊤)) (W : ι → Y.Opens)
    (hM : ∀ i, W i ≤ nonvanishingOpen Y M (m i))
    (hL : ∀ i, W i ≤ nonvanishingOpen Y L (t i)) (i : ι) {V : Y.Opens} (hV : V ≤ W i)
    (x : Γ(M, V)) :
    (localHom m t W hM hL i).app V hV x =
      localApp (m i) (t i) (hV.trans (hM i)) (hV.trans (hL i)) x :=
  rfl

/-- The isomorphisms `α_i` of matching families agree on overlaps. -/
theorem localHom_app_eq {m : ι → Γ(M, ⊤)} {t : ι → Γ(L, ⊤)} {W : ι → Y.Opens}
    (hM : ∀ i, W i ≤ nonvanishingOpen Y M (m i))
    (hL : ∀ i, W i ≤ nonvanishingOpen Y L (t i)) (hmatch : Matching m t W) (i j : ι)
    (V : Y.Opens) (hVi : V ≤ W i) (hVj : V ≤ W j) :
    (localHom m t W hM hL i).app V hVi = (localHom m t W hM hL j).app V hVj :=
  ModuleCat.hom_ext (LinearMap.ext (localApp_congr hM hL hmatch i j hVi hVj))

/-- If `W i` lies in the nonvanishing open of `m i`, then `m i` spans `M` over `W i`. -/
theorem spansOver_of_le (m : ι → Γ(M, ⊤)) (W : ι → Y.Opens)
    (hM : ∀ i, W i ≤ nonvanishingOpen Y M (m i)) (i : ι) :
    DCAG.AlgebraicGeometry.ProjSectionsUnique.SpansOver M (m i) (W i) :=
  fun V hV x ↦
    DCAG.AlgebraicGeometry.ProjSectionsUnique.spansOver_nonvanishingOpen Y M (m i) V
      (hV.trans (hM i)) x

/-! ### The glued morphism -/

variable (m : ι → Γ(M, ⊤)) (t : ι → Γ(L, ⊤)) (W : ι → Y.Opens)
  (hM : ∀ i, W i ≤ nonvanishingOpen Y M (m i))
  (hL : ∀ i, W i ≤ nonvanishingOpen Y L (t i))
  (hcover : ⨆ i, W i = ⊤) (hmatch : Matching m t W)

/-- The morphism `M ⟶ L` glued from the isomorphisms `α_i`. -/
def glueHom : M ⟶ L :=
  ⟨TopCat.Sheaf.LocalModuleHom.gluedHom hcover L.isSheaf (localHom m t W hM hL)
    (localHom_app_eq hM hL hmatch)⟩

/-- Over an open inside `W i` the glued morphism is `α_i`. -/
theorem glueHom_app_of_le (i : ι) {V : Y.Opens} (hV : V ≤ W i) (x : Γ(M, V)) :
    (glueHom m t W hM hL hcover hmatch).app V x =
      localApp (m i) (t i) (hV.trans (hM i)) (hV.trans (hL i)) x :=
  congrArg (fun g : M.val.obj (op V) ⟶ L.val.obj (op V) ↦ g x)
    (TopCat.Sheaf.LocalModuleHom.gluedHom_app hcover L.isSheaf (localHom m t W hM hL)
      (localHom_app_eq hM hL hmatch) i V hV)

/-- The normalisation of the glued morphism, as an identity of global sections: it sends `m i` to `t
i`. -/
theorem glueHom_app_top (i : ι) : (glueHom m t W hM hL hcover hmatch).app ⊤ (m i) = t i := by
  refine TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf L.isSheaf W
    (fun _ ↦ le_top) hcover.ge fun j ↦ ?_
  obtain ⟨c, hcM, hcL⟩ := hmatch i j
  have key : resTop L ((glueHom m t W hM hL hcover hmatch).app ⊤ (m i)) (W j) =
      resTop L (t i) (W j) := by
    rw [show resTop L ((glueHom m t W hM hL hcover hmatch).app ⊤ (m i)) (W j) =
          (glueHom m t W hM hL hcover hmatch).app (W j) (resTop M (m i) (W j)) from
        DCAG.AlgebraicGeometry.ProjSectionsUnique.map_app _ le_top (m i),
      glueHom_app_of_le m t W hM hL hcover hmatch j le_rfl,
      localApp_eq_of_eq_smul _ _ hcM, ← hcL]
  exact key

/-! ### The glued isomorphism -/

/-- The glued isomorphism `α : M ≅ L` of [Stacks, Tag 01N8]. -/
def glueIso : M ≅ L where
  hom := glueHom m t W hM hL hcover hmatch
  inv := glueHom t m W hL hM hcover hmatch.symm
  hom_inv_id := by
    refine DCAG.AlgebraicGeometry.ProjSectionsUnique.hom_ext_of_spansOver m W hcover
      (spansOver_of_le m W hM) fun i ↦ ?_
    rw [Scheme.Modules.Hom.comp_app]
    change (glueHom t m W hL hM hcover hmatch.symm).app ⊤
      ((glueHom m t W hM hL hcover hmatch).app ⊤ (m i)) = _
    rw [glueHom_app_top m t W hM hL hcover hmatch i,
      glueHom_app_top t m W hL hM hcover hmatch.symm i]
    simp
  inv_hom_id := by
    refine DCAG.AlgebraicGeometry.ProjSectionsUnique.hom_ext_of_spansOver t W hcover
      (spansOver_of_le t W hL) fun i ↦ ?_
    rw [Scheme.Modules.Hom.comp_app]
    change (glueHom m t W hM hL hcover hmatch).app ⊤
      ((glueHom t m W hL hM hcover hmatch.symm).app ⊤ (t i)) = _
    rw [glueHom_app_top t m W hL hM hcover hmatch.symm i,
      glueHom_app_top m t W hM hL hcover hmatch i]
    simp

/-- The forward morphism of `glueIso` is `glueHom m t W`. -/
@[simp] theorem glueIso_hom : (glueIso m t W hM hL hcover hmatch).hom =
    glueHom m t W hM hL hcover hmatch := rfl

/-- The inverse of `glueIso` is the glued morphism `glueHom t m W` with the families exchanged. -/
@[simp] theorem glueIso_inv : (glueIso m t W hM hL hcover hmatch).inv =
    glueHom t m W hL hM hcover hmatch.symm := rfl

/-- `α (m i) = t i` for every `i`. -/
theorem glueIso_hom_app_top (i : ι) :
    (glueIso m t W hM hL hcover hmatch).hom.app ⊤ (m i) = t i :=
  glueHom_app_top m t W hM hL hcover hmatch i

end Invertible

end DCAG.AlgebraicGeometry.ProjChartAlpha
