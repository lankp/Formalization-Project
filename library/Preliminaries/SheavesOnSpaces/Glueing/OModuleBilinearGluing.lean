/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Glueing/OModuleBilinearGluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Preliminaries.ModulesOnSites.Sheaf.Algebras
public import Preliminaries.SheavesOnSpaces.Glueing.OModuleMapGluing

/-!
# Glueing bilinear maps and sections of sheaves of modules

Let `𝒪` be a presheaf of rings on a space `X` with an open covering `U i`.

## Main definitions

* `TopCat.Sheaf.LocalBilinearMap`: a bilinear map `M|_U × N|_U ⟶ P|_U`.
* `TopCat.Sheaf.LocalBilinearMap.gluedBilinearMap`: the bilinear map `M × N ⟶ P` given by bilinear
  maps on the `U i` that agree on the intersections.
* `TopCat.Sheaf.LocalSectionData`: a section of `M|_U`.
* `TopCat.Sheaf.LocalSectionData.gluedSections`: the global section of `M` given by sections on
  the `U i` that agree on the intersections.

## References

* [Stacks Project, Tag 00AN](https://stacks.math.columbia.edu/tag/00AN)
* [Stacks Project, Tag 04TN](https://stacks.math.columbia.edu/tag/04TN)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace TopCat.Sheaf

variable {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}

/-- The restriction from `V` to `W` and then to `W ⊓ U` is that through `V ⊓ U`. -/
private theorem resLE_inf_le_left_resLE {M : PresheafOfModules.{u} 𝒪} {U V W : Opens X}
    (hWV : W ≤ V) (x : M.obj (op V)) :
    M.resLE (inf_le_left : W ⊓ U ≤ W) (M.resLE hWV x)
      = M.resLE (inf_le_inf_right U hWV) (M.resLE (inf_le_left : V ⊓ U ≤ V) x) := by
  rw [M.resLE_resLE, M.resLE_resLE]

/-- A bilinear map `M|_U × N|_U ⟶ P|_U`: bilinear maps `M(V) × N(V) → P(V)` for the open subsets `V
≤ U` that are compatible with restriction. -/
structure LocalBilinearMap (M N P : PresheafOfModules.{u} 𝒪) (U : Opens X) where
  /-- The biadditive map on sections over an open `V ≤ U`. -/
  app : ∀ (V : Opens X), V ≤ U → M.obj (op V) →+ N.obj (op V) →+ P.obj (op V)
  /-- Linearity over `𝒪(V)` in the first variable. -/
  map_smul_left : ∀ (V : Opens X) (hV : V ≤ U) (r : 𝒪.obj (op V)) (s : M.obj (op V))
    (t : N.obj (op V)), app V hV (r • s) t = r • app V hV s t
  /-- Linearity over `𝒪(V)` in the second variable. -/
  map_smul_right : ∀ (V : Opens X) (hV : V ≤ U) (r : 𝒪.obj (op V)) (s : M.obj (op V))
    (t : N.obj (op V)), app V hV s (r • t) = r • app V hV s t
  /-- Compatibility with the restriction maps of `M`, `N` and `P`. -/
  naturality : ∀ {V W : Opens X} (hV : V ≤ U) (hWV : W ≤ V) (s : M.obj (op V))
    (t : N.obj (op V)), app W (hWV.trans hV) (M.resLE hWV s) (N.resLE hWV t)
      = P.resLE hWV (app V hV s t)

namespace LocalBilinearMap

variable {M N P : PresheafOfModules.{u} 𝒪}

/-- A bilinear map on `U` is additive in the first variable. -/
theorem app_add_left {U : Opens X} (g : LocalBilinearMap M N P U) (V : Opens X) (hV : V ≤ U)
    (s s' : M.obj (op V)) (t : N.obj (op V)) :
    g.app V hV (s + s') t = g.app V hV s t + g.app V hV s' t := by
  rw [map_add]; rfl

/-- A bilinear map on `U` is additive in the second variable. -/
theorem app_add_right {U : Opens X} (g : LocalBilinearMap M N P U) (V : Opens X) (hV : V ≤ U)
    (s : M.obj (op V)) (t t' : N.obj (op V)) :
    g.app V hV s (t + t') = g.app V hV s t + g.app V hV s t' :=
  map_add (g.app V hV s) t t'

variable {ι : Type u} {U : ι → Opens X}

/-- The value of `f i` at the restrictions of `s` and `t` to `V ⊓ U i`. -/
noncomputable def localValue (f : ∀ i, LocalBilinearMap M N P (U i)) {V : Opens X}
    (s : M.obj (op V)) (t : N.obj (op V)) (i : ι) : P.obj (op (V ⊓ U i)) :=
  (f i).app (V ⊓ U i) inf_le_right (M.resLE (inf_le_left : V ⊓ U i ≤ V) s)
    (N.resLE (inf_le_left : V ⊓ U i ≤ V) t)

/-- The section `localValue` is additive in `s`. -/
theorem localValue_add_left (f : ∀ i, LocalBilinearMap M N P (U i)) {V : Opens X}
    (s s' : M.obj (op V)) (t : N.obj (op V)) (i : ι) :
    localValue f (s + s') t i = localValue f s t i + localValue f s' t i := by
  rw [localValue, localValue, localValue, map_add (M.resLE (inf_le_left : V ⊓ U i ≤ V)) s s',
    (f i).app_add_left]

/-- The section `localValue` is additive in `t`. -/
theorem localValue_add_right (f : ∀ i, LocalBilinearMap M N P (U i)) {V : Opens X}
    (s : M.obj (op V)) (t t' : N.obj (op V)) (i : ι) :
    localValue f s (t + t') i = localValue f s t i + localValue f s t' i := by
  rw [localValue, localValue, localValue, map_add (N.resLE (inf_le_left : V ⊓ U i ≤ V)) t t',
    (f i).app_add_right]

/-- The section `localValue` is semilinear in `s`. -/
theorem localValue_smul_left (f : ∀ i, LocalBilinearMap M N P (U i)) {V : Opens X}
    (r : 𝒪.obj (op V)) (s : M.obj (op V)) (t : N.obj (op V)) (i : ι) :
    localValue f (r • s) t i
      = (𝒪.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op).hom r • localValue f s t i := by
  rw [localValue, localValue, map_smulₛₗ (M.resLE (inf_le_left : V ⊓ U i ≤ V)) r s,
    (f i).map_smul_left]

/-- The section `localValue` is semilinear in `t`. -/
theorem localValue_smul_right (f : ∀ i, LocalBilinearMap M N P (U i)) {V : Opens X}
    (r : 𝒪.obj (op V)) (s : M.obj (op V)) (t : N.obj (op V)) (i : ι) :
    localValue f s (r • t) i
      = (𝒪.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op).hom r • localValue f s t i := by
  rw [localValue, localValue, map_smulₛₗ (N.resLE (inf_le_left : V ⊓ U i ≤ V)) r t,
    (f i).map_smul_right]

/-- The values of the `f i` at the restrictions of `s` and `t` agree on the intersections. -/
theorem resLE_localValue_eq (f : ∀ i, LocalBilinearMap M N P (U i))
    (hf : ∀ (i j : ι) (V : Opens X) (hVi : V ≤ U i) (hVj : V ≤ U j),
      (f i).app V hVi = (f j).app V hVj)
    {V : Opens X} (s : M.obj (op V)) (t : N.obj (op V)) (i j : ι) {Z : Opens X}
    (hi : Z ≤ V ⊓ U i) (hj : Z ≤ V ⊓ U j) :
    P.resLE hi (localValue f s t i) = P.resLE hj (localValue f s t j) := by
  rw [localValue, localValue, ← (f i).naturality inf_le_right hi,
    ← (f j).naturality inf_le_right hj, M.resLE_resLE, M.resLE_resLE, N.resLE_resLE,
    N.resLE_resLE, hf i j Z (hi.trans inf_le_right) (hj.trans inf_le_right)]

variable (hU : ⨆ i, U i = ⊤)
  (hP : CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X) P.presheaf)
  (f : ∀ i, LocalBilinearMap M N P (U i))
  (hf : ∀ (i j : ι) (V : Opens X) (hVi : V ≤ U i) (hVj : V ≤ U j),
    (f i).app V hVi = (f j).app V hVj)

/-- The section of `P` over `V` that restricts to `localValue f s t i` on `V ⊓ U i`. -/
noncomputable def gluedValue (V : Opens X) (s : M.obj (op V)) (t : N.obj (op V)) :
    P.obj (op V) :=
  (existsUnique_gluing_of_isSheafPresheaf hP (fun i ↦ V ⊓ U i) (fun _ ↦ inf_le_left)
    (le_iSup_inf hU V) (localValue f s t)
    (fun k l ↦ resLE_localValue_eq f hf s t k l inf_le_left inf_le_right)).choose

/-- The restriction of `gluedValue` to `V ⊓ U i` is `localValue f s t i`. -/
theorem resLE_gluedValue (V : Opens X) (s : M.obj (op V)) (t : N.obj (op V)) (i : ι) :
    P.resLE (inf_le_left : V ⊓ U i ≤ V) (gluedValue hU hP f hf V s t) = localValue f s t i :=
  (existsUnique_gluing_of_isSheafPresheaf hP (fun i ↦ V ⊓ U i) (fun _ ↦ inf_le_left)
    (le_iSup_inf hU V) (localValue f s t)
    (fun k l ↦ resLE_localValue_eq f hf s t k l inf_le_left inf_le_right)).choose_spec.1 i

/-- A section that restricts to `localValue f s t i` on every `V ⊓ U i` is `gluedValue`. -/
theorem eq_gluedValue {V : Opens X} {s : M.obj (op V)} {t : N.obj (op V)} (y : P.obj (op V))
    (hy : ∀ i, P.resLE (inf_le_left : V ⊓ U i ≤ V) y = localValue f s t i) :
    y = gluedValue hU hP f hf V s t :=
  eq_of_locally_eq_of_isSheafPresheaf hP (fun i ↦ V ⊓ U i) (fun _ ↦ inf_le_left)
    (le_iSup_inf hU V) fun i ↦ (hy i).trans (resLE_gluedValue hU hP f hf V s t i).symm

/-- The section `gluedValue` is additive in `s`. -/
theorem gluedValue_add_left {V : Opens X} (s s' : M.obj (op V)) (t : N.obj (op V)) :
    gluedValue hU hP f hf V (s + s') t
      = gluedValue hU hP f hf V s t + gluedValue hU hP f hf V s' t :=
  (eq_gluedValue hU hP f hf _ fun i ↦ by
    rw [map_add (P.resLE (inf_le_left : V ⊓ U i ≤ V)), resLE_gluedValue hU hP f hf V s t i,
      resLE_gluedValue hU hP f hf V s' t i, localValue_add_left f s s' t i]).symm

/-- The section `gluedValue` is additive in `t`. -/
theorem gluedValue_add_right {V : Opens X} (s : M.obj (op V)) (t t' : N.obj (op V)) :
    gluedValue hU hP f hf V s (t + t')
      = gluedValue hU hP f hf V s t + gluedValue hU hP f hf V s t' :=
  (eq_gluedValue hU hP f hf _ fun i ↦ by
    rw [map_add (P.resLE (inf_le_left : V ⊓ U i ≤ V)), resLE_gluedValue hU hP f hf V s t i,
      resLE_gluedValue hU hP f hf V s t' i, localValue_add_right f s t t' i]).symm

/-- The section `gluedValue` is linear in `s`. -/
theorem gluedValue_smul_left {V : Opens X} (r : 𝒪.obj (op V)) (s : M.obj (op V))
    (t : N.obj (op V)) :
    gluedValue hU hP f hf V (r • s) t = r • gluedValue hU hP f hf V s t :=
  (eq_gluedValue hU hP f hf _ fun i ↦ by
    rw [map_smulₛₗ (P.resLE (inf_le_left : V ⊓ U i ≤ V)) r,
      resLE_gluedValue hU hP f hf V s t i, localValue_smul_left f r s t i]).symm

/-- The section `gluedValue` is linear in `t`. -/
theorem gluedValue_smul_right {V : Opens X} (r : 𝒪.obj (op V)) (s : M.obj (op V))
    (t : N.obj (op V)) :
    gluedValue hU hP f hf V s (r • t) = r • gluedValue hU hP f hf V s t :=
  (eq_gluedValue hU hP f hf _ fun i ↦ by
    rw [map_smulₛₗ (P.resLE (inf_le_left : V ⊓ U i ≤ V)) r,
      resLE_gluedValue hU hP f hf V s t i, localValue_smul_right f r s t i]).symm

/-- The section `gluedValue` is compatible with restriction. -/
theorem gluedValue_resLE {V W : Opens X} (hWV : W ≤ V) (s : M.obj (op V)) (t : N.obj (op V)) :
    gluedValue hU hP f hf W (M.resLE hWV s) (N.resLE hWV t)
      = P.resLE hWV (gluedValue hU hP f hf V s t) := by
  refine (eq_gluedValue hU hP f hf _ fun i ↦ ?_).symm
  have hk : W ⊓ U i ≤ V ⊓ U i := inf_le_inf_right (U i) hWV
  rw [resLE_inf_le_left_resLE hWV, resLE_gluedValue hU hP f hf V s t i, localValue, localValue,
    ← (f i).naturality inf_le_right hk, M.resLE_resLE, M.resLE_resLE, N.resLE_resLE,
    N.resLE_resLE]

/-- For `V ≤ U i` the section `gluedValue` is the value of `f i` at `s` and `t`. -/
theorem gluedValue_eq_app {i : ι} {V : Opens X} (hV : V ≤ U i) (s : M.obj (op V))
    (t : N.obj (op V)) :
    gluedValue hU hP f hf V s t = (f i).app V hV s t :=
  (eq_gluedValue hU hP f hf _ fun j ↦ by
    rw [← (f i).naturality hV (inf_le_left : V ⊓ U j ≤ V), localValue,
      hf i j (V ⊓ U j) (inf_le_left.trans hV) inf_le_right]).symm

/-- The bilinear map `M × N ⟶ P` given by bilinear maps on the `U i` that agree on the
intersections. -/
noncomputable def gluedBilinearMap : DCAG.BilinearMap M N P where
  app Y := AddMonoidHom.mk'
    (fun s ↦ AddMonoidHom.mk' (fun t ↦ gluedValue hU hP f hf Y.unop s t)
      (gluedValue_add_right hU hP f hf s))
    (fun s s' ↦ AddMonoidHom.ext (gluedValue_add_left hU hP f hf s s'))
  map_smul_left _Y r s t := gluedValue_smul_left hU hP f hf r s t
  map_smul_right _Y r s t := gluedValue_smul_right hU hP f hf r s t
  naturality {_Y _Z} g s t := by
    rw [show g = (homOfLE (Quiver.Hom.unop g).le).op from Subsingleton.elim _ _]
    exact (gluedValue_resLE hU hP f hf (Quiver.Hom.unop g).le s t).symm

/-- The restriction of the glued bilinear map to `U i` is `f i`. -/
theorem gluedBilinearMap_app (i : ι) (V : Opens X) (hV : V ≤ U i) (s : M.obj (op V))
    (t : N.obj (op V)) :
    (gluedBilinearMap hU hP f hf).app (op V) s t = (f i).app V hV s t :=
  gluedValue_eq_app hU hP f hf hV s t

end LocalBilinearMap

/-- A bilinear map of presheaves of modules is compatible with restriction. -/
theorem bilinear_app_resLE {M N P : PresheafOfModules.{u} 𝒪} (β : DCAG.BilinearMap M N P)
    {V W : Opens X} (h : W ≤ V) (s : M.obj (op V)) (t : N.obj (op V)) :
    β.app (op W) (M.resLE h s) (N.resLE h t) = P.resLE h (β.app (op V) s t) :=
  (β.naturality (homOfLE h).op s t).symm

/-- A section of `M|_U`: sections of `M` over the open subsets `V ≤ U` that are compatible with
restriction. -/
structure LocalSectionData (M : PresheafOfModules.{u} 𝒪) (U : Opens X) where
  /-- The section over an open `V ≤ U`. -/
  app : ∀ (V : Opens X), V ≤ U → M.obj (op V)
  /-- Compatibility with the restriction maps of `M`. -/
  naturality : ∀ {V W : Opens X} (hV : V ≤ U) (hWV : W ≤ V),
    M.resLE hWV (app V hV) = app W (hWV.trans hV)

namespace LocalSectionData

variable {M : PresheafOfModules.{u} 𝒪} {ι : Type u} {U : ι → Opens X}

/-- The restriction of `f i` to `V ⊓ U i`. -/
def localValue (f : ∀ i, LocalSectionData M (U i)) (V : Opens X) (i : ι) :
    M.obj (op (V ⊓ U i)) :=
  (f i).app (V ⊓ U i) inf_le_right

/-- The sections `localValue f V i` agree on the intersections. -/
theorem resLE_localValue_eq (f : ∀ i, LocalSectionData M (U i))
    (hf : ∀ (i j : ι) (V : Opens X) (hVi : V ≤ U i) (hVj : V ≤ U j),
      (f i).app V hVi = (f j).app V hVj)
    (V : Opens X) (i j : ι) {Z : Opens X} (hi : Z ≤ V ⊓ U i) (hj : Z ≤ V ⊓ U j) :
    M.resLE hi (localValue f V i) = M.resLE hj (localValue f V j) := by
  rw [localValue, localValue, (f i).naturality inf_le_right hi,
    (f j).naturality inf_le_right hj, hf i j Z (hi.trans inf_le_right) (hj.trans inf_le_right)]

variable (hU : ⨆ i, U i = ⊤)
  (hM : CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X) M.presheaf)
  (f : ∀ i, LocalSectionData M (U i))
  (hf : ∀ (i j : ι) (V : Opens X) (hVi : V ≤ U i) (hVj : V ≤ U j),
    (f i).app V hVi = (f j).app V hVj)

/-- The section of `M` over `V` that restricts to `f i` on `V ⊓ U i`. -/
noncomputable def gluedValue (V : Opens X) : M.obj (op V) :=
  (existsUnique_gluing_of_isSheafPresheaf hM (fun i ↦ V ⊓ U i) (fun _ ↦ inf_le_left)
    (le_iSup_inf hU V) (localValue f V)
    (fun k l ↦ resLE_localValue_eq f hf V k l inf_le_left inf_le_right)).choose

/-- The restriction of `gluedValue` to `V ⊓ U i` is `localValue f V i`. -/
theorem resLE_gluedValue (V : Opens X) (i : ι) :
    M.resLE (inf_le_left : V ⊓ U i ≤ V) (gluedValue hU hM f hf V) = localValue f V i :=
  (existsUnique_gluing_of_isSheafPresheaf hM (fun i ↦ V ⊓ U i) (fun _ ↦ inf_le_left)
    (le_iSup_inf hU V) (localValue f V)
    (fun k l ↦ resLE_localValue_eq f hf V k l inf_le_left inf_le_right)).choose_spec.1 i

/-- A section that restricts to `localValue f V i` on every `V ⊓ U i` is `gluedValue`. -/
theorem eq_gluedValue {V : Opens X} (y : M.obj (op V))
    (hy : ∀ i, M.resLE (inf_le_left : V ⊓ U i ≤ V) y = localValue f V i) :
    y = gluedValue hU hM f hf V :=
  eq_of_locally_eq_of_isSheafPresheaf hM (fun i ↦ V ⊓ U i) (fun _ ↦ inf_le_left)
    (le_iSup_inf hU V) fun i ↦ (hy i).trans (resLE_gluedValue hU hM f hf V i).symm

/-- The sections `gluedValue` are compatible with restriction. -/
theorem gluedValue_resLE {V W : Opens X} (hWV : W ≤ V) :
    M.resLE hWV (gluedValue hU hM f hf V) = gluedValue hU hM f hf W := by
  refine eq_gluedValue hU hM f hf _ fun i ↦ ?_
  have hk : W ⊓ U i ≤ V ⊓ U i := inf_le_inf_right (U i) hWV
  rw [resLE_inf_le_left_resLE hWV, resLE_gluedValue hU hM f hf V i, localValue, localValue,
    (f i).naturality inf_le_right hk]

/-- For `V ≤ U i` the section `gluedValue` is that given by `f i`. -/
theorem gluedValue_eq_app {i : ι} {V : Opens X} (hV : V ≤ U i) :
    gluedValue hU hM f hf V = (f i).app V hV :=
  (eq_gluedValue hU hM f hf _ fun j ↦ by
    rw [localValue, (f i).naturality hV (inf_le_left : V ⊓ U j ≤ V),
      hf i j (V ⊓ U j) (inf_le_left.trans hV) inf_le_right]).symm

/-- The global section of `M` given by sections on the `U i` that agree on the intersections. -/
noncomputable def gluedSections : M.sections :=
  M.sectionsMk (fun Y ↦ gluedValue hU hM f hf Y.unop) (by
    intro _Y _Z g
    rw [show g = (homOfLE (Quiver.Hom.unop g).le).op from Subsingleton.elim _ _]
    exact gluedValue_resLE hU hM f hf (Quiver.Hom.unop g).le)

/-- The restriction of the glued section to `U i` is `f i`. -/
theorem gluedSections_eval (i : ι) (V : Opens X) (hV : V ≤ U i) :
    (gluedSections hU hM f hf).eval (op V) = (f i).app V hV :=
  gluedValue_eq_app hU hM f hf hV

end LocalSectionData

end TopCat.Sheaf
