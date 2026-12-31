/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Glueing/MapGluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.ReflectsIso
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Glueing morphisms of sheaves of sets

Let `F` and `G` be sheaves of sets on a space `X` with an open covering `U i`.

## Main definitions

* `TopCat.Sheaf.LocalSheafHom`: a morphism `F|_U ⟶ G|_U`, given by maps `F(V) → G(V)` for `V ≤ U`.

## Main results

* `TopCat.Sheaf.existsUnique_hom_of_localHom`: morphisms `F|_{U i} ⟶ G|_{U i}` that agree on the
  intersections come from a unique morphism `F ⟶ G`.

## References

* [Stacks Project, Tag 04TN](https://stacks.math.columbia.edu/tag/04TN)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace TopCat.Sheaf

/-- A morphism `F|_U ⟶ G|_U`: maps `F(V) → G(V)` for the open subsets `V ≤ U` that are compatible
with restriction. -/
structure LocalSheafHom {X : TopCat.{u}} (F G : TopCat.Sheaf (Type u) X)
    (U : Opens X) where
  /-- Component on an open `V ≤ U`. -/
  app : ∀ (V : Opens X), V ≤ U → F.obj.obj (op V) → G.obj.obj (op V)
  /-- Naturality with respect to the restriction maps of `F` and `G`. -/
  naturality : ∀ (V W : Opens X) (hV : V ≤ U) (hW : W ≤ U) (i : W ⟶ V)
      (s : F.obj.obj (op V)),
    G.obj.map i.op (app V hV s) = app W hW (F.obj.map i.op s)

/-- The restriction of a section to `C` does not depend on the open subset in between. -/
private lemma map_map_eq {X : TopCat.{u}} (P : (Opens X)ᵒᵖ ⥤ Type u) {A B B' C : Opens X}
    (g : B ⟶ A) (f : C ⟶ B) (g' : B' ⟶ A) (f' : C ⟶ B') (s : P.obj (op A)) :
    P.map f.op (P.map g.op s) = P.map f'.op (P.map g'.op s) := by
  rw [← types_comp_apply (P.map g.op) (P.map f.op) s,
    ← types_comp_apply (P.map g'.op) (P.map f'.op) s, ← P.map_comp, ← P.map_comp]
  congr 1

/-- Two sections of `G` over `V` are equal if their restrictions to all `V ⊓ U i` are. -/
private lemma eq_of_eq_inf {ι : Type*} {X : TopCat.{u}} {U : ι → Opens X}
    (hU : ⨆ i, U i = ⊤) (G : TopCat.Sheaf (Type u) X) {V : Opens X}
    {t t' : G.obj.obj (op V)}
    (h : ∀ i, G.obj.map (Opens.infLELeft V (U i)).op t =
      G.obj.map (Opens.infLELeft V (U i)).op t') :
    t = t' :=
  Sheaf.eq_of_locally_eq' G (fun i ↦ V ⊓ U i) V (fun i ↦ Opens.infLELeft V (U i))
    (by rw [← inf_iSup_eq, hU, inf_top_eq]) _ _ h

/-- The images under `φ i` of the restrictions of `s ∈ F(V)` to `V ⊓ U i` agree on the
intersections. -/
private lemma local_sections_compatible {ι : Type*} {X : TopCat.{u}}
    {U : ι → Opens X} {F G : TopCat.Sheaf (Type u) X}
    {φ : (i : ι) → LocalSheafHom F G (U i)}
    (hφ : ∀ i j (V : Opens X) (hVi : V ≤ U i) (hVj : V ≤ U j),
      (φ i).app V hVi = (φ j).app V hVj)
    (V : Opens X) (s : F.obj.obj (op V)) :
    Presheaf.IsCompatible G.obj (fun i ↦ V ⊓ U i)
      (fun i ↦ (φ i).app (V ⊓ U i) inf_le_right (F.obj.map (Opens.infLELeft V (U i)).op s)) := by
  intro i j
  dsimp only
  rw [(φ i).naturality (V ⊓ U i) ((V ⊓ U i) ⊓ (V ⊓ U j)) inf_le_right
    (inf_le_left.trans inf_le_right) (Opens.infLELeft (V ⊓ U i) (V ⊓ U j)),
    (φ j).naturality (V ⊓ U j) ((V ⊓ U i) ⊓ (V ⊓ U j)) inf_le_right
    (inf_le_right.trans inf_le_right) (Opens.infLERight (V ⊓ U i) (V ⊓ U j)),
    hφ i j _ (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)]
  congr 1
  exact map_map_eq F.obj _ _ _ _ s

/-- The images under `φ i` of the restrictions of `s ∈ F(V)` to `V ⊓ U i` come from a unique section
of `G` over `V`. -/
private lemma glue_local_sections {ι : Type*} {X : TopCat.{u}}
    {U : ι → Opens X} (hU : ⨆ i, U i = ⊤) {F G : TopCat.Sheaf (Type u) X}
    {φ : (i : ι) → LocalSheafHom F G (U i)}
    (hφ : ∀ i j (V : Opens X) (hVi : V ≤ U i) (hVj : V ≤ U j),
      (φ i).app V hVi = (φ j).app V hVj)
    (V : Opens X) (s : F.obj.obj (op V)) :
    ∃! t : G.obj.obj (op V), ∀ i, G.obj.map (Opens.infLELeft V (U i)).op t =
      (φ i).app (V ⊓ U i) inf_le_right (F.obj.map (Opens.infLELeft V (U i)).op s) :=
  Sheaf.existsUnique_gluing' G (fun i ↦ V ⊓ U i) V
    (fun i ↦ Opens.infLELeft V (U i))
    (by rw [← inf_iSup_eq, hU, inf_top_eq])
    _ (local_sections_compatible hφ V s)

/-- Maps `F(V) → G(V)` that are given by `φ i` on `V ⊓ U i` are compatible with restriction. -/
private lemma glued_morphism_natural {ι : Type*} {X : TopCat.{u}}
    {U : ι → Opens X} (hU : ⨆ i, U i = ⊤) {F G : TopCat.Sheaf (Type u) X}
    {φ : (i : ι) → LocalSheafHom F G (U i)}
    (ψApp : ∀ V : Opens X, F.obj.obj (op V) → G.obj.obj (op V))
    (hψGlue : ∀ (V : Opens X) (s : F.obj.obj (op V)) (i : ι),
      G.obj.map (Opens.infLELeft V (U i)).op (ψApp V s) =
        (φ i).app (V ⊓ U i) inf_le_right (F.obj.map (Opens.infLELeft V (U i)).op s))
    (V W : Opens X) (h : W ⟶ V) (s : F.obj.obj (op V)) :
    G.obj.map h.op (ψApp V s) = ψApp W (F.obj.map h.op s) := by
  refine eq_of_eq_inf hU G fun i ↦ ?_
  rw [hψGlue W (F.obj.map h.op s) i,
    ← types_comp_apply (G.obj.map h.op) (G.obj.map (Opens.infLELeft W (U i)).op) (ψApp V s),
    ← G.obj.map_comp]
  let k : W ⊓ U i ⟶ V ⊓ U i := homOfLE (inf_le_inf_right _ (Quiver.Hom.le h))
  have hfactor : h.op ≫ (Opens.infLELeft W (U i)).op = (Opens.infLELeft V (U i)).op ≫ k.op :=
    Subsingleton.elim _ _
  rw [hfactor, G.obj.map_comp, types_comp_apply, hψGlue V s i,
    (φ i).naturality (V ⊓ U i) (W ⊓ U i) inf_le_right inf_le_right k]
  congr 1
  exact map_map_eq F.obj _ _ _ _ s

/-- A map `F(V) → G(V)` that is given by `φ i` on `V ⊓ U i` is `φ i` for `V ≤ U i`. -/
private lemma glued_morphism_restricts {ι : Type*} {X : TopCat.{u}}
    {U : ι → Opens X} (hU : ⨆ i, U i = ⊤) {F G : TopCat.Sheaf (Type u) X}
    {φ : (i : ι) → LocalSheafHom F G (U i)}
    (hφ : ∀ i j (V : Opens X) (hVi : V ≤ U i) (hVj : V ≤ U j),
      (φ i).app V hVi = (φ j).app V hVj)
    (ψApp : ∀ V : Opens X, F.obj.obj (op V) → G.obj.obj (op V))
    (hψGlue : ∀ (V : Opens X) (s : F.obj.obj (op V)) (i : ι),
      G.obj.map (Opens.infLELeft V (U i)).op (ψApp V s) =
        (φ i).app (V ⊓ U i) inf_le_right (F.obj.map (Opens.infLELeft V (U i)).op s))
    (i : ι) (V : Opens X) (hV : V ≤ U i) (s : F.obj.obj (op V)) :
    ψApp V s = (φ i).app V hV s := by
  have huniq := (glue_local_sections hU hφ V s).choose_spec.2
  have hφi_glues : ∀ j, G.obj.map (Opens.infLELeft V (U j)).op ((φ i).app V hV s) =
      (φ j).app (V ⊓ U j) inf_le_right (F.obj.map (Opens.infLELeft V (U j)).op s) := by
    intro j
    rw [(φ i).naturality V (V ⊓ U j) hV (inf_le_left.trans hV) (Opens.infLELeft V (U j))]
    exact congrFun (hφ i j (V ⊓ U j) (inf_le_left.trans hV) inf_le_right) _
  exact (huniq _ (fun j ↦ hψGlue V s j)).trans (huniq _ hφi_glues).symm

/-- Two morphisms `F ⟶ G` with restriction `φ i` to every `U i` are equal. -/
private lemma glued_morphism_unique {ι : Type*} {X : TopCat.{u}}
    {U : ι → Opens X} (hU : ⨆ i, U i = ⊤) {F G : TopCat.Sheaf (Type u) X}
    {φ : (i : ι) → LocalSheafHom F G (U i)}
    (ψ ψ' : F ⟶ G)
    (hψ : ∀ i (V : Opens X) (hV : V ≤ U i), ψ.1.app (op V) = (φ i).app V hV)
    (hψ' : ∀ i (V : Opens X) (hV : V ≤ U i), ψ'.1.app (op V) = (φ i).app V hV) :
    ψ = ψ' := by
  apply InducedCategory.Hom.ext
  apply NatTrans.ext
  funext V
  refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  refine eq_of_eq_inf hU G fun i ↦ ?_
  rw [(NatTrans.naturality_apply ψ.1 (Opens.infLELeft V.unop (U i)).op s).symm,
    (NatTrans.naturality_apply ψ'.1 (Opens.infLELeft V.unop (U i)).op s).symm,
    congrFun (hψ i (V.unop ⊓ U i) inf_le_right), congrFun (hψ' i (V.unop ⊓ U i) inf_le_right)]

/-- Let `U i` be an open covering of `X`. Morphisms `F|_{U i} ⟶ G|_{U i}` that agree on the
intersections come from a unique morphism `F ⟶ G`. -/
@[stacks 04TN]
theorem existsUnique_hom_of_localHom {ι : Type*} {X : TopCat.{u}}
    (U : ι → Opens X) (hU : ⨆ i, U i = ⊤)
    (F G : TopCat.Sheaf (Type u) X)
    (φ : (i : ι) → LocalSheafHom F G (U i))
    (hφ : ∀ i j (V : Opens X) (hVi : V ≤ U i) (hVj : V ≤ U j),
      (φ i).app V hVi = (φ j).app V hVj) :
    ∃! ψ : F ⟶ G, ∀ i (V : Opens X) (hV : V ≤ U i),
      ψ.1.app (op V) = (φ i).app V hV := by
  have hglue := glue_local_sections hU hφ
  set ψApp : ∀ V : Opens X, F.obj.obj (op V) → G.obj.obj (op V) :=
    fun V s ↦ (hglue V s).choose
  have hψGlue : ∀ (V : Opens X) (s : F.obj.obj (op V)) (i : ι),
      G.obj.map (Opens.infLELeft V (U i)).op (ψApp V s) =
        (φ i).app (V ⊓ U i) inf_le_right (F.obj.map (Opens.infLELeft V (U i)).op s) :=
    fun V s i ↦ (hglue V s).choose_spec.1 i
  have hψNat : ∀ ⦃V₁ V₂ : (Opens X)ᵒᵖ⦄ (f : V₁ ⟶ V₂),
      F.obj.map f ≫ (fun W ↦ TypeCat.ofHom (ψApp W.unop)) V₂ =
        (fun W ↦ TypeCat.ofHom (ψApp W.unop)) V₁ ≫ G.obj.map f := by
    intro V₁ V₂ f
    ext s
    exact (glued_morphism_natural hU ψApp hψGlue V₁.unop V₂.unop f.unop s).symm
  have hrestr : ∀ i (V : Opens X) (hV : V ≤ U i),
      (⟨⟨fun W ↦ TypeCat.ofHom (ψApp W.unop), hψNat⟩⟩ : F ⟶ G).1.app (op V) =
        (φ i).app V hV := by
    intro i V hV
    funext s
    exact glued_morphism_restricts hU hφ ψApp hψGlue i V hV s
  exact ⟨⟨⟨fun W ↦ TypeCat.ofHom (ψApp W.unop), hψNat⟩⟩, hrestr,
    fun ψ' hψ' ↦ glued_morphism_unique hU ψ' _ hψ' hrestr⟩

end TopCat.Sheaf
