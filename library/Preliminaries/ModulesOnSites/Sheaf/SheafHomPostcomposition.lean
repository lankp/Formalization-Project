/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafHomPostcomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafHomPrecomposition

/-!
# Postcomposition on the internal Hom

## References

* [Stacks Project, Tag 01CO](https://stacks.math.columbia.edu/tag/01CO)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.SheafOfModules

variable {X : TopCat.{u}} {Rc : TopCat.Sheaf CommRingCat.{u} X}

section Restrict

variable (F G : SheafOfModules.{u} (structureSheaf Rc))
  {G₁ : SheafOfModules.{u} (structureSheaf Rc)}

/-- Restriction to `V ≤ U` respects postcomposition. -/
lemma restrictOverHom_comp_right {U V : Opens X} (hVU : V ≤ U) (u : G ⟶ G₁)
    (f : F.over U ⟶ G.over U) :
    restrictOverHom F G hVU f ≫ u.over V = restrictOverHom F G₁ hVU (f ≫ u.over U) := by
  ext W y
  rfl

/-- Multiplication by a section commutes with morphisms of sheaves of modules. -/
lemma overSmul_comp (U : Opens X) (r : (structureSheaf Rc).obj.obj (op U)) (u : G ⟶ G₁) :
    overSmul G U r ≫ u.over U = u.over U ≫ overSmul G₁ U r := by
  ext W y
  change (u.over U).val.app W ((overSmul G U r).val.app W y) =
    (overSmul G₁ U r).val.app W ((u.over U).val.app W y)
  rw [overSmul_app, overSmul_app]
  exact ((u.over U).val.app W).hom.map_smul _ y

end Restrict

end DCAG.SheafOfModules

namespace SheafHom

open DCAG.SheafOfModules

variable {X : TopCat.{u}} {Rc : TopCat.Sheaf CommRingCat.{u} X}
  {F G G₁ G₂ : SheafOfModules.{u} (structureSheaf Rc)}

/-- The postcomposition with `u` on internal Homs is unique. -/
lemma eq_of_isPostcomp {u : G ⟶ G₁} {H : SheafHom Rc F G} {H' : SheafHom Rc F G₁}
    {m m' : H.obj ⟶ H'.obj} (hm : IsPostcomp Rc u H H' m) (hm' : IsPostcomp Rc u H H' m') :
    m = m' := by
  ext U s
  exact (H'.sectionsEquiv U.unop).injective ((hm U.unop s).trans (hm' U.unop s).symm)

/-- The map of `postcomp` on sections is additive. -/
lemma postcomp_add (u : G ⟶ G₁) (H : SheafHom Rc F G) (H' : SheafHom Rc F G₁)
    (U : Opens X) (s t : H.obj.val.obj (op U)) :
    (H'.sectionsEquiv U).symm (H.sectionsEquiv U (s + t) ≫ u.over U) =
      (H'.sectionsEquiv U).symm (H.sectionsEquiv U s ≫ u.over U) +
        (H'.sectionsEquiv U).symm (H.sectionsEquiv U t ≫ u.over U) := by
  refine Eq.trans (congrArg (H'.sectionsEquiv U).symm
    (Eq.trans (congrArg (· ≫ u.over U) (map_add (H.sectionsEquiv U) s t))
      (Preadditive.add_comp _ _ _ _ _ _))) ?_
  exact map_add (H'.sectionsEquiv U).symm _ _

/-- The map of `postcomp` on sections is compatible with restriction. -/
lemma postcomp_restrict (u : G ⟶ G₁) (H : SheafHom Rc F G) (H' : SheafHom Rc F G₁)
    {U V : Opens X} (hle : V ≤ U) (s : H.obj.val.obj (op U)) :
    (H'.sectionsEquiv V).symm (H.sectionsEquiv V (H.obj.val.map (homOfLE hle).op s) ≫ u.over V) =
      H'.obj.val.map (homOfLE hle).op
        ((H'.sectionsEquiv U).symm (H.sectionsEquiv U s ≫ u.over U)) := by
  refine (H'.sectionsEquiv V).injective ?_
  refine Eq.trans ((H'.sectionsEquiv V).apply_symm_apply _) ?_
  refine Eq.trans (congrArg (· ≫ u.over V) (sectionsEquiv_restrict H hle s)) ?_
  refine Eq.trans (restrictOverHom_comp_right F G hle u (H.sectionsEquiv U s)) ?_
  refine Eq.trans (congrArg (restrictOverHom F G₁ hle)
    ((H'.sectionsEquiv U).apply_symm_apply _).symm) ?_
  exact (sectionsEquiv_restrict H' hle _).symm

/-- The map of `postcomp` on sections is linear. -/
lemma postcomp_smul (u : G ⟶ G₁) (H : SheafHom Rc F G) (H' : SheafHom Rc F G₁)
    (U : Opens X) (r : (structureSheaf Rc).obj.obj (op U)) (s : H.obj.val.obj (op U)) :
    (H'.sectionsEquiv U).symm (H.sectionsEquiv U (r • s) ≫ u.over U) =
      r • (H'.sectionsEquiv U).symm (H.sectionsEquiv U s ≫ u.over U) := by
  refine (H'.sectionsEquiv U).injective ?_
  refine Eq.trans ((H'.sectionsEquiv U).apply_symm_apply _) ?_
  refine Eq.trans (congrArg (· ≫ u.over U) (sectionsEquiv_smul H U r s)) ?_
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (congrArg (H.sectionsEquiv U s ≫ ·)
    (overSmul_comp G U r u)) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (· ≫ overSmul G₁ U r)
    ((H'.sectionsEquiv U).apply_symm_apply _).symm) ?_
  exact (sectionsEquiv_smul H' U r _).symm

/-- The morphism `Hom(F, G) ⟶ Hom(F, G₁)` of `u : G ⟶ G₁`. -/
def postcomp (u : G ⟶ G₁) (H : SheafHom Rc F G) (H' : SheafHom Rc F G₁) : H.obj ⟶ H'.obj := by
  let q (U : (Opens X)ᵒᵖ) (s : H.obj.val.obj U) : H'.obj.val.obj (op U.unop) :=
    (H'.sectionsEquiv U.unop).symm (H.sectionsEquiv U.unop s ≫ u.over U.unop)
  have hq_add (U : (Opens X)ᵒᵖ) (s t : H.obj.val.obj U) : q U (s + t) = q U s + q U t := by
    exact postcomp_add u H H' U.unop s t
  let p : H.obj.val.presheaf ⟶ H'.obj.val.presheaf :=
    { app := fun U ↦ AddCommGrpCat.ofHom (AddMonoidHom.mk' (q U) (hq_add U))
      naturality := by
        intro U V f
        ext s
        have hle : V.unop ≤ U.unop := f.unop.le
        have hf : f = (homOfLE hle).op := Subsingleton.elim _ _
        rw [hf]
        change q V (H.obj.val.map (homOfLE hle).op s) =
          H'.obj.val.map (homOfLE hle).op (q U s)
        exact postcomp_restrict u H H' hle s }
  exact ⟨PresheafOfModules.homMk p (by
    intro U r s
    change q U (r • s) = r • q U s
    exact postcomp_smul u H H' U.unop r s)⟩

/-- `postcomp u H H'` is the postcomposition with `u` on sections. -/
lemma isPostcomp_postcomp (u : G ⟶ G₁) (H : SheafHom Rc F G) (H' : SheafHom Rc F G₁) :
    IsPostcomp Rc u H H' (postcomp u H H') := by
  intro U s
  change H'.sectionsEquiv U ((H'.sectionsEquiv U).symm (H.sectionsEquiv U s ≫ u.over U)) = _
  exact (H'.sectionsEquiv U).apply_symm_apply _

/-- The postcomposition with the identity is the identity. -/
lemma postcomp_id (H : SheafHom Rc F G) : postcomp (𝟙 G) H H = 𝟙 H.obj := by
  refine eq_of_isPostcomp (isPostcomp_postcomp (𝟙 G) H H) (fun U s ↦ ?_)
  change H.sectionsEquiv U s = H.sectionsEquiv U s ≫ SheafOfModules.Hom.over (𝟙 G) U
  exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
    ((SheafOfModules.overFunctor (structureSheaf Rc) U).map_id G).symm)

/-- The postcomposition respects composition. -/
lemma postcomp_comp (u₁ : G ⟶ G₁) (u₂ : G₁ ⟶ G₂) (H : SheafHom Rc F G) (H₁ : SheafHom Rc F G₁)
    (H₂ : SheafHom Rc F G₂) :
    postcomp (u₁ ≫ u₂) H H₂ = postcomp u₁ H H₁ ≫ postcomp u₂ H₁ H₂ := by
  refine eq_of_isPostcomp (isPostcomp_postcomp (u₁ ≫ u₂) H H₂) (fun U s ↦ ?_)
  refine Eq.trans (isPostcomp_postcomp u₂ H₁ H₂ U _) ?_
  refine Eq.trans (congrArg (· ≫ u₂.over U) (isPostcomp_postcomp u₁ H H₁ U s)) ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((SheafOfModules.overFunctor (structureSheaf Rc) U).map_comp u₁ u₂).symm)

/-- The postcomposition with `u` respects the isomorphisms of two internal Homs. -/
lemma postcomp_comp_id (u : G ⟶ G₁) (H : SheafHom Rc F G) (H₁ H₁' : SheafHom Rc F G₁) :
    postcomp u H H₁ ≫ postcomp (𝟙 G₁) H₁ H₁' = postcomp u H H₁' := by
  rw [← postcomp_comp, Category.comp_id]

/-- Two internal Homs of `F` and `G` are isomorphic. -/
def objIso (H H' : SheafHom Rc F G) : H.obj ≅ H'.obj where
  hom := postcomp (𝟙 G) H H'
  inv := postcomp (𝟙 G) H' H
  hom_inv_id := (postcomp_comp_id (𝟙 G) H H' H).trans (postcomp_id H)
  inv_hom_id := (postcomp_comp_id (𝟙 G) H' H H').trans (postcomp_id H')

/-- `objIso` is postcomposition with the identity. -/
@[simp]
lemma objIso_hom (H H' : SheafHom Rc F G) : (objIso H H').hom = postcomp (𝟙 G) H H' := rfl

/-- The inverse of `objIso` is postcomposition with the identity. -/
@[simp]
lemma objIso_inv (H H' : SheafHom Rc F G) : (objIso H H').inv = postcomp (𝟙 G) H' H := rfl

end SheafHom
