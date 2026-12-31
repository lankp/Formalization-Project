/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardEssentialImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforward

/-!
# Modules annihilated by the kernel of a morphism of sheaves of rings

## Main definitions

* `DCAG.Sheaves.PushforwardEssentialImage.pushforwardModules`: the direct image of sheaves of
  modules of a morphism of topoi and a morphism of sheaves of rings `O' ⟶ f_*O`.

## Main results

* `DCAG.Sheaves.PushforwardEssentialImage.smul_eq_zero_of_essImage_restrictScalars`: the kernel of
  `α : R ⟶ R'` annihilates every sheaf of `R`-modules that comes from a sheaf of `R'`-modules.

## References

* [Stacks Project, Lemma 18.29.2 (Tag 08M3)](https://stacks.math.columbia.edu/tag/08M3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Sheaf

universe w w' v u v' u'

namespace DCAG.Sheaves.PushforwardEssentialImage

/-! ## Annihilation by the kernel -/

section Annihilation

variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  {R R' : Sheaf K RingCat.{w}} (α : R ⟶ R')

/-- A section of `R` killed by `α` annihilates every section of a sheaf of `R'`-modules with scalars
restricted along `α`: restriction of scalars makes `a` act as `α(a)`. -/
theorem smul_restrictScalars_eq_zero (M : SheafOfModules.{w'} R') (X : Dᵒᵖ)
    (a : R.obj.obj X) (ha : (α.hom.app X).hom a = 0)
    (m : ((SheafOfModules.restrictScalars.{w'} α).obj M).val.obj X) : a • m = 0 := by
  exact (congrArg (fun r : R'.obj.obj X ↦ r • (show M.val.obj X from m)) ha).trans (zero_smul _ _)

variable {α}

/-- Annihilation of all sections over an object by a fixed scalar is invariant under an
isomorphism of sheaves of modules. -/
theorem smul_eq_zero_of_iso {M G : SheafOfModules.{w'} R} (e : M ≅ G) (X : Dᵒᵖ)
    (a : R.obj.obj X) (h : ∀ x : M.val.obj X, a • x = 0) (m : G.val.obj X) : a • m = 0 := by
  have key : e.inv.val ≫ e.hom.val = 𝟙 G.val := by
    rw [← SheafOfModules.comp_val, e.inv_hom_id, SheafOfModules.id_val]
  have hm : (e.hom.val.app X) ((e.inv.val.app X) m) = m := by
    rw [← ModuleCat.comp_apply, ← PresheafOfModules.comp_app, key, PresheafOfModules.id_app,
      ModuleCat.id_apply]
  rw [← hm, ← _root_.map_smul, h, map_zero]

/-- The kernel of `α : R ⟶ R'` annihilates every sheaf of `R`-modules in the essential image of a
functor followed by restriction of scalars along `α`. -/
theorem smul_eq_zero_of_essImage_restrictScalars {B : Type*} [Category B]
    (Φ : B ⥤ SheafOfModules.{w'} R') {G : SheafOfModules.{w'} R}
    (hG : (Φ ⋙ SheafOfModules.restrictScalars.{w'} α).essImage G) (X : Dᵒᵖ) (a : R.obj.obj X)
    (ha : a ∈ RingHom.ker (α.hom.app X).hom) (m : G.val.obj X) : a • m = 0 := by
  obtain ⟨b, ⟨e⟩⟩ := hG
  exact smul_eq_zero_of_iso e X a (smul_restrictScalars_eq_zero α (Φ.obj b) X a ha) m

end Annihilation

/-! ## The direct image on sheaves of modules of a morphism of ringed topoi -/

section Pushforward

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})]

open DCAG.Sheaves.ToposPushforward

/-- The direct image of sheaves of modules of a morphism of topoi `f` and a morphism of sheaves of
rings `O' ⟶ f_*O`. -/
@[sga "4 IV 13.2.1"]
noncomputable abbrev pushforwardModules
    (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w))) (O : Sheaf J RingCat.{w})
    {O' : Sheaf K RingCat.{w}} (fSharp : O' ⟶ pushforwardRingSheaf f O) :
    SheafOfModules.{w} O ⥤ SheafOfModules.{w} O' :=
  pushforwardModulesAlong f O fSharp

end Pushforward

end DCAG.Sheaves.PushforwardEssentialImage
