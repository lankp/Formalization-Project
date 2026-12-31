/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/TensorAndDuals/FlatCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.SheavesOfModules.TensorAndDuals.FlatPullback
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero

/-!
# Sheaves of modules as quotients of extensions by zero

## Main results

* `DCAG.SheafOfModules.exists_epi_from_coproduct_jShriek_unit`: every sheaf of modules is a quotient
  of a direct sum of extensions by zero of the structure sheaves of open sets.

## References

* [Stacks Project, Tag 05NI](https://stacks.math.columbia.edu/tag/05NI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

attribute [local implicit_reducible] CategoryTheory.Functor.sheafPushforwardContinuous

universe u

namespace DCAG.SheafOfModules

/-- Sheafification of presheaves of abelian groups on the opens of `X` exists. -/
noncomputable local instance (X : TopCat.{u}) :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite _ _

/-- On the opens of `X`, a morphism of presheaves of abelian groups becomes an isomorphism after
sheafification exactly when it is locally bijective. -/
noncomputable local instance (X : TopCat.{u}) :
    (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  (F : _root_.SheafOfModules.{u} O)

/-- The section of the restriction of `F` to `U` that a section `t` of `F` over `U` gives. -/
noncomputable def jStarSection (U : Opens X) (t : F.val.obj (op U)) :
    ((ExtensionByZeroModules.jStar U O).obj F).sections :=
  ((ExtensionByZeroModules.jStar U O).obj F).val.sectionsMk
    (fun V ↦ (F.val.map (homOfLE (ExtensionByZeroModules.imF_le U V.unop)).op).hom t)
    (fun {V W} k ↦ by
      let s : F.val.presheaf.obj (op U) := t
      change (F.val.presheaf.map ((TopCat.Presheaf.imF U).map k.unop).op)
        (F.val.presheaf.map (homOfLE (ExtensionByZeroModules.imF_le U V.unop)).op s) =
        F.val.presheaf.map (homOfLE (ExtensionByZeroModules.imF_le U W.unop)).op s
      rw [← ConcreteCategory.comp_apply, ← F.val.presheaf.map_comp]
      exact congrArg (fun k ↦ F.val.presheaf.map k s) (Subsingleton.elim _ _))

/-- The morphism from the extension by zero of the structure sheaf of `U` to `F` that a section `t`
of `F` over `U` gives. -/
noncomputable def jShriekUnitHom (U : Opens X) (t : F.val.obj (op U)) :
    (ExtensionByZeroModules.jShriek U O).obj
      (_root_.SheafOfModules.unit (ExtensionByZeroModules.resRing U O)) ⟶ F :=
  ((ExtensionByZeroModules.jShriekAdjunction U O).homEquiv _ F).symm
    (((ExtensionByZeroModules.jStar U O).obj F).unitHomEquiv.symm (jStarSection O F U t))

/-- The section `t` of `F` over `U` is in the image of `jShriekUnitHom`. -/
theorem exists_jShriekUnitHom_apply_eq (U : Opens X) (t : F.val.obj (op U)) :
    ∃ z : ((ExtensionByZeroModules.jShriek U O).obj
        (_root_.SheafOfModules.unit (ExtensionByZeroModules.resRing U O))).val.obj
          (op ((TopCat.Presheaf.imF U).obj ⊤)),
      ((jShriekUnitHom O F U t).val.app _).hom z =
        (F.val.map (homOfLE (ExtensionByZeroModules.imF_le U ⊤)).op).hom t := by
  let adj := ExtensionByZeroModules.jShriekAdjunction U O
  let e := ((ExtensionByZeroModules.jStar U O).obj F).unitHomEquiv
  let one : (_root_.SheafOfModules.unit (ExtensionByZeroModules.resRing U O)).val.obj (op ⊤) :=
    (1 : (ExtensionByZeroModules.resRing U O).obj.obj (op ⊤))
  have h : adj.unit.app _ ≫ (ExtensionByZeroModules.jStar U O).map (jShriekUnitHom O F U t) =
      e.symm (jStarSection O F U t) :=
    (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  refine ⟨((adj.unit.app _).val.app (op ⊤)).hom one,
    (congrArg (fun q ↦ (q.val.app (op ⊤)).hom one) h).trans ?_⟩
  exact (_root_.SheafOfModules.unitHomEquiv_apply_coe _ _ _).symm.trans
    (congrArg (fun s ↦ s.eval (op ⊤)) (e.apply_symm_apply (jStarSection O F U t)))

/-- Morphisms `S i ⟶ F` whose values contain the restriction of each section of `F` to its whole
domain give an epimorphism from the direct sum. -/
private theorem epi_sigmaDesc {I : Type u} (S : I → _root_.SheafOfModules.{u} O)
    (g : ∀ i, S i ⟶ F)
    (h : ∀ (U : Opens X) (t : F.val.obj (op U)), ∃ (i : I) (V : Opens X) (hV : V ≤ U), U ≤ V ∧
      ∃ z : (S i).val.obj (op V), ((g i).val.app _).hom z = (F.val.map (homOfLE hV).op).hom t) :
    Epi (Sigma.desc g) := by
  refine EpiMono.epi_of_isLocallySurjective _ ?_
  change TopCat.Presheaf.IsLocallySurjective
    ((PresheafOfModules.toPresheaf O.obj).map (Sigma.desc g).val)
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro U t x hx
  obtain ⟨i, V, hV, hUV, z, hz⟩ := h U t
  refine ⟨V, hV, ⟨((Sigma.ι S i).val.app _).hom z, ?_⟩, hUV hx⟩
  exact (congrArg (fun q ↦ (q.val.app (op V)).hom z) (Sigma.ι_comp_desc g i)).trans hz

/-- Every sheaf of modules is a quotient of a direct sum of extensions by zero of the structure
sheaves of open sets. -/
@[stacks 05NI "part (1)"]
theorem exists_epi_from_coproduct_jShriek_unit :
    ∃ (I : Type u) (U : I → Opens X),
      ∃ f : (∐ fun i : I ↦
        (ExtensionByZeroModules.jShriek (U i) O).obj
          (_root_.SheafOfModules.unit (ExtensionByZeroModules.resRing (U i) O))) ⟶ F,
        Epi f := by
  let I : Type u := Σ U : Opens X, F.val.obj (op U)
  let S (i : I) : _root_.SheafOfModules.{u} O :=
    (ExtensionByZeroModules.jShriek i.1 O).obj
      (_root_.SheafOfModules.unit (ExtensionByZeroModules.resRing i.1 O))
  let g (i : I) : S i ⟶ F := jShriekUnitHom O F i.1 i.2
  have h : Epi (Sigma.desc g) := epi_sigmaDesc O F S g fun U t ↦
    ⟨⟨U, t⟩, (TopCat.Presheaf.imF U).obj ⊤, ExtensionByZeroModules.imF_le U ⊤,
      fun x hx ↦ ⟨⟨x, hx⟩, trivial, rfl⟩, exists_jShriekUnitHom_apply_eq O F U t⟩
  exact ⟨I, fun i ↦ i.1, Sigma.desc g, h⟩

end DCAG.SheafOfModules
