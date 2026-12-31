/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Modules/GlobalSectionsRingHomSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOfModules.Divisors.IdealSheafSections.DualBasisOne
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnitValue
public import Preliminaries.SitesAndSheaves.GlobalSections.GlobalSectionsRingHomComposition

/-!
# The homomorphism on global sections of a morphism of ringed topoi

Let `f : (Sh(C), O_C) ⟶ (Sh(D), O_D)` be a morphism of ringed topoi with structure map
`f♯ : O_D ⟶ f_* O_C`. The homomorphism `Γ(D, O_D) ⟶ Γ(C, O_C)` that `f` induces is the map on global
sections of `f♯`, under `Γ(D, f_* O_C) = Γ(C, O_C)`.

## Main definitions

* `CategoryTheory.Sheaf.ringSectionHom`: a global section of a sheaf of rings as a morphism from the
  terminal sheaf.

## Main results

* `DCAG.Cohomology.SiteModules.moduleSheafFunctor_map_pushforwardUnitSection`: the morphism
  `O_D ⟶ f_* O_C` that corresponds to the identity of `O_C` is `f♯`.
* `DCAG.Cohomology.SiteModules.ringSectionHom_globalSectionsRingHom`: the homomorphism on global
  sections is that of `f♯`.

## References

* [Stacks Project, Tag 0732](https://stacks.math.columbia.edu/tag/0732)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open AlgebraicGeometry (RingedTopos)
open DCAG.Sheaves.RingedToposModules
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe w w' v u v' u'

namespace CategoryTheory.Sheaf

section RingSection

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})]

/-- A global section of a sheaf of rings, as a morphism from the terminal sheaf. -/
def ringSectionHom (R : Sheaf J RingCat.{w}) (a : RingCat.sectionsSubring R.obj) :
    ⊤_ (Sheaf J (Type w)) ⟶ ringSheaf R :=
  constHom (E := ringSheaf R) (fun Z ↦ a.1 Z) (fun g ↦ a.2 g)

/-- The global section `1` as a morphism from the terminal sheaf. -/
@[simp]
lemma ringSectionHom_one (R : Sheaf J RingCat.{w}) : ringSectionHom R 1 = ringOneHom R :=
  rfl

/-- The morphism `ringSectionHom R a` on sections. -/
@[simp]
lemma ringSectionHom_hom_app (R : Sheaf J RingCat.{w})
    (a : RingCat.sectionsSubring R.obj) (Z : Cᵒᵖ)
    (p : (⊤_ (Sheaf J (Type w))).obj.obj Z) :
    (ringSectionHom R a).hom.app Z p = a.1 Z :=
  rfl

variable [J.HasSheafCompose (forget AddCommGrpCat.{w})]

/-- The multiplication by `a` on the `R`-module `R` corresponds to the global section `a`. -/
lemma unitTerminalHomEquiv_unitEnd (R : Sheaf J RingCat.{w})
    (a : RingCat.sectionsSubring R.obj) :
    unitTerminalHomEquiv R (SheafOfModules.unit R)
        (DCAG.Cohomology.SiteModules.unitEnd R a) = ringSectionHom R a :=
  hom_ext_sections fun Z _ ↦ one_mul (a.1 Z)

end RingSection

end CategoryTheory.Sheaf

namespace DCAG.Cohomology.SiteModules

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposHom X Y)

/-- The morphism `O_D ⟶ f_* O_C` that corresponds to the identity of `O_C` is adjoint to the
isomorphism `f^* O_D ≅ O_C`. -/
lemma pushforwardUnitSection_eq :
    pushforwardUnitSection f =
      (pullbackAdjPushforwardModules f).homEquiv _ _ (pullbackModulesObjUnitIso f).inv := by
  rw [pushforwardUnitSection, Equiv.symm_apply_eq, pushforwardUnitHomEquiv_apply,
    Equiv.symm_apply_apply, Iso.hom_inv_id]

/-- The morphism `O_D ⟶ f_* O_C` that corresponds to the identity of `O_C` is the structure map
`f♯`, on sheaves of sets. -/
lemma moduleSheafFunctor_map_pushforwardUnitSection :
    (Sheaf.moduleSheafFunctor (ringSheaf Y.O)).map (pushforwardUnitSection f) =
      fSharpSet f :=
  (congrArg (Sheaf.moduleSheafFunctor (ringSheaf Y.O)).map
      ((pushforwardUnitSection_eq f).trans
        (congrArg (fun e : SheafOfModules.unit (ringSheaf X.O) ≅
              (f.pullbackModules).obj (SheafOfModules.unit (ringSheaf Y.O)) ↦
            (pullbackAdjPushforwardModules f).homEquiv _ _ e.inv)
          (pullbackModulesObjUnitIso_eq f)))).trans
    ((moduleSheafFunctor_map_pullbackAdjPushforwardModules_homEquiv f).trans
      f.fSharp_adjunct.symm)

/-- The image of `a` in `Γ(C, O_C)` is the composition of `a` with `f♯`, under
`Γ(D, f_* O_C) = Γ(C, O_C)`. -/
theorem ringSectionHom_globalSectionsRingHom
    (a : RingCat.sectionsSubring (ringSheaf Y.O).obj) :
    Sheaf.ringSectionHom (ringSheaf X.O) (globalSectionsRingHom f a) =
      f.toToposHom.pushforwardTerminalHomEquiv (Sheaf.ringSheaf (ringSheaf X.O))
        (Sheaf.ringSectionHom (ringSheaf Y.O) a ≫ fSharpSet f) := by
  rw [← unitTerminalHomEquiv_unitEnd (ringSheaf X.O) (globalSectionsRingHom f a),
    unitEnd_globalSectionsRingHom, pushforwardUnitEndMap_eq,
    unitTerminalHomEquiv_pushforwardUnitHomEquiv]
  refine congrArg (f.toToposHom.pushforwardTerminalHomEquiv (Sheaf.ringSheaf (ringSheaf X.O)))
    ((unitTerminalHomEquiv_comp _ _ _).trans ?_)
  exact congrArg₂ (· ≫ ·) (unitTerminalHomEquiv_unitEnd _ a)
    (moduleSheafFunctor_map_pushforwardUnitSection f)

/-- The composition of a global section `a` of `O_D` with `f♯` is the direct image of the image of
`a` in `Γ(C, O_C)`, composed with a morphism `1 ⟶ f_* 1`. -/
theorem ringSectionHom_comp_fSharpSet
    (a : RingCat.sectionsSubring (ringSheaf Y.O).obj)
    (α : ⊤_ (Sheaf Y.J (Type w')) ⟶
      f.toToposHom.pushforward.obj (⊤_ (Sheaf X.J (Type w)))) :
    Sheaf.ringSectionHom (ringSheaf Y.O) a ≫ fSharpSet f =
      α ≫ f.toToposHom.pushforward.map
        (Sheaf.ringSectionHom (ringSheaf X.O) (globalSectionsRingHom f a)) :=
  ((Equiv.symm_apply_eq _).mpr (ringSectionHom_globalSectionsRingHom f a)).symm.trans
    (MorphismOfTopoi.pushforwardTerminalHomEquiv_symm_eq f.toToposHom _ _ α)

end DCAG.Cohomology.SiteModules

end
