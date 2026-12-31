/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePushforwardGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicGlobalSections
public import Preliminaries.CohomologyOnSites.ObjectSections.DerivedSectionsVanishing
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso

/-!
# Global sections of a direct image

For a morphism `f : X ⟶ Y` of algebraic spaces and an `𝒪_X`-module `𝓜`, `Γ(Y, f_*𝓜) = Γ(X, 𝓜)`: the
global sections of a sheaf are the morphisms from the final sheaf, which the inverse image
preserves.

## Main definitions

* `sheafSectionsEquivHomFinal`: the global sections of a sheaf of sets are the morphisms from the
  final sheaf.
* `modulePushforwardSectionsEquiv`: `Γ(Y, f_*𝓜) ≃ Γ(X, 𝓜)`.
* `globalSectionsModulePushforwardIso`: `Γ(Y, f_* −) ≅ Γ(X, −)` as functors to abelian groups.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0733, 0D2U
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

section FinalSheaf

variable {C : Type*} [Category.{u} C] (J : GrothendieckTopology C)

/-- The constant presheaf with value `PUnit` is a final presheaf of sets. -/
def isTerminalConstPUnit : IsTerminal ((Functor.const Cᵒᵖ).obj PUnit.{u + 1}) :=
  IsTerminal.ofUniqueHom (fun F ↦ { app := fun X ↦ Types.isTerminalPUnit.from (F.obj X) })
    (fun F m ↦ NatTrans.ext (funext fun X ↦ Types.isTerminalPUnit.hom_ext _ _))

/-- The final presheaf of sets, as a sheaf, is a final sheaf of sets. -/
def isTerminalFinalSheaf : IsTerminal (DCAG.Cohomology.finalSheaf.{u} J) :=
  IsTerminal.isTerminalOfObj (sheafToPresheaf J (Type u)) _ isTerminalConstPUnit

/-- The sections of a sheaf of sets are the morphisms out of the final sheaf. -/
def sheafSectionsEquivHomFinal (G : Sheaf J (Type u)) :
    G.obj.sections ≃ (DCAG.Cohomology.finalSheaf J ⟶ G) :=
  (G.obj.sectionsEquivHom PUnit).trans
    { toFun := fun τ ↦ ⟨τ⟩
      invFun := fun g ↦ g.hom
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

variable {J} {D : Type*} [Category.{u} D] {K : GrothendieckTopology D}

/-- The inverse image functor of a morphism of topoi carries the final sheaf to the final sheaf. -/
def inverseImageFinalSheafIso (φ : MorphismOfTopoi (Sheaf J (Type u)) (Sheaf K (Type u))) :
    φ.inverseImage.obj (DCAG.Cohomology.finalSheaf K) ≅ DCAG.Cohomology.finalSheaf J :=
  have := φ.preservesFiniteLimits
  IsTerminal.uniqueUpToIso (IsTerminal.isTerminalObj _ _ (isTerminalFinalSheaf K))
    (isTerminalFinalSheaf J)

/-- For a morphism of topoi `φ` the global sections of `φ_*G` are those of `G`. -/
def pushforwardSectionsEquiv (φ : MorphismOfTopoi (Sheaf J (Type u)) (Sheaf K (Type u)))
    (G : Sheaf J (Type u)) : (φ.pushforward.obj G).obj.sections ≃ G.obj.sections :=
  (sheafSectionsEquivHomFinal K (φ.pushforward.obj G)).trans
    (((φ.adj.homEquiv _ _).symm.trans (inverseImageFinalSheafIso φ).homFromEquiv).trans
      (sheafSectionsEquivHomFinal J G).symm)

/-- The morphism from the final sheaf that belongs to `pushforwardSectionsEquiv φ G s` is the
adjoint transpose of the one that belongs to `s`. -/
lemma sheafSectionsEquivHomFinal_pushforwardSectionsEquiv
    (φ : MorphismOfTopoi (Sheaf J (Type u)) (Sheaf K (Type u))) (G : Sheaf J (Type u))
    (s : (φ.pushforward.obj G).obj.sections) :
    sheafSectionsEquivHomFinal J G (pushforwardSectionsEquiv φ G s) =
      (inverseImageFinalSheafIso φ).inv ≫
        (φ.adj.homEquiv _ _).symm (sheafSectionsEquivHomFinal K (φ.pushforward.obj G) s) :=
  (sheafSectionsEquivHomFinal J G).apply_symm_apply _

end FinalSheaf

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- For a morphism `f : X ⟶ Y` of algebraic spaces and an `𝒪_X`-module `𝓜`, `Γ(Y, f_*𝓜) ≃ Γ(X, 𝓜)`.
-/
def modulePushforwardSectionsEquiv (f : X ⟶ Y) (M : Modules.{u, u} B S hS X.1 X.2) :
    ((modulePushforward B S hS f).obj M).sections ≃ M.sections :=
  pushforwardSectionsEquiv (smallToposMorphismTypeU B S hS f) (moduleSetSheaf B S hS X M)

/-- `modulePushforwardSectionsEquiv` is natural in the module. -/
lemma modulePushforwardSectionsEquiv_naturality (f : X ⟶ Y)
    {M N : Modules.{u, u} B S hS X.1 X.2} (q : M ⟶ N)
    (s : ((modulePushforward B S hS f).obj M).sections) :
    modulePushforwardSectionsEquiv B S hS f N
        (SheafOfModules.sectionsMap ((modulePushforward B S hS f).map q) s) =
      SheafOfModules.sectionsMap q (modulePushforwardSectionsEquiv B S hS f M s) := by
  let φ := smallToposMorphismTypeU B S hS f
  let g : moduleSetSheaf B S hS X M ⟶ moduleSetSheaf B S hS X N :=
    (sheafCompose (SmallEtale.topology B S hS X.1) (forget AddCommGrpCat.{u})).map
      ((SheafOfModules.toSheaf _).map q)
  apply (sheafSectionsEquivHomFinal (SmallEtale.topology B S hS X.1)
    (moduleSetSheaf B S hS X N)).injective
  calc sheafSectionsEquivHomFinal _ (moduleSetSheaf B S hS X N)
        (modulePushforwardSectionsEquiv B S hS f N
          (SheafOfModules.sectionsMap ((modulePushforward B S hS f).map q) s))
      = (inverseImageFinalSheafIso φ).inv ≫ (φ.adj.homEquiv _ _).symm
          (sheafSectionsEquivHomFinal _ (φ.pushforward.obj (moduleSetSheaf B S hS X N))
            (SheafOfModules.sectionsMap ((modulePushforward B S hS f).map q) s)) :=
        sheafSectionsEquivHomFinal_pushforwardSectionsEquiv φ _ _
    _ = (inverseImageFinalSheafIso φ).inv ≫ (φ.adj.homEquiv _ _).symm
          (sheafSectionsEquivHomFinal _ (φ.pushforward.obj (moduleSetSheaf B S hS X M)) s ≫
            φ.pushforward.map g) := rfl
    _ = ((inverseImageFinalSheafIso φ).inv ≫ (φ.adj.homEquiv _ _).symm
          (sheafSectionsEquivHomFinal _ (φ.pushforward.obj (moduleSetSheaf B S hS X M)) s)) ≫ g :=
        by rw [Adjunction.homEquiv_naturality_right_symm, Category.assoc]
    _ = sheafSectionsEquivHomFinal _ (moduleSetSheaf B S hS X M)
          (modulePushforwardSectionsEquiv B S hS f M s) ≫ g :=
        congrArg (· ≫ g) (sheafSectionsEquivHomFinal_pushforwardSectionsEquiv φ _ s).symm
    _ = _ := rfl

/-- The functor `Γ(Y, f_* −)` from `𝒪_X`-modules to abelian groups. -/
abbrev pushforwardGlobalSectionsAb (f : X ⟶ Y) :
    Modules.{u, u} B S hS X.1 X.2 ⥤ AddCommGrpCat.{u + 1} :=
  modulePushforward B S hS f ⋙
    DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O) ⋙
    forget₂ _ AddCommGrpCat.{u + 1}

/-- The functor `Γ(X, −)` from `𝒪_X`-modules to abelian groups. -/
abbrev globalSectionsAb (X : AlgebraicSpaces B S hS) :
    Modules.{u, u} B S hS X.1 X.2 ⥤ AddCommGrpCat.{u + 1} :=
  DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) ⋙
    forget₂ _ AddCommGrpCat.{u + 1}

instance (f : X ⟶ Y) : (pushforwardGlobalSectionsAb B S hS f).Additive := by
  have := modulePushforward_additive B S hS f
  infer_instance

/-- `modulePushforwardSectionsEquiv` as a natural transformation of functors to sets. -/
def modulePushforwardSectionsNatTrans (f : X ⟶ Y) :
    pushforwardGlobalSectionsAb B S hS f ⋙ forget AddCommGrpCat.{u + 1} ⟶
      globalSectionsAb B S hS X ⋙ forget AddCommGrpCat.{u + 1} where
  app M := ↾(modulePushforwardSectionsEquiv B S hS f M)
  naturality M N q := by
    ext s
    exact modulePushforwardSectionsEquiv_naturality B S hS f q s

/-- `Γ(Y, f_* −) ≅ Γ(X, −)` as functors to abelian groups, for a morphism `f : X ⟶ Y` of algebraic
spaces. -/
def globalSectionsModulePushforwardIso (f : X ⟶ Y) :
    pushforwardGlobalSectionsAb B S hS f ≅ globalSectionsAb B S hS X :=
  NatIso.ofComponents
    (fun M ↦ (AddEquiv.mk' (modulePushforwardSectionsEquiv B S hS f M)
      (DCAG.Cohomology.naturalTransformationAddHom _ _
        (modulePushforwardSectionsNatTrans B S hS f) M).map_add).toAddCommGrpIso)
    (fun {M N} q ↦ by
      ext s
      exact modulePushforwardSectionsEquiv_naturality B S hS f q s)

end AlgebraicGeometry.Space

end
