/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/AssociatedSheafComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.Tags.StacksAttribute

/-!
# The sheaf associated to a module

## Main definitions

* `DCAG.AssociatedSheaf.globalSectionsMap`: the morphism from the constant presheaf `R` to the
  structure sheaf that `α : R → Γ(X, 𝒪)` gives.
* `DCAG.AssociatedSheaf.associatedPresheaf`: the presheaf `U ↦ 𝒪(U) ⊗_R M`.
* `DCAG.AssociatedSheaf.associatedSheaf`: the sheaf `ℱ_M` associated to an `R`-module `M`: the
  sheafification of `U ↦ 𝒪(U) ⊗_R M`.
* `DCAG.AssociatedSheaf.associatedSheafFunctor`: the functor `M ↦ ℱ_M`.
* `DCAG.AssociatedSheaf.globalSectionsFunctor`: the global sections of a sheaf of modules as an
  `R`-module.
* `DCAG.AssociatedSheaf.associatedSheafAdjunction`: the functor `M ↦ ℱ_M` is left adjoint to the
  global sections: `Hom(ℱ_M, G) = Hom_R(M, Γ(X, G))`.

## References

* [Stacks Project, Tag 01BH](https://stacks.math.columbia.edu/tag/01BH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat Opposite AlgebraicGeometry
open scoped TensorProduct

universe u v

namespace DCAG.AssociatedSheaf

/-- Membership of the point in an open subset of the one-point space is decidable. -/
local instance pointMemDecidable :
    ∀ U : Opens (TopCat.of PUnit.{u + 1}), Decidable (PUnit.unit ∈ U) :=
  fun _ ↦ Classical.propDecidable _

section PointModules

variable {Rc : CommRingCat.{u}}

end PointModules

section Scaffolding

variable (X : RingedSpace.{u, u})

/-- Presheaves of abelian groups on a ringed space have sheafifications. -/
theorem hasModuleSheafify : HasSheafify (Opens.grothendieckTopology X.carrier)
    AddCommGrpCat.{max u v} :=
  hasSheafifyEssentiallySmallSite.{_, _, _, _, max u v} _ _

/-- A morphism of presheaves of abelian groups on a ringed space is an isomorphism after
sheafification if and only if it is locally bijective. -/
theorem moduleSheafifyWEqualsLocallyBijective :
    (Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{max u v} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, max u v} _

/-- The constant presheaf of commutative rings with value `R`. -/
abbrev constantRingPresheaf (R : Type u) [CommRing R] : TopCat.Presheaf CommRingCat X.carrier :=
  (Functor.const _).obj (CommRingCat.of R)

/-- The morphism from the constant presheaf `R` to the structure sheaf that `α : R → Γ(X, 𝒪)` gives.
-/
@[simps]
def globalSectionsMap {R : Type u} [CommRing R] (α : R →+* X.presheaf.obj (op ⊤)) :
    constantRingPresheaf X R ⟶ X.presheaf where
  app U := CommRingCat.ofHom ((X.presheaf.map (homOfLE le_top).op).hom.comp α)
  naturality {U V} f := by
    ext r
    change (X.presheaf.map (homOfLE le_top).op).hom (α r) =
      (X.presheaf.map f).hom ((X.presheaf.map (homOfLE le_top).op).hom (α r))
    rw [← CategoryTheory.comp_apply, ← X.presheaf.map_comp]
    congr

/-- The constant presheaf of modules with value `M`. -/
@[simps obj]
def constantModulePresheaf {R : Type u} [CommRing R] (M : ModuleCat.{v} R) :
    PresheafOfModules.{v} (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf (constantRingPresheaf
      X R)) where
  obj _ := M
  map {U V} f :=
    (ModuleCat.restrictScalarsId'
      ((DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf (constantRingPresheaf X R)).map f).hom
        rfl).inv.app M
  map_id _ := by simp
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- The presheaf `U ↦ 𝒪(U) ⊗_R M`. -/
abbrev associatedPresheaf {R : Type u} [CommRing R] (α : R →+* X.presheaf.obj (op ⊤))
    (M : ModuleCat.{v} R) :
    PresheafOfModules.{max u v} (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf X.presheaf) :=
  (DCAG.PresheafOfModules.ChangeOfRings.changeOfRings (globalSectionsMap X α)).obj
    (constantModulePresheaf X M)

/-- The sheaf `ℱ_M` associated to an `R`-module `M`: the sheafification of `U ↦ 𝒪(U) ⊗_R M`. -/
@[stacks 01BH "associated sheaf construction", stacks 01BI]
abbrev associatedSheaf {R : Type u} [CommRing R] (α : R →+* X.presheaf.obj (op ⊤))
    (M : ModuleCat.{v} R) :
    SheafOfModules.{max u v} (structureSheafRing X) := by
  letI := hasModuleSheafify.{u, v} X
  letI := moduleSheafifyWEqualsLocallyBijective.{u, v} X
  exact (PresheafOfModules.sheafification.{max u v}
    (R := structureSheafRing X)
    (𝟙 (structureSheafRing X).obj)).obj (associatedPresheaf X α M)

/-- The constant presheaf of modules as a functor. -/
@[simps]
def constantModuleFunctor {R : Type u} [CommRing R] : ModuleCat.{v} R ⥤
    PresheafOfModules.{v} (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf (constantRingPresheaf
      X R)) where
  obj M := constantModulePresheaf X M
  map f := { app := fun _ ↦ ModuleCat.ofHom f.hom, naturality := by intros; ext m; rfl }
  map_id M := by ext U m; rfl
  map_comp f g := by ext U m; rfl

/-- The morphisms from a constant presheaf of modules to `N` are the homomorphisms from `M` to the
sections of `N` over `X`. -/
@[simps]
def constantModuleHomEquiv {R : Type u} [CommRing R] (M : ModuleCat.{v} R)
    (N : PresheafOfModules.{v} (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf
      (constantRingPresheaf X R))) :
    ((constantModuleFunctor X).obj M ⟶ N) ≃ (M ⟶ N.obj (op ⊤)) where
  toFun f := ModuleCat.ofHom (f.app (op ⊤)).hom
  invFun f :=
    { app := fun U ↦ ModuleCat.ofHom
        { toFun := fun m ↦ N.map (homOfLE le_top).op (f m)
          map_add' x y := by
            rw [f.hom.map_add]
            exact (N.map _).hom.map_add _ _
          map_smul' r m := by
            change N.map _ (f (r • m)) = r • N.map _ (f m)
            rw [f.hom.map_smul, N.map_smul]
            rfl }
      naturality _ := by
        ext m
        exact N.map_comp_apply (homOfLE le_top).op _ (f m) }
  left_inv f := by
    ext U m
    exact (PresheafOfModules.naturality_apply f
      (homOfLE (show U.unop ≤ ⊤ from le_top)).op m).symm
  right_inv f := by
    ext m
    exact Functor.map_id_apply N.presheaf (op ⊤) (f m)

/-- The constant presheaf of modules is left adjoint to the sections over `X`. -/
def constantModuleAdjunction {R : Type u} [CommRing R] :
    constantModuleFunctor.{u, v} X ⊣ PresheafOfModules.evaluation
      (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf (constantRingPresheaf X R)) (op ⊤) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := constantModuleHomEquiv X
      homEquiv_naturality_left_symm := by intros; ext U m; rfl
      homEquiv_naturality_right := by intros; ext m; rfl }

variable {R : Type u} [CommRing R] (α : R →+* X.presheaf.obj (op ⊤))

/-- The functor `M ↦ ℱ_M`. -/
abbrev associatedSheafFunctor : ModuleCat.{v} R ⥤
    SheafOfModules.{max u v} (structureSheafRing X) := by
  letI := hasModuleSheafify.{u, v} X
  letI := moduleSheafifyWEqualsLocallyBijective.{u, v} X
  let F := PresheafOfModules.sheafification.{max u v}
    (R := structureSheafRing X)
    (𝟙 (structureSheafRing X).obj)
  exact constantModuleFunctor X ⋙ DCAG.PresheafOfModules.ChangeOfRings.changeOfRings
    (globalSectionsMap X α) ⋙ F

/-- The global sections of a sheaf of modules as an `R`-module. -/
abbrev globalSectionsFunctor :
    SheafOfModules.{max u v} (structureSheafRing X) ⥤ ModuleCat.{max u v} R :=
  (SheafOfModules.forget (structureSheafRing X) ⋙
    PresheafOfModules.restrictScalars (𝟙 (structureSheafRing X).obj)) ⋙
  DCAG.PresheafOfModules.ChangeOfRings.restrictScalars (globalSectionsMap X α) ⋙
  PresheafOfModules.evaluation (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf
    (constantRingPresheaf X R)) (op ⊤)

/-- The functor `M ↦ ℱ_M` is left adjoint to the global sections: `Hom(ℱ_M, G) = Hom_R(M, Γ(X, G))`.
-/
@[stacks 01BH "Mor(ℱ_M, 𝒢) = Hom_R(M, Γ(X,𝒢))"]
def associatedSheafAdjunction :
    associatedSheafFunctor.{u, max u v} X α ⊣ globalSectionsFunctor.{u, v} X α :=
  letI := hasModuleSheafify.{u, v} X
  letI := moduleSheafifyWEqualsLocallyBijective.{u, v} X
  ((constantModuleAdjunction X).comp
    (DCAG.PresheafOfModules.ChangeOfRings.changeOfRingsAdjunction (globalSectionsMap X α))).comp
    (PresheafOfModules.sheafificationAdjunction.{max u v}
      (R := structureSheafRing X)
      (𝟙 (structureSheafRing X).obj))

end Scaffolding

section Comparison

variable (X : RingedSpace.{u, u}) {R : Type u} [CommRing R] (α : R →+* X.presheaf.obj (op ⊤))

/-- Over `X`, the morphism `globalSectionsMap X α` is `α`. -/
theorem globalSectionsMap_app_top_apply (r : R) :
    ((globalSectionsMap X α).app (op ⊤)).hom r = α r := by
  rw [globalSectionsMap_app]
  change (X.presheaf.map (homOfLE le_top).op).hom (α r) = α r
  rw [Subsingleton.elim (homOfLE (show (op (⊤ : Opens X.carrier)).unop ≤ ⊤ from le_top)).op
    (𝟙 (op (⊤ : Opens X.carrier))), X.presheaf.map_id]
  rfl

end Comparison

end DCAG.AssociatedSheaf

end
