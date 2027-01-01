/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/ExternalTensor/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.TensorExactness
public import SchemeTheory.MorphismsOfSchemes.Differentials.ExternalTensorProduct
import Preliminaries.Categories.Functor.Bifunctor
import Preliminaries.ModulesOnSites.Sheaf.TensorPresentations

/-!
# Right exactness of the external tensor product

Let `X` and `Y` be schemes over `S`.  The external tensor product `E ⊠ G` of modules on `X` and `Y`
is the tensor product of their inverse images on `X ×_S Y`.  It is functorial and takes pairs of
epimorphisms to epimorphisms.

## Main definitions

* `externalTensorProductMap`: the morphism `φ ⊠ ψ`.

## Main results

* `externalTensorProductMap_epi`: the morphism `φ ⊠ ψ` is an epimorphism if `φ` and `ψ` are.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace AlgebraicGeometry

attribute [local implicit_reducible] Scheme.Modules

section RingedSpace

open DCAG.SheafOfModules.TensorStalkRingedSpace

attribute [local implicit_reducible] structureSheafRing

variable (X : AlgebraicGeometry.RingedSpace.{u, u})

/-- The tensor product of presheaves of modules. -/
noncomputable local instance presheafOfModulesMonoidal :
    MonoidalCategory (PresheafOfModules.{u} (O X)) :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)

/-- The symmetry of the tensor product of presheaves of modules. -/
noncomputable local instance presheafOfModulesSymmetric :
    SymmetricCategory (PresheafOfModules.{u} (O X)) :=
  PresheafOfModulesOfCommRing.symmetricCategory (R := X.presheaf)

/-- The tensor product, for the presheaves underlying sheaves of modules. -/
@[instance_reducible]
noncomputable local instance presheafOfModulesMonoidal' :
    MonoidalCategory (PresheafOfModules.{u} (structureSheafRing X).obj) :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)

/-- The symmetry of the tensor product, for the presheaves underlying sheaves of modules. -/
@[instance_reducible]
noncomputable local instance presheafOfModulesSymmetric' :
    SymmetricCategory (PresheafOfModules.{u} (structureSheafRing X).obj) :=
  PresheafOfModulesOfCommRing.symmetricCategory (R := X.presheaf)

/-- The tensor product of morphisms is compatible with composition. -/
theorem tensorSheafMap_comp_tensorSheafMap
    {A B C D E F : SheafOfModules.{u} (structureSheafRing X)}
    (a : A ⟶ B) (b : B ⟶ C) (c : D ⟶ E) (d : E ⟶ F) :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨((X)).presheaf, ((X)).IsSheaf⟩)).map ((a, c) : (A, D) ⟶ (B, E))) ≫
      ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨((X)).presheaf, ((X)).IsSheaf⟩)).map ((b, d) : (B, E) ⟶ (C, F))) =
      ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨((X)).presheaf, ((X)).IsSheaf⟩)).map (((a ≫ b), (c ≫ d)) : (A, D) ⟶ (C, F))) := by
  exact ((Functor.uncurry.obj
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, X.IsSheaf⟩)).map_comp
    ((a, c) : (A, D) ⟶ (B, E)) ((b, d) : (B, E) ⟶ (C, F))).symm

end RingedSpace

section Scheme

variable {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- The inverse image of modules preserves epimorphisms. -/
instance modulesPullback_preservesEpimorphisms {Z W : Scheme.{u}} (h : Z ⟶ W) :
    (Scheme.Modules.pullback h).PreservesEpimorphisms :=
  Functor.preservesEpimorphisms_of_adjunction (Scheme.Modules.pullbackPushforwardAdjunction h)

/-- The morphism `φ ⊠ ψ : E ⊠ G ⟶ E' ⊠ G'`. -/
noncomputable abbrev externalTensorProductMap {E E' : X.Modules} {G G' : Y.Modules}
    (φ : E ⟶ E') (ψ : G ⟶ G') :
    externalTensorProduct f g E G ⟶ externalTensorProduct f g E' G' :=
  (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    ⟨(pullback f g).toRingedSpace.presheaf, (pullback f g).toRingedSpace.IsSheaf⟩)).map
      (X := ((Scheme.Modules.pullback (pullback.fst f g)).obj E,
        (Scheme.Modules.pullback (pullback.snd f g)).obj G))
      (Y := ((Scheme.Modules.pullback (pullback.fst f g)).obj E',
        (Scheme.Modules.pullback (pullback.snd f g)).obj G'))
      (((Scheme.Modules.pullback (pullback.fst f g)).map φ,
        (Scheme.Modules.pullback (pullback.snd f g)).map ψ) :
        ((Scheme.Modules.pullback (pullback.fst f g)).obj E,
          (Scheme.Modules.pullback (pullback.snd f g)).obj G) ⟶
        ((Scheme.Modules.pullback (pullback.fst f g)).obj E',
          (Scheme.Modules.pullback (pullback.snd f g)).obj G'))

/-- If `φ` and `ψ` are epimorphisms, then so is `φ ⊠ ψ`. -/
theorem externalTensorProductMap_epi {E E' : X.Modules} {G G' : Y.Modules}
    (φ : E ⟶ E') (ψ : G ⟶ G') [Epi φ] [Epi ψ] :
    Epi (externalTensorProductMap f g φ ψ) := by
  exact @DCAG.SheafOfModules.TensorPresentations.tensorSheafMap_epi_of_epi_of_epi
    (pullback f g).toRingedSpace _ _ _ _ _ _ ((modulesPullback_preservesEpimorphisms _).preserves φ)
    ((modulesPullback_preservesEpimorphisms _).preserves ψ)

end Scheme

end AlgebraicGeometry
