/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/ExternalTensor/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.TensorExactness
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Differentials.ExternalTensorProduct
import Preliminaries.ModulesOnSites.Sheaf.TensorPresentations

/-!
# Right exactness of the external tensor product

Let `X` and `Y` be schemes over `S`. The external tensor product `E ⊠ G` of an `O_X`-module `E`
and an `O_Y`-module `G` is the tensor product of their pullbacks to `X ×_S Y`. This file records
that the construction is functorial and that it carries a pair of epimorphisms to an
epimorphism, which is the way a quotient of `O_X`-modules and a quotient of `O_Y`-modules
produce a quotient on the product.

## Main definitions

* `AlgebraicGeometry.externalTensorProductMap`: the map of external tensor products induced by
  a map on each factor.

## Main results

* `AlgebraicGeometry.externalTensorProductMap_epi`: the external tensor product of two
  epimorphisms is an epimorphism.

## Implementation notes

Right exactness of the tensor product of modules on a ringed space is available in the first
variable only (`AlgebraicGeometry.SheafOfModules.tensorSheafMap_epi`, Tag 01CC). The second
variable is obtained from it by symmetry rather than by repeating the stalkwise argument, and
the symmetry is itself obtained by sheafifying the braiding of the objectwise tensor product of
presheaves of modules: `DCAG.SheafOfModules.TensorStalkRingedSpace.presheafTensor` is
definitionally Mathlib's monoidal
tensor product of presheaves of modules, which is symmetric, and
`DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheaf` is its sheafification.

## References

* [Stacks Project, Tag 01CC](https://stacks.math.columbia.edu/tag/01CC)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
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

/-- The objectwise tensor product of presheaves of `O_X`-modules, as Mathlib's monoidal
structure. It is definitionally `DCAG.SheafOfModules.TensorStalkRingedSpace.presheafTensor`. -/
noncomputable local instance presheafOfModulesMonoidal :
    MonoidalCategory (PresheafOfModules.{u} (O X)) :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)

/-- The objectwise tensor product of presheaves of `O_X`-modules is symmetric. -/
noncomputable local instance presheafOfModulesSymmetric :
    SymmetricCategory (PresheafOfModules.{u} (O X)) :=
  PresheafOfModulesOfCommRing.symmetricCategory (R := X.presheaf)

/-- **The same two structures, at the spelling `F.val` carries.** A sheaf of modules over
`structureSheafRing X` has `F.val : PresheafOfModules (structureSheafRing X).obj`, and a goal is
keyed into the typeclass discrimination tree with only `@[reducible]` definitions unfolded;
`structureSheafRing` is `@[instance_reducible]`, so the two instances above — keyed on
`O X = X.presheaf ⋙ forget₂ CommRingCat RingCat` — are not retrieved there, and the tensor
product of the structure that is retrieved is not `presheafTensor`.  The two presheaves of
rings are equal by `rfl`. -/
@[instance_reducible]
noncomputable local instance presheafOfModulesMonoidal' :
    MonoidalCategory (PresheafOfModules.{u} (structureSheafRing X).obj) :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)

@[instance_reducible]
noncomputable local instance presheafOfModulesSymmetric' :
    SymmetricCategory (PresheafOfModules.{u} (structureSheafRing X).obj) :=
  PresheafOfModulesOfCommRing.symmetricCategory (R := X.presheaf)

/-- Maps of tensor products compose factorwise. -/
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

/-- Pullback of modules along a morphism of schemes is a left adjoint, so it preserves
epimorphisms. -/
instance modulesPullback_preservesEpimorphisms {Z W : Scheme.{u}} (h : Z ⟶ W) :
    (Scheme.Modules.pullback h).PreservesEpimorphisms :=
  Functor.preservesEpimorphisms_of_adjunction (Scheme.Modules.pullbackPushforwardAdjunction h)

/-- The map of external tensor products induced by a map of `O_X`-modules and a map of
`O_Y`-modules. -/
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

/-- The external tensor product of two epimorphisms is an epimorphism: a quotient of an
`O_X`-module and a quotient of an `O_Y`-module give a quotient of their external tensor
product on `X ×_S Y`. -/
theorem externalTensorProductMap_epi {E E' : X.Modules} {G G' : Y.Modules}
    (φ : E ⟶ E') (ψ : G ⟶ G') [Epi φ] [Epi ψ] :
    Epi (externalTensorProductMap f g φ ψ) := by
  exact @DCAG.SheafOfModules.TensorPresentations.tensorSheafMap_epi_of_epi_of_epi
    (pullback f g).toRingedSpace _ _ _ _ _ _ ((modulesPullback_preservesEpimorphisms _).preserves φ)
    ((modulesPullback_preservesEpimorphisms _).preserves ψ)

end Scheme

end AlgebraicGeometry
