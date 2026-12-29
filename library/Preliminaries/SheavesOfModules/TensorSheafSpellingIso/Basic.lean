/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TensorSheafSpellingIso/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalInduced
public import Preliminaries.SheavesOfModules.SheafInternalHom.Basic
public import SchemeTheory.LimitsOfSchemes.SchemeRestriction

/-!
# The monoidal product of sheaves of modules is the tensor product sheaf

The canonical tensor product of sheaves of modules (Stacks Tag 01CA) is
`DCAG.SheafOfModules.Tensor.sheafTensor`: sheafify the root
`PresheafOfModules.tensorObj` of the underlying presheaves. Its action on a pair of morphisms
is sheafification of `PresheafOfModules.tensorHom`.

This file compares that tensor product with the monoidal product of
`DCAG.SheafOfModules.monoidalCategory`, naturally in both arguments, and specializes the
comparison to `DCAG.SheafInternalHom.schemeMonoidalCategory`. The comparison is substantive:
the latter monoidal structures are obtained by localization, whose tensor product is supplied
by a universal property rather than by the native tensor definition. The comparison uses the
monoidal structure isomorphism of the sheafification functor and its invertible counit.

## Main results

* `DCAG.TensorSheafSpellingIso.tensorSheafIsoMonoidal`: for a sheaf of commutative rings on
  any site, the monoidal product of `DCAG.SheafOfModules.monoidalCategory` is the tensor
  product sheaf defined by `DCAG.SheafOfModules.Tensor.sheafTensor`, with
  `tensorSheafIsoMonoidal_naturality` its naturality in both arguments.
* `DCAG.TensorSheafSpellingIso.monoidalTensorIso`: the consequence for a scheme, in the
  vocabulary the ampleness and twisting files are written over.  For `A B : X.Modules` with
  `DCAG.SheafInternalHom.schemeMonoidalCategory` active,
  it identifies `A ⊗ B` with the canonical tensor product of `A` and `B`, naturally in both
  arguments against the action of the native bifunctor.

## Implementation notes

`tensorSheafIsoMonoidal` reuses `DCAG.SheafOfModules.tensorObjIso`, and its naturality reuses
the shared `DCAG.SheafOfModules.tensorObjIso_naturality`. The explicit right-adjoint
comparison `tensorObjIsoOver` and its naturality remain available for computations through
`forgetRestrict`. The scheme-level computation uses `sheafTensor_uncurry_map` to pass from
sheafification of the presheaf tensor map to the action of the native bifunctor.

`sheafifyMonoidal` must be `instance_reducible`: as a semireducible definition of class type it
makes the scheme-level unification of `tensorObjIsoOver`'s type exhaust the unifier's budget.

## References

* [The Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [The Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [The Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry

universe v u w

namespace DCAG.TensorSheafSpellingIso

/-! ### The monoidal product is the tensor product sheaf -/

section Monoidal

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf 𝒪))
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.SheafOfModules.monoidalCategory
attribute [local implicit_reducible] DCAG.SheafOfModules.TensorSheafification.structureSheaf
  PresheafOfModules.toPresheaf PresheafOfModulesOfCommRing.Monoidal.tensorObj

/-- Module sheafification is a monoidal functor for `DCAG.SheafOfModules.monoidalCategory`.
This is Mathlib's instance for the localizing functor of a localized monoidal category, with
the functor spelled as `DCAG.SheafOfModules.sheafifyFunctor`; its structure isomorphism is
`DCAG.SheafOfModules.sheafifyTensorIso`. -/
@[instance_reducible]
noncomputable def sheafifyMonoidal : (DCAG.SheafOfModules.sheafifyFunctor 𝒪 h𝒪).Monoidal := by
  change (Localization.Monoidal.toMonoidalCategory
    (DCAG.SheafOfModules.sheafifyFunctor 𝒪 h𝒪)
    (DCAG.SheafOfModules.localIso (J := J) 𝒪)
    (DCAG.SheafOfModules.sheafifyUnitIso 𝒪 h𝒪)).Monoidal
  infer_instance

attribute [local instance] sheafifyMonoidal

/-- **The monoidal product of sheaves of modules is the tensor product sheaf of Tag 01CA.**
This is the shared comparison `DCAG.SheafOfModules.tensorObjIso`, with the canonical native
tensor product as its target. -/
def tensorSheafIsoMonoidal (F G : SheafOfModules.{w}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)) :
    F ⊗ G ≅ ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).obj F).obj G :=
  DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪 F G

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- `tensorSheafIsoMonoidal` is natural in both module arguments against the native bifunctor. -/
theorem tensorSheafIsoMonoidal_naturality
    {F F' G G' : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪)}
    (f : F ⟶ F') (g : G ⟶ G') :
    (f ⊗ₘ g) ≫ (tensorSheafIsoMonoidal 𝒪 h𝒪 F' G').hom
      = (tensorSheafIsoMonoidal 𝒪 h𝒪 F G).hom
          ≫ (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
              ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩)).map
                (X := (F, G)) (Y := (F', G')) (f, g) := by
  unfold tensorSheafIsoMonoidal
  have naturality := DCAG.SheafOfModules.tensorObjIso_naturality 𝒪 h𝒪
    (M := F) (M' := F') (N := G) (N' := G') f g
  have mapEquality := DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map
    ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩
    (left := F) (left' := F') (right := G) (right' := G') f g
  exact naturality.trans
    (congrArg (fun morphism => (DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪 F G).hom ≫ morphism)
      mapEquality.symm)

end Monoidal

/-! ### The consequence for a scheme -/

section Scheme

variable (X : Scheme.{u})

attribute [local instance] DCAG.SheafInternalHom.schemeMonoidalCategory
attribute [local implicit_reducible] TopCat.Presheaf.IsSheaf TopCat.Sheaf

/-- **The monoidal product on `X.Modules` is the canonical sheaf tensor.** This identifies
the native bifunctor with the monoidal `⊗` of `DCAG.SheafInternalHom.schemeMonoidalCategory`,
as needed for the tensor powers of Tag 01CU. -/
def monoidalTensorIso (A B : X.Modules) :
    A ⊗ B ≅ ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj A).obj B :=
  tensorSheafIsoMonoidal X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) A B

/-- `monoidalTensorIso` is natural in both module arguments against the native bifunctor. -/
theorem monoidalTensorIso_naturality {A A' B B' : X.Modules} (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ g) ≫ (monoidalTensorIso X A' B').hom
      = (monoidalTensorIso X A B).hom ≫
          (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩)).map
              (X := (A, B)) (Y := (A', B')) (f, g) :=
  tensorSheafIsoMonoidal_naturality X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X)
    (F := A) (F' := A') (G := B) (G' := B') f g

end Scheme

end DCAG.TensorSheafSpellingIso

end
