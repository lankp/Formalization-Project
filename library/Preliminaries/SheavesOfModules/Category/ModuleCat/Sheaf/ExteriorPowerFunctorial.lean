/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorPowerFunctorial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.DeRham.Complex.ExteriorAlgebraComparison
public import Preliminaries.SheavesOfModules.DeRham.Complex.DifferentialForms

/-!
# Exterior powers of morphisms

## Main definitions

* `SheafOfModules.GradedAlgebra.IsExteriorAlgebra.map`: the homomorphism of exterior algebras of a
  morphism of modules.
* `SheafOfModules.GradedAlgebra.IsExteriorAlgebra.pieceMap`: the exterior power of degree `n` of a
  morphism of modules.
* `AlgebraicGeometry.Scheme.Modules.exteriorPowerMap`: the exterior power of a morphism of modules
  on a scheme.
* `AlgebraicGeometry.Scheme.Modules.exteriorPowerFunctor`: the exterior power of degree `n` as a
  functor on the modules on a scheme.

## Main results

* `SheafOfModules.GradedAlgebra.IsExteriorAlgebra.map_app_one`: in degree one, the homomorphism of
  exterior algebras is the given morphism.
* `SheafOfModules.GradedAlgebra.IsExteriorAlgebra.map_id`: the homomorphism of exterior algebras of
  the identity is the identity.
* `SheafOfModules.GradedAlgebra.IsExteriorAlgebra.map_comp`: the homomorphism of exterior algebras
  of a composition is the composition.
* `SheafOfModules.GradedAlgebra.IsExteriorAlgebra.pieceMap_id`: the exterior power of the identity
  is the identity.
* `SheafOfModules.GradedAlgebra.IsExteriorAlgebra.pieceMap_comp`: the exterior power of a
  composition is the composition.
* `SheafOfModules.GradedAlgebra.IsExteriorAlgebra.isIso_pieceMap`: the exterior power of an
  isomorphism is an isomorphism.
* `AlgebraicGeometry.Scheme.Modules.exteriorPowerMap_id`: on a scheme, the exterior power of the
  identity is the identity.
* `AlgebraicGeometry.Scheme.Modules.exteriorPowerMap_comp`: on a scheme, the exterior power of a
  composition is the composition.
* `AlgebraicGeometry.Scheme.Modules.isIso_exteriorPowerMap`: on a scheme, the exterior power of an
  isomorphism is an isomorphism.

## References

* [Stacks Project, Tag 01CF](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

open CategoryTheory

universe t a v₁ u₁ v u w

/-! ### The map induced by a morphism of sheaves of modules -/

namespace SheafOfModules.GradedAlgebra

section Site

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  {M N P : SheafOfModules.{a} R} {A B D : GradedAlgebra.{t, a} R} {ι : M ⟶ A.piece 1}
  {κ : N ⟶ B.piece 1} {lam : P ⟶ D.piece 1}

namespace IsExteriorAlgebra

/-- The homomorphism of exterior algebras of a morphism of modules. -/
noncomputable def map (hA : IsExteriorAlgebra A ι) (hB : IsExteriorAlgebra B κ) (f : M ⟶ N) :
    UnitalHom A B :=
  hA.desc B (f ≫ κ) (hB.1.comp f)

/-- In degree one, the homomorphism of exterior algebras is the given morphism. -/
theorem map_app_one (hA : IsExteriorAlgebra A ι) (hB : IsExteriorAlgebra B κ) (f : M ⟶ N) :
    ι ≫ (hA.map hB f).app 1 = f ≫ κ :=
  hA.desc_extends B (f ≫ κ) (hB.1.comp f)

/-- The homomorphism of exterior algebras of the identity is the identity. -/
theorem map_id (hA : IsExteriorAlgebra A ι) : hA.map hA (𝟙 M) = UnitalHom.id A :=
  hA.eq_id (by rw [map_app_one, Category.id_comp])

/-- The homomorphism of exterior algebras of a composition is the composition. -/
theorem map_comp (hA : IsExteriorAlgebra A ι) (hB : IsExteriorAlgebra B κ)
    (hD : IsExteriorAlgebra D lam) (f : M ⟶ N) (f' : N ⟶ P) :
    hA.map hD (f ≫ f') = (hA.map hB f).comp (hB.map hD f') := by
  refine (hA.desc_unique D ((f ≫ f') ≫ lam) (hD.1.comp (f ≫ f')) ?_).symm
  rw [UnitalHom.comp_app, ← Category.assoc, map_app_one, Category.assoc, map_app_one,
    Category.assoc]

/-- The exterior power of degree `n` of a morphism of modules. -/
@[ega "0 4.1.5" "morphism action ∧^p f"]
noncomputable def pieceMap (hA : IsExteriorAlgebra A ι) (hB : IsExteriorAlgebra B κ)
    (f : M ⟶ N) (n : ℤ) : A.piece n ⟶ B.piece n :=
  (hA.map hB f).app n

/-- The exterior power of the identity is the identity. -/
@[simp] theorem pieceMap_id (hA : IsExteriorAlgebra A ι) (n : ℤ) :
    hA.pieceMap hA (𝟙 M) n = 𝟙 (A.piece n) :=
  congrArg (fun g : UnitalHom A A ↦ g.app n) hA.map_id

/-- The exterior power of a composition is the composition. -/
theorem pieceMap_comp (hA : IsExteriorAlgebra A ι) (hB : IsExteriorAlgebra B κ)
    (hD : IsExteriorAlgebra D lam) (f : M ⟶ N) (f' : N ⟶ P) (n : ℤ) :
    hA.pieceMap hD (f ≫ f') n = hA.pieceMap hB f n ≫ hB.pieceMap hD f' n :=
  congrArg (fun g : UnitalHom A D ↦ g.app n) (hA.map_comp hB hD f f')

/-- The exterior power of an isomorphism is an isomorphism. -/
theorem isIso_pieceMap (hA : IsExteriorAlgebra A ι) (hB : IsExteriorAlgebra B κ) (f : M ⟶ N)
    (hf : IsIso f) (n : ℤ) : IsIso (hA.pieceMap hB f n) :=
  hA.isIso_desc_app hB f hf (hB.1.comp f) n

end IsExteriorAlgebra

end Site

end SheafOfModules.GradedAlgebra

/-! ### The exterior power functor on a scheme -/

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {F F' F'' : X.Modules}

/-- The exterior power of a morphism of modules on a scheme. -/
noncomputable def exteriorPowerMap (f : F ⟶ F') (n : ℤ) :
    exteriorPower F n ⟶ exteriorPower F' n :=
  (isExteriorAlgebra_exteriorAlgebra F).pieceMap (isExteriorAlgebra_exteriorAlgebra F') f n

/-- On a scheme, the exterior power of the identity is the identity. -/
@[simp] theorem exteriorPowerMap_id (F : X.Modules) (n : ℤ) :
    exteriorPowerMap (𝟙 F) n = 𝟙 (exteriorPower F n) :=
  (isExteriorAlgebra_exteriorAlgebra F).pieceMap_id n

/-- On a scheme, the exterior power of a composition is the composition. -/
@[simp] theorem exteriorPowerMap_comp (f : F ⟶ F') (f' : F' ⟶ F'') (n : ℤ) :
    exteriorPowerMap (f ≫ f') n = exteriorPowerMap f n ≫ exteriorPowerMap f' n :=
  (isExteriorAlgebra_exteriorAlgebra F).pieceMap_comp (isExteriorAlgebra_exteriorAlgebra F')
    (isExteriorAlgebra_exteriorAlgebra F'') f f' n

/-- On a scheme, the exterior power of an isomorphism is an isomorphism. -/
instance isIso_exteriorPowerMap (f : F ⟶ F') [hf : IsIso f] (n : ℤ) :
    IsIso (exteriorPowerMap f n) :=
  (isExteriorAlgebra_exteriorAlgebra F).isIso_pieceMap (isExteriorAlgebra_exteriorAlgebra F') f
    hf n

/-- The exterior power of degree `n` as a functor on the modules on a scheme. -/
noncomputable def exteriorPowerFunctor (X : Scheme.{u}) (n : ℤ) : X.Modules ⥤ X.Modules where
  obj F := exteriorPower F n
  map f := exteriorPowerMap f n
  map_id F := exteriorPowerMap_id F n
  map_comp f f' := exteriorPowerMap_comp f f' n

/-- The functor `exteriorPowerFunctor` on objects. -/
@[simp] theorem exteriorPowerFunctor_obj (X : Scheme.{u}) (n : ℤ) (F : X.Modules) :
    (exteriorPowerFunctor X n).obj F = exteriorPower F n :=
  rfl

/-- The functor `exteriorPowerFunctor` on morphisms. -/
@[simp] theorem exteriorPowerFunctor_map (n : ℤ) (f : F ⟶ F') :
    (exteriorPowerFunctor X n).map f = exteriorPowerMap f n :=
  rfl

end AlgebraicGeometry.Scheme.Modules

end
