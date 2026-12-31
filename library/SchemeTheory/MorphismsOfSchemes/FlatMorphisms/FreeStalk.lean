/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FlatMorphisms/FreeStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.BaseChange
public import SchemeTheory.PropertiesOfSchemes.StalkFreePullback

/-!
# Modules with a free stalk

* `AlgebraicGeometry.isFlatOverAt_of_free_stalk`: for a flat morphism, a module with free stalk at
  `x` is flat over the target at `x`. -/

@[expose] public noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- For a flat morphism `f : X ⟶ S`, a module on `X` whose stalk at `x` is free is flat over `S` at
`x`. -/
theorem isFlatOverAt_of_free_stalk {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] (F : X.Modules)
    (x : X) (hF : Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x)) :
    IsFlatOverAt f.toLRSHom.toShHom F x := by
  let : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    (f.stalkMap x).hom.toAlgebra
  let : Module (S.presheaf.stalk (f x)) (F.presheaf.stalk x) :=
    Module.compHom _ (f.stalkMap x).hom
  have : IsScalarTower (S.presheaf.stalk (f x)) (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  have : Module.Flat (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    have := hF
    inferInstance
  change Module.Flat (S.presheaf.stalk (f x)) (F.presheaf.stalk x)
  exact Module.Flat.trans (S.presheaf.stalk (f x)) (X.presheaf.stalk x) (F.presheaf.stalk x)

end AlgebraicGeometry

end
