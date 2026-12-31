/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/QuasicoherentAbelian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentColimits
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.QuasicoherentModuleHomMk
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IdentityMorphismProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackFlatExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleStalkConservative
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal

/-!
# Quasi-coherent modules on a groupoid form a preadditive category

The morphisms between two quasi-coherent modules on a groupoid in algebraic spaces are a subgroup of
the morphisms between the modules on the objects.  So the category is preadditive.

## Main definitions

* `AlgebraicGeometry.Space.QuasicoherentModule.homAddSubgroup`: the group of morphisms of modules on
  the objects that commute with the transition morphisms.
* `AlgebraicGeometry.Space.QuasicoherentModule.instPreadditive`

## Main results

* `AlgebraicGeometry.Space.modulePullback_additive`: the inverse image of modules is additive.
* `AlgebraicGeometry.Space.QuasicoherentModule.forget_additive`,
  `AlgebraicGeometry.Space.QuasicoherentModule.forget_reflectsIsomorphisms`: the functor to the
  modules on the objects is additive and reflects isomorphisms.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 06VZ, 0441, 03M1, 077X, 03LU
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {A : AlgebraicSpaces B S hS}

/-- The inverse image of modules along a morphism of algebraic spaces is additive. -/
instance modulePullback_additive {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (modulePullback B S hS f).Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (modulePullback B S hS f)
  exact Functor.additive_of_preservesBinaryBiproducts _

namespace QuasicoherentModule

variable {G : GroupoidInAlgebraicSpaces B S hS A}

/-- The morphisms of the modules on `U` that commute with the transition morphisms of two
quasi-coherent modules on a groupoid, as a subgroup. -/
def homAddSubgroup (M N : QuasicoherentModule B S hS G) :
    AddSubgroup (M.F.obj ⟶ N.F.obj) where
  carrier := {h | Compatible h}
  zero_mem' := by
    simp only [Compatible, Set.mem_ofPred_eq, Functor.map_zero, Limits.comp_zero, Limits.zero_comp]
  add_mem' {a b} ha hb := by
    simp only [Compatible, Set.mem_ofPred_eq, Functor.map_add, Preadditive.comp_add,
      Preadditive.add_comp] at ha hb ⊢
    rw [ha, hb]
  neg_mem' {a} ha := by
    simp only [Compatible, Set.mem_ofPred_eq, Functor.map_neg, Preadditive.comp_neg,
      Preadditive.neg_comp] at ha ⊢
    rw [ha]

/-- The morphisms of quasi-coherent modules on a groupoid are the morphisms of the modules on `U`
that commute with the transition morphisms. -/
def homEquiv (M N : QuasicoherentModule B S hS G) : (M ⟶ N) ≃ homAddSubgroup M N where
  toFun f := ⟨f.hom, compatible_hom f⟩
  invFun h := homMk h.1 h.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- The quasi-coherent modules on a groupoid in algebraic spaces form a preadditive category. -/
instance instPreadditive : Preadditive (QuasicoherentModule B S hS G) where
  homGroup M N := (homEquiv M N).addCommGroup
  add_comp _ _ _ f f' g :=
    QuasicoherentModule.Hom.ext (Preadditive.add_comp _ _ _ f.hom f'.hom g.hom)
  comp_add _ _ _ f g g' :=
    QuasicoherentModule.Hom.ext (Preadditive.comp_add _ _ _ f.hom g.hom g'.hom)

/-- The sum of morphisms is that of the morphisms of modules. -/
@[simp]
theorem hom_add {M N : QuasicoherentModule B S hS G} (f g : M ⟶ N) :
    (f + g).hom = f.hom + g.hom :=
  rfl

/-- The zero morphism is that of the modules. -/
@[simp]
theorem hom_zero (M N : QuasicoherentModule B S hS G) :
    QuasicoherentModule.Hom.hom (0 : M ⟶ N) = 0 :=
  rfl

/-- The functor to the modules on `U` is additive. -/
instance forget_additive (G : GroupoidInAlgebraicSpaces B S hS A) :
    (QuasicoherentModule.forget G).Additive where
  map_add := rfl

/-- A morphism of quasi-coherent modules on a groupoid is an isomorphism if the morphism of modules
on `U` is one. -/
instance forget_reflectsIsomorphisms :
    (QuasicoherentModule.forget G).ReflectsIsomorphisms where
  reflects {M N} f _ := by
    have hiso : IsIso f.hom := ‹IsIso ((QuasicoherentModule.forget G).map f)›
    have h : N.alpha ≫ (modulePullback B S hS G.source).map (inv f.hom) =
        (modulePullback B S hS G.target).map (inv f.hom) ≫ M.alpha := by
      rw [Functor.map_inv, Functor.map_inv, IsIso.comp_inv_eq, Category.assoc,
        IsIso.eq_inv_comp, f.comm]
    refine ⟨{ hom := inv f.hom, comm := h },
      QuasicoherentModule.Hom.ext ?_, QuasicoherentModule.Hom.ext ?_⟩
    · rw [comp_hom, id_hom, IsIso.hom_inv_id]
    · rw [comp_hom, id_hom, IsIso.inv_hom_id]

end QuasicoherentModule

end AlgebraicGeometry.Space

end
