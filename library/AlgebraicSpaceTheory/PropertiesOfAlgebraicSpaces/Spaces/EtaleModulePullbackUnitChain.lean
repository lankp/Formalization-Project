/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleModulePullbackUnitChain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitStepThree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitStepTwo

/-!
# The unit of étale restriction of modules and of sheaves of sets

Let $τ : V → W$ be an étale morphism of algebraic spaces and $F$ an $𝒪_W$-module. The unit $F →
τ_*(F|_V)$ of the adjunction for modules is, as a map of sheaves of sets, the unit of the adjunction
for sheaves of sets.

## Main results

* `AlgebraicGeometry.Space.moduleSheafFunctor_map_etaleModulePullbackAdjunction_unit_app`: the two
  units are equal.

## References

* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
-/

@[expose] public section

open CategoryTheory Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules
open DCAG.Sheaves.GradedAlgebraEssentiallySmall

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {V W : AlgebraicSpaces B S hS} (τ : V ⟶ W) (hτ : IsEtale B S hS τ.hom)

/-- For each $𝒪_W$-module $M$, the unit $M → τ_*τ^*M$ of pullback and pushforward is, as a map of
sheaves of sets, adjoint to the map $x ↦ 1 ⊗ x$ from $τ^{-1}M$ to $τ^*M$. -/
theorem moduleSheafFunctor_map_modulePullbackAdjunction_unit_app_homEquiv
    (M : Modules.{u, u} B S hS W.1 W.2) :
    (Sheaf.moduleSheafFunctor.{u, u, u + 1} (structureRingSheaf B S hS W)).map
        ((modulePullbackAdjunction B S hS τ).unit.app M) =
      (smallEtaleRingedToposHom B S hS τ).toToposHom.adj.homEquiv _ _
        (pullbackScalarUnit (smallEtaleRingedToposHom B S hS τ) M) :=
  moduleSheafFunctor_map_modulePullbackAdjunction_unit_app B S hS τ M

include hτ

/-- The map adjoint to $x ↦ 1 ⊗ x$, followed by the direct image of $τ^*F ≅ F|_V$, is adjoint to the
composite $τ^{-1}F → τ^*F ≅ F|_V$. -/
theorem homEquiv_pullbackScalarUnit_comp (F : Modules.{u, u} B S hS W.1 W.2) :
    (smallEtaleRingedToposHom B S hS τ).toToposHom.adj.homEquiv _ _
          (pullbackScalarUnit (smallEtaleRingedToposHom B S hS τ) F) ≫
        (smallEtaleDirectImage B S hS τ).map
          ((Sheaf.moduleSheafFunctor.{u, u, u + 1} (structureRingSheaf B S hS V)).map
            ((modulePullbackIsoEtaleModulePullback B S hS τ hτ).hom.app F)) =
      (smallEtaleRingedToposHom B S hS τ).toToposHom.adj.homEquiv _ _
        (pullbackScalarUnit (smallEtaleRingedToposHom B S hS τ) F ≫
          (Sheaf.moduleSheafFunctor.{u, u, u + 1} (structureRingSheaf B S hS V)).map
            ((modulePullbackIsoEtaleModulePullback B S hS τ hτ).hom.app F)) :=
  ((smallEtaleRingedToposHom B S hS τ).toToposHom.adj.homEquiv_naturality_right _ _).symm

/-- The unit $F → τ_*(F|_V)$ for modules is, as a map of sheaves of sets, adjoint to the composite
$τ^{-1}F → τ^*F ≅ F|_V$. -/
theorem moduleSheafFunctor_map_etaleModulePullbackAdjunction_unit_app_homEquiv
    (F : Modules.{u, u} B S hS W.1 W.2) :
    (Sheaf.moduleSheafFunctor.{u, u, u + 1} (structureRingSheaf B S hS W)).map
        ((etaleModulePullbackAdjunction B S hS τ hτ).unit.app F) =
      (smallEtaleRingedToposHom B S hS τ).toToposHom.adj.homEquiv _ _
        (pullbackScalarUnit (smallEtaleRingedToposHom B S hS τ) F ≫
          (Sheaf.moduleSheafFunctor.{u, u, u + 1} (structureRingSheaf B S hS V)).map
            ((modulePullbackIsoEtaleModulePullback B S hS τ hτ).hom.app F)) :=
  ((moduleSheafFunctor_map_etaleModulePullbackAdjunction_unit_app_comp B S hS τ hτ F).trans
    (congrArg
      (fun k ↦ k ≫ (smallEtaleDirectImage B S hS τ).map
        ((Sheaf.moduleSheafFunctor.{u, u, u + 1} (structureRingSheaf B S hS V)).map
          ((modulePullbackIsoEtaleModulePullback B S hS τ hτ).hom.app F)))
      (moduleSheafFunctor_map_modulePullbackAdjunction_unit_app_homEquiv B S hS τ F))).trans
    (homEquiv_pullbackScalarUnit_comp B S hS τ hτ F)

/-- The composite $τ^{-1}F → τ^*F ≅ F|_V$ and the isomorphism $τ^{-1}F ≅ F|_V$ of sheaves of sets
have the same adjoint map. -/
theorem homEquiv_pullbackScalarUnit_comp_modulePullbackIsoEtaleModulePullback
    (F : Modules.{u, u} B S hS W.1 W.2) :
    (smallEtaleRingedToposHom B S hS τ).toToposHom.adj.homEquiv _ _
        (pullbackScalarUnit (smallEtaleRingedToposHom B S hS τ) F ≫
          (Sheaf.moduleSheafFunctor.{u, u, u + 1} (structureRingSheaf B S hS V)).map
            ((modulePullbackIsoEtaleModulePullback B S hS τ hτ).hom.app F)) =
      (smallEtaleRingedToposHom B S hS τ).toToposHom.adj.homEquiv _ _
        ((smallToposMorphismTypeUInverseImageIso B S hS τ hτ).hom.app
          (moduleSetSheaf B S hS W F)) :=
  congrArg _ (pullbackScalarUnit_comp_modulePullbackIsoEtaleModulePullback B S hS τ hτ F)

/-- The unit $F → τ_*(F|_V)$ for modules is, as a map of sheaves of sets, adjoint to the isomorphism
$τ^{-1}F ≅ F|_V$ of the inverse image with the restriction. -/
theorem moduleSheafFunctor_map_etaleModulePullbackAdjunction_unit_app_homEquiv_inverseImageIso
    (F : Modules.{u, u} B S hS W.1 W.2) :
    (Sheaf.moduleSheafFunctor.{u, u, u + 1} (structureRingSheaf B S hS W)).map
        ((etaleModulePullbackAdjunction B S hS τ hτ).unit.app F) =
      (smallEtaleRingedToposHom B S hS τ).toToposHom.adj.homEquiv
          (moduleSetSheaf B S hS W F)
          ((Sheaf.moduleSheafFunctor.{u, u, u + 1} (structureRingSheaf B S hS V)).obj
            ((etaleModulePullback.{u, u} B S hS τ hτ).obj F))
        ((smallToposMorphismTypeUInverseImageIso B S hS τ hτ).hom.app
          (moduleSetSheaf B S hS W F)) :=
  (moduleSheafFunctor_map_etaleModulePullbackAdjunction_unit_app_homEquiv B S hS τ hτ F).trans
    (homEquiv_pullbackScalarUnit_comp_modulePullbackIsoEtaleModulePullback B S hS τ hτ F)

/-- The isomorphism $τ^{-1}F ≅ F|_V$ of the inverse image with the restriction is adjoint to the
unit of étale restriction of sheaves of sets. -/
theorem homEquiv_smallToposMorphismTypeU_inverseImageIso_hom_app_moduleSheaf
    (F : Modules.{u, u} B S hS W.1 W.2) :
    (smallEtaleRingedToposHom B S hS τ).toToposHom.adj.homEquiv
          (moduleSetSheaf B S hS W F)
          ((Sheaf.moduleSheafFunctor.{u, u, u + 1} (structureRingSheaf B S hS V)).obj
            ((etaleModulePullback.{u, u} B S hS τ hτ).obj F))
        ((smallToposMorphismTypeUInverseImageIso B S hS τ hτ).hom.app
          (moduleSetSheaf B S hS W F)) =
      (smallEtaleSetRestrictionAdjunction B S hS τ hτ).unit.app
        (moduleSetSheaf B S hS W F) :=
  homEquiv_smallToposMorphismTypeU_inverseImageIso_hom_app B S hS τ hτ (moduleSetSheaf B S hS W F)

/-- The unit $F → τ_*(F|_V)$ of étale restriction of $𝒪$-modules is, as a map of sheaves of sets,
the unit of étale restriction of sheaves of sets. -/
theorem moduleSheafFunctor_map_etaleModulePullbackAdjunction_unit_app
    (F : Modules.{u, u} B S hS W.1 W.2) :
    (Sheaf.moduleSheafFunctor.{u, u, u + 1} (structureRingSheaf B S hS W)).map
        ((etaleModulePullbackAdjunction B S hS τ hτ).unit.app F) =
      (smallEtaleSetRestrictionAdjunction B S hS τ hτ).unit.app
        (moduleSetSheaf B S hS W F) :=
  (moduleSheafFunctor_map_etaleModulePullbackAdjunction_unit_app_homEquiv_inverseImageIso
      B S hS τ hτ F).trans
    (homEquiv_smallToposMorphismTypeU_inverseImageIso_hom_app_moduleSheaf B S hS τ hτ F)

end AlgebraicGeometry.Space

end
