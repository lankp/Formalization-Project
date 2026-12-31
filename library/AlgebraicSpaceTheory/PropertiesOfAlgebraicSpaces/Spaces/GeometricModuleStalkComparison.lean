/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricModuleStalkComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.Categories.Functor.Bifunctor
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkGerm
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionInverseImage
public import Preliminaries.ModulesOnSites.Sheaf.FlatStalk

/-!
# Two forms of the stalk of a sheaf of modules

Let $p$ be a point of a site, $O$ a sheaf of commutative rings and $F$ a sheaf of $O$-modules. The
stalk of $F$ at $p$ has two forms: `DCAG.moduleStalk` is a colimit over all neighbourhoods of $p$,
and `DCAG.moduleStalkLarge` is a colimit over a small final category of neighbourhoods. This file
proves that they are isomorphic, compatibly with germs.

## Main definitions

* `DCAG.moduleStalkLargeToModuleStalk`, `DCAG.moduleStalkToModuleStalkLarge`: the maps between the
  two stalks that send germs to germs.
* `DCAG.moduleStalkLargeLinearEquiv`, `DCAG.moduleStalkLargeIso`: the isomorphism of the two stalks.

## Main results

* `DCAG.exists_ringStalkGerm_and_moduleStalkLargeGerm`: elements of the stalks of $O$ and $F$ are
  germs of sections over a common neighbourhood.

## References

* [Stacks Project, Tag 04EQ](https://stacks.math.columbia.edu/tag/04EQ)
* [Stacks Project, Tag 05VB](https://stacks.math.columbia.edu/tag/05VB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe w v t

attribute [local instance] FinallySmall.preservesColimitsOfShape_of_isFiltered

namespace DCAG

variable {C : Type t} [Category.{v} C] [LocallySmall.{w} C]
  {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (p : J.Point.{w}) (O : Sheaf J CommRingCat.{w})
  (F : SheafOfModules.{w} (commRingSheafToRingSheaf O))

/-! ### The maps between the two stalks -/

/-- The germ in `DCAG.moduleStalk` of a section over a neighbourhood of `p`, as a map on the lifted
sections. -/
def liftedModuleStalkGerm (U : C) (ξ : p.fiber.obj U) :
    (liftedSectionPresheaf.{w} O F).obj (op U) ⟶ AddCommGrpCat.of (moduleStalk p O F) :=
  AddCommGrpCat.ofHom ((moduleStalkGerm p O F U ξ).comp
    (AddEquiv.ulift (α := F.val.obj (op U))).toAddMonoidHom)

/-- The maps `DCAG.liftedModuleStalkGerm` are compatible with restriction. -/
theorem liftedModuleStalkGerm_w ⦃V U : C⦄ (g : V ⟶ U) (η : p.fiber.obj V) :
    (liftedSectionPresheaf.{w} O F).map g.op ≫ liftedModuleStalkGerm p O F V η =
      liftedModuleStalkGerm p O F U (p.fiber.map g η) :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦ moduleStalkGerm_restrict p O F g η s.down)

/-- The germ maps of `DCAG.moduleStalkLarge` are compatible with restriction. -/
theorem moduleStalkLargeGerm_hom_w ⦃V U : C⦄ (g : V ⟶ U) (η : p.fiber.obj V) :
    F.val.presheaf.map g.op ≫ AddCommGrpCat.ofHom (moduleStalkLargeGerm p O F V η) =
      AddCommGrpCat.ofHom (moduleStalkLargeGerm p O F U (p.fiber.map g η)) :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦ moduleStalkLargeGerm_w p O F g η s)

/-- The map from `DCAG.moduleStalkLarge` to `DCAG.moduleStalk` that sends germs to germs. -/
def moduleStalkLargeToModuleStalk : moduleStalkLarge.{w} p O F →+ moduleStalk p O F :=
  (p.presheafFiberDesc (liftedModuleStalkGerm p O F)
      (liftedModuleStalkGerm_w p O F)).hom.comp
    (moduleStalkLargeFinalIso.{w} p O F).hom.hom

/-- The map from `DCAG.moduleStalk` to `DCAG.moduleStalkLarge` that sends germs to germs. -/
def moduleStalkToModuleStalkLarge : moduleStalk p O F →+ moduleStalkLarge.{w} p O F :=
  (p.presheafFiberDesc (P := F.val.presheaf)
    (fun U ξ ↦ AddCommGrpCat.ofHom (moduleStalkLargeGerm p O F U ξ))
    (moduleStalkLargeGerm_hom_w p O F)).hom

/-- The map `DCAG.moduleStalkLargeToModuleStalk` sends the germ of a section to its germ. -/
theorem moduleStalkLargeToModuleStalk_germ (U : C) (ξ : p.fiber.obj U)
    (s : F.val.obj (op U)) :
    moduleStalkLargeToModuleStalk p O F (moduleStalkLargeGerm p O F U ξ s) =
      moduleStalkGerm p O F U ξ s := by
  have h : (moduleStalkLargeFinalIso.{w} p O F).hom.hom
      ((moduleStalkLargeFinalIso.{w} p O F).inv.hom
        (p.toPresheafFiber U ξ (liftedSectionPresheaf.{w} O F) (ULift.up s))) =
      p.toPresheafFiber U ξ (liftedSectionPresheaf.{w} O F) (ULift.up s) :=
    ConcreteCategory.congr_hom (moduleStalkLargeFinalIso.{w} p O F).inv_hom_id _
  refine Eq.trans (congrArg
    (p.presheafFiberDesc (liftedModuleStalkGerm p O F)
      (liftedModuleStalkGerm_w p O F)).hom h) ?_
  exact ConcreteCategory.congr_hom
    (p.toPresheafFiber_presheafFiberDesc (liftedModuleStalkGerm p O F)
      (liftedModuleStalkGerm_w p O F) U ξ) (ULift.up s)

/-- The map `DCAG.moduleStalkToModuleStalkLarge` sends the germ of a section to its germ. -/
theorem moduleStalkToModuleStalkLarge_germ (U : C) (ξ : p.fiber.obj U)
    (s : F.val.obj (op U)) :
    moduleStalkToModuleStalkLarge p O F (moduleStalkGerm p O F U ξ s) =
      moduleStalkLargeGerm p O F U ξ s :=
  ConcreteCategory.congr_hom
    (p.toPresheafFiber_presheafFiberDesc (P := F.val.presheaf)
      (fun U ξ ↦ AddCommGrpCat.ofHom (moduleStalkLargeGerm p O F U ξ))
      (moduleStalkLargeGerm_hom_w p O F) U ξ) s

/-! ### The isomorphism -/

/-- The map `DCAG.moduleStalkToModuleStalkLarge` is a left inverse of
`DCAG.moduleStalkLargeToModuleStalk`. -/
theorem moduleStalkLargeToModuleStalk_leftInverse :
    Function.LeftInverse (moduleStalkToModuleStalkLarge p O F)
      (moduleStalkLargeToModuleStalk p O F) := by
  intro z
  obtain ⟨U, ξ, s, rfl⟩ := moduleStalkLargeGerm_jointly_surjective p O F z
  rw [moduleStalkLargeToModuleStalk_germ, moduleStalkToModuleStalkLarge_germ]

/-- The map `DCAG.moduleStalkToModuleStalkLarge` is a right inverse of
`DCAG.moduleStalkLargeToModuleStalk`. -/
theorem moduleStalkLargeToModuleStalk_rightInverse :
    Function.RightInverse (moduleStalkToModuleStalkLarge p O F)
      (moduleStalkLargeToModuleStalk p O F) := by
  intro z
  obtain ⟨U, ξ, s, rfl⟩ := moduleStalkGerm_jointly_surjective p O F z
  rw [moduleStalkToModuleStalkLarge_germ, moduleStalkLargeToModuleStalk_germ]

/-- An element of the stalk of `O` and an element of the stalk of `F` are germs of sections over a
common neighbourhood of `p`. -/
theorem exists_ringStalkGerm_and_moduleStalkLargeGerm
    (r : (p.presheafFiber (A := CommRingCat.{w})).obj O.obj)
    (z : moduleStalkLarge.{w} p O F) :
    ∃ (U : C) (ξ : p.fiber.obj U) (a : (commRingSheafToRingSheaf O).obj.obj (op U))
      (s : F.val.obj (op U)),
      ringStalkGerm p O U ξ a = r ∧ moduleStalkLargeGerm p O F U ξ s = z := by
  obtain ⟨U₁, ξ₁, a₀, ha₀⟩ := ringStalkGerm_jointly_surjective p O r
  obtain ⟨U₂, ξ₂, s₀, hs₀⟩ := moduleStalkLargeGerm_jointly_surjective p O F z
  obtain ⟨V, η, g₁, g₂, hg₁, hg₂⟩ := exists_common_neighborhood₂ p
    (fun _ : Unit ↦ U₁) (fun _ : Unit ↦ U₂) (fun _ ↦ ξ₁) (fun _ ↦ ξ₂)
  refine ⟨V, η, ((commRingSheafToRingSheaf O).obj.map (g₁ ()).op).hom a₀,
    (F.val.map (g₂ ()).op).hom s₀, ?_, ?_⟩
  · rwa [ringStalkGerm_restrict, hg₁ ()]
  · rwa [moduleStalkLargeGerm_w, hg₂ ()]

/-- The isomorphism of the two stalks of `F` as abelian groups. -/
def moduleStalkLargeAddEquiv : moduleStalkLarge.{w} p O F ≃+ moduleStalk p O F where
  __ := moduleStalkLargeToModuleStalk p O F
  invFun := moduleStalkToModuleStalkLarge p O F
  left_inv := moduleStalkLargeToModuleStalk_leftInverse p O F
  right_inv := moduleStalkLargeToModuleStalk_rightInverse p O F

/-- The isomorphism of the two stalks of `F`, linear over the stalk of `O`. -/
def moduleStalkLargeLinearEquiv :
    moduleStalkLarge.{w} p O F ≃ₗ[(p.presheafFiber (A := CommRingCat.{w})).obj O.obj]
      moduleStalk p O F where
  __ := moduleStalkLargeAddEquiv p O F
  map_smul' r z := by
    obtain ⟨U, ξ, a, s, rfl, rfl⟩ := exists_ringStalkGerm_and_moduleStalkLargeGerm p O F r z
    change moduleStalkLargeToModuleStalk p O F
        (p.toPresheafFiber U ξ O.obj a • moduleStalkLargeGerm p O F U ξ s) =
      p.toPresheafFiber U ξ O.obj a •
        moduleStalkLargeToModuleStalk p O F (moduleStalkLargeGerm p O F U ξ s)
    rw [← moduleStalkLargeGerm_smul, moduleStalkLargeToModuleStalk_germ,
      moduleStalkLargeToModuleStalk_germ, moduleStalkGerm_smul]
    rfl

/-- The isomorphism of the two stalks of `F` as modules over the stalk of `O`. -/
def moduleStalkLargeIso : moduleStalkLarge.{w} p O F ≅ moduleStalk p O F :=
  (moduleStalkLargeLinearEquiv p O F).toModuleIso

end DCAG

end

end
