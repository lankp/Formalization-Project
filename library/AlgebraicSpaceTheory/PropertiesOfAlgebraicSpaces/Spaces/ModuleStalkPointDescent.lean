/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleStalkPointDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import Mathlib.Topology.Sheaves.Skyscraper
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkGerm
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos

/-!
# Maps from the stalk of a sheaf of modules

## Main definitions

* `DCAG.liftedPresheafFiberDesc`: the homomorphism from the stalk of a presheaf given by compatible
  homomorphisms on its sections.
* `DCAG.moduleStalkLargeDescOfCompatibleFamily`: the homomorphism from the stalk of `F` given by
  compatible homomorphisms on its sections.
* `DCAG.liftedPresheafFiberEquiv`: the stalk of a presheaf of modules is that of its sheafification.
* `DCAG.moduleStalkLargeDescOfLocallyBijective`: the homomorphism from the stalk of `F` given by
  compatible homomorphisms on the sections of a presheaf whose sheafification is `F`.

## Main results

* `DCAG.toPresheafFiber_liftedPresheafFiberDesc`: the value of `liftedPresheafFiberDesc` on a germ.
* `DCAG.moduleStalkLargeDescOfCompatibleFamily_germ`: the value of
  `moduleStalkLargeDescOfCompatibleFamily` on a germ.
* `DCAG.moduleStalkLargeDescOfCompatibleFamily_smul`: the homomorphism
  `moduleStalkLargeDescOfCompatibleFamily` is semilinear if the given ones are.
* `DCAG.moduleStalkLargeGerm_exists_of_locallyBijective`: every element of the stalk of `F` is the
  germ of a section of a presheaf with a locally surjective morphism to `F`.
* `DCAG.liftedPresheafFiberEquiv_toPresheafFiber`: the value of `liftedPresheafFiberEquiv` on a
  germ.
* `DCAG.moduleStalkLargeDescOfLocallyBijective_germ`: the value of
  `moduleStalkLargeDescOfLocallyBijective` on a germ.
* `DCAG.moduleStalkLargeDescOfLocallyBijective_smul`: the homomorphism
  `moduleStalkLargeDescOfLocallyBijective` is semilinear if the given ones are.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m v w t

attribute [local instance] FinallySmall.preservesColimitsOfShape_of_isFiltered

namespace DCAG

variable {C : Type t} [Category.{v} C] [LocallySmall.{w} C]
  {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (p : J.Point.{w}) (O : Sheaf J CommRingCat.{w})
  (F : SheafOfModules.{m} (commRingSheafToRingSheaf O))

/-! ### Descending a family of maps on the sections of an arbitrary presheaf -/

section LiftedDesc

variable {Q : Cᵒᵖ ⥤ AddCommGrpCat.{m}} {A : Type (max w m)} [AddCommGroup A]
  (φ : ∀ (U : C) (_x : p.fiber.obj U), Q.obj (op U) →+ A)
  (hφ : ∀ ⦃U V : C⦄ (f : U ⟶ V) (x : p.fiber.obj U) (s : Q.obj (op V)),
    φ U x (Q.map f.op s) = φ V (p.fiber.map f x) s)

/-- The homomorphisms `φ` on the sections with raised universe. -/
noncomputable def liftedDescApp (U : C) (x : p.fiber.obj U) :
    (Q ⋙ AddCommGrpCat.uliftFunctor.{w}).obj (op U) ⟶ AddCommGrpCat.of A :=
  AddCommGrpCat.ofHom ((φ U x).comp (AddEquiv.ulift (α := Q.obj (op U))).toAddMonoidHom)

omit [LocallySmall.{w} C] [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
include hφ in
/-- The homomorphisms `liftedDescApp` are compatible with restriction. -/
theorem liftedDescApp_w ⦃U V : C⦄ (f : U ⟶ V) (x : p.fiber.obj U) :
    (Q ⋙ AddCommGrpCat.uliftFunctor.{w}).map f.op ≫ liftedDescApp p φ U x =
      liftedDescApp p φ V (p.fiber.map f x) := by
  ext s
  exact hφ f x s.down

/-- The homomorphism from the stalk of a presheaf given by compatible homomorphisms on its sections.
-/
noncomputable def liftedPresheafFiberDesc :
    (p.presheafFiber (A := AddCommGrpCat.{max w m})).obj
        (Q ⋙ AddCommGrpCat.uliftFunctor.{w}) ⟶ AddCommGrpCat.of A :=
  p.presheafFiberDesc (liftedDescApp p φ) (liftedDescApp_w p φ hφ)

omit [LocallySmall.{w} C] [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The value of `liftedPresheafFiberDesc` on a germ. -/
theorem toPresheafFiber_liftedPresheafFiberDesc (U : C) (x : p.fiber.obj U)
    (s : Q.obj (op U)) :
    liftedPresheafFiberDesc p φ hφ
        (p.toPresheafFiber U x (Q ⋙ AddCommGrpCat.uliftFunctor.{w}) (ULift.up s)) =
      φ U x s :=
  ConcreteCategory.congr_hom
    (p.toPresheafFiber_presheafFiberDesc (liftedDescApp p φ) (liftedDescApp_w p φ hφ) U x)
    (ULift.up s)

end LiftedDesc

/-- A homomorphism from the stalk is semilinear if it is so on germs. -/
private theorem stalk_smul_of_germ {R' : Type*} [Ring R'] {A : Type*} [AddCommGroup A]
    [Module R' A] {M : PresheafOfModules.{m} (commRingSheafToRingSheaf O).obj}
    (γ : ∀ U : C, p.fiber.obj U → M.obj (op U) → moduleStalkLarge.{m} p O F)
    (D : moduleStalkLarge.{m} p O F →+ A) (φ : ∀ (U : C) (_x : p.fiber.obj U), M.obj (op U) →+ A)
    (θ : ((p.presheafFiber (A := CommRingCat.{w})).obj O.obj) →+* R')
    (hγ : ∀ z, ∃ (U : C) (x : p.fiber.obj U) (s : M.obj (op U)), γ U x s = z)
    (hγw : ∀ {U V : C} (f : U ⟶ V) (x : p.fiber.obj U) (s : M.obj (op V)),
      γ U x (M.map f.op s) = γ V (p.fiber.map f x) s)
    (hγsmul : ∀ (U : C) (x : p.fiber.obj U) (r : (commRingSheafToRingSheaf O).obj.obj (op U))
      (s : M.obj (op U)), γ U x (r • s) = p.toPresheafFiber U x O.obj r • γ U x s)
    (hD : ∀ (U : C) (x : p.fiber.obj U) (s : M.obj (op U)), D (γ U x s) = φ U x s)
    (hsmul : ∀ (U : C) (x : p.fiber.obj U)
      (r : (commRingSheafToRingSheaf O).obj.obj (op U)) (s : M.obj (op U)),
      φ U x (r • s) = θ (p.toPresheafFiber U x O.obj r) • φ U x s)
    (r : (p.presheafFiber (A := CommRingCat.{w})).obj O.obj) (z : moduleStalkLarge.{m} p O F) :
    D (r • z) = θ r • D z := by
  obtain ⟨U, xU, s, rfl⟩ := hγ z
  obtain ⟨V, yV, a, rfl⟩ := p.toPresheafFiber_jointly_surjective (P := O.obj) r
  obtain ⟨W, f, g, -⟩ :=
    IsCofilteredOrEmpty.cone_objs (p.fiber.elementsMk U xU) (p.fiber.elementsMk V yV)
  set a' : (commRingSheafToRingSheaf O).obj.obj (op W.1) := O.obj.map g.1.op a with ha'
  set s' : M.obj (op W.1) := M.map f.1.op s with hs'
  have hr : p.toPresheafFiber W.1 W.2 O.obj a' = p.toPresheafFiber V yV O.obj a := by
    rw [ha', p.toPresheafFiber_w_apply g.1 W.2 O.obj a, g.2]
  have hz : γ W.1 W.2 s' = γ U xU s := by rw [hs', hγw, f.2]
  calc D (p.toPresheafFiber V yV O.obj a • γ U xU s)
      = D (γ W.1 W.2 (a' • s')) := by rw [hγsmul, hr, hz]
    _ = θ (p.toPresheafFiber W.1 W.2 O.obj a') • D (γ W.1 W.2 s') := by rw [hD, hsmul, hD]
    _ = θ (p.toPresheafFiber V yV O.obj a) • D (γ U xU s) := by rw [hr, hz]

/-! ### Descending a family of maps on the sections of the sheaf itself -/

section Desc

variable {A : Type (max w m)} [AddCommGroup A]
  (φ : ∀ (U : C) (_x : p.fiber.obj U), F.val.obj (op U) →+ A)
  (hφ : ∀ ⦃U V : C⦄ (f : U ⟶ V) (x : p.fiber.obj U) (s : F.val.obj (op V)),
    φ U x (F.val.map f.op s) = φ V (p.fiber.map f x) s)

/-- The homomorphism from the stalk of `F` given by compatible homomorphisms on its sections. -/
noncomputable def moduleStalkLargeDescOfCompatibleFamily : moduleStalkLarge.{m} p O F →+ A :=
  (liftedPresheafFiberDesc (Q := F.val.presheaf) p φ hφ).hom.comp
    (moduleStalkLargeFinalIso.{m} p O F).hom.hom

/-- The value of `moduleStalkLargeDescOfCompatibleFamily` on a germ. -/
theorem moduleStalkLargeDescOfCompatibleFamily_germ (U : C) (x : p.fiber.obj U)
    (s : F.val.obj (op U)) :
    moduleStalkLargeDescOfCompatibleFamily p O F φ hφ (moduleStalkLargeGerm p O F U x s) =
      φ U x s := by
  have h : (moduleStalkLargeFinalIso.{m} p O F).hom
      ((moduleStalkLargeFinalIso.{m} p O F).inv
        (p.toPresheafFiber U x (liftedSectionPresheaf.{m} O F) (ULift.up s))) =
      p.toPresheafFiber U x (liftedSectionPresheaf.{m} O F) (ULift.up s) :=
    ConcreteCategory.congr_hom (moduleStalkLargeFinalIso.{m} p O F).inv_hom_id _
  change liftedPresheafFiberDesc (Q := F.val.presheaf) p φ hφ
    ((moduleStalkLargeFinalIso.{m} p O F).hom
      ((moduleStalkLargeFinalIso.{m} p O F).inv
        (p.toPresheafFiber U x (liftedSectionPresheaf.{m} O F) (ULift.up s)))) = _
  rw [h]
  exact toPresheafFiber_liftedPresheafFiberDesc (Q := F.val.presheaf) p φ hφ U x s

/-- The homomorphism `moduleStalkLargeDescOfCompatibleFamily` is semilinear if the given ones are.
-/
theorem moduleStalkLargeDescOfCompatibleFamily_smul {R' : Type*} [Ring R'] [Module R' A]
    (θ : ((p.presheafFiber (A := CommRingCat.{w})).obj O.obj) →+* R')
    (hsmul : ∀ (U : C) (x : p.fiber.obj U)
      (r : (commRingSheafToRingSheaf O).obj.obj (op U)) (s : F.val.obj (op U)),
      φ U x (r • s) = θ (p.toPresheafFiber U x O.obj r) • φ U x s)
    (r : (p.presheafFiber (A := CommRingCat.{w})).obj O.obj)
    (z : moduleStalkLarge.{m} p O F) :
    moduleStalkLargeDescOfCompatibleFamily p O F φ hφ (r • z) =
      θ r • moduleStalkLargeDescOfCompatibleFamily p O F φ hφ z := by
  exact stalk_smul_of_germ p O F (M := F.val)
    (fun U x s ↦ moduleStalkLargeGerm p O F U x s) _ φ θ
    (moduleStalkLargeGerm_jointly_surjective p O F) (moduleStalkLargeGerm_w p O F)
    (moduleStalkLargeGerm_smul p O F) (moduleStalkLargeDescOfCompatibleFamily_germ p O F φ hφ)
    hsmul r z

end Desc

/-! ### Descending a family of maps on the sections of a presheaf of modules -/

section LocallyBijective

variable {M₀ : PresheafOfModules.{m} (commRingSheafToRingSheaf O).obj}
  (ψ : M₀.presheaf ⟶ F.val.presheaf)
  [Presheaf.IsLocallySurjective J ψ] [Presheaf.IsLocallyInjective J ψ]

omit [Presheaf.IsLocallyInjective J ψ] in
/-- Every element of the stalk of `F` is the germ of a section of a presheaf with a locally
surjective morphism to `F`. -/
theorem moduleStalkLargeGerm_exists_of_locallyBijective (z : moduleStalkLarge.{m} p O F) :
    ∃ (U : C) (x : p.fiber.obj U) (s : M₀.obj (op U)),
      moduleStalkLargeGerm p O F U x (ψ.app (op U) s) = z := by
  obtain ⟨U, x, t, rfl⟩ := moduleStalkLargeGerm_jointly_surjective p O F z
  obtain ⟨V, f, ⟨s, hs⟩, y, hy⟩ := p.jointly_surjective _
    (Presheaf.imageSieve_mem J ψ (U := op U) t) x
  refine ⟨V, y, s, ?_⟩
  rw [hs]
  exact (moduleStalkLargeGerm_w p O F f y t).trans
    (congrArg (fun z ↦ moduleStalkLargeGerm p O F U z t) hy)

variable {A : Type (max w m)} [AddCommGroup A]
  (φ : ∀ (U : C) (_x : p.fiber.obj U), M₀.obj (op U) →+ A)
  (hφ : ∀ ⦃U V : C⦄ (f : U ⟶ V) (x : p.fiber.obj U) (s : M₀.obj (op V)),
    φ U x (M₀.map f.op s) = φ V (p.fiber.map f x) s)

/-- The stalk of a presheaf of modules is that of its sheafification. -/
noncomputable def liftedPresheafFiberEquiv :
    ((p.presheafFiber (A := AddCommGrpCat.{max w m})).obj
        (M₀.presheaf ⋙ AddCommGrpCat.uliftFunctor.{w}) : Type (max w m)) ≃+
      (p.presheafFiber (A := AddCommGrpCat.{max w m})).obj (liftedSectionPresheaf.{m} O F) :=
  letI : PreservesFilteredColimitsOfSize.{w, w} (forget AddCommGrpCat.{max w m}) :=
    preservesFilteredColimitsOfSize_shrink _
  AddEquiv.ofBijective
    ((p.presheafFiber (A := AddCommGrpCat.{max w m})).map
      (Functor.whiskerRight ψ AddCommGrpCat.uliftFunctor.{w})).hom
    (p.toPresheafFiber_map_bijective _)

/-- The value of `liftedPresheafFiberEquiv` on a germ. -/
theorem liftedPresheafFiberEquiv_toPresheafFiber (U : C) (x : p.fiber.obj U)
    (s : M₀.obj (op U)) :
    liftedPresheafFiberEquiv p O F ψ
        (p.toPresheafFiber U x (M₀.presheaf ⋙ AddCommGrpCat.uliftFunctor.{w}) (ULift.up s)) =
      p.toPresheafFiber U x (liftedSectionPresheaf.{m} O F) (ULift.up (ψ.app (op U) s)) := by
  change ((p.presheafFiber (A := AddCommGrpCat.{max w m})).map
      (Functor.whiskerRight ψ AddCommGrpCat.uliftFunctor.{w}))
      (p.toPresheafFiber U x (M₀.presheaf ⋙ AddCommGrpCat.uliftFunctor.{w}) (ULift.up s)) = _
  exact ConcreteCategory.congr_hom
    (p.toPresheafFiber_naturality (Functor.whiskerRight ψ AddCommGrpCat.uliftFunctor.{w}) U x)
    (ULift.up s)

/-- The homomorphism from the stalk of `F` given by compatible homomorphisms on the sections of a
presheaf whose sheafification is `F`. -/
noncomputable def moduleStalkLargeDescOfLocallyBijective : moduleStalkLarge.{m} p O F →+ A :=
  ((liftedPresheafFiberDesc (Q := M₀.presheaf) p φ hφ).hom.comp
    (liftedPresheafFiberEquiv p O F ψ).symm.toAddMonoidHom).comp
      (moduleStalkLargeFinalIso.{m} p O F).hom.hom

/-- The value of `moduleStalkLargeDescOfLocallyBijective` on a germ. -/
theorem moduleStalkLargeDescOfLocallyBijective_germ (U : C) (x : p.fiber.obj U)
    (s : M₀.obj (op U)) :
    moduleStalkLargeDescOfLocallyBijective p O F ψ φ hφ
        (moduleStalkLargeGerm p O F U x (ψ.app (op U) s)) = φ U x s := by
  have hnat := liftedPresheafFiberEquiv_toPresheafFiber p O F ψ U x s
  have hfinal : (moduleStalkLargeFinalIso.{m} p O F).hom
      ((moduleStalkLargeFinalIso.{m} p O F).inv
        (p.toPresheafFiber U x (liftedSectionPresheaf.{m} O F)
          (ULift.up (ψ.app (op U) s)))) =
      p.toPresheafFiber U x (liftedSectionPresheaf.{m} O F) (ULift.up (ψ.app (op U) s)) :=
    ConcreteCategory.congr_hom (moduleStalkLargeFinalIso.{m} p O F).inv_hom_id _
  change liftedPresheafFiberDesc (Q := M₀.presheaf) p φ hφ
    ((liftedPresheafFiberEquiv p O F ψ).symm
      ((moduleStalkLargeFinalIso.{m} p O F).hom
        ((moduleStalkLargeFinalIso.{m} p O F).inv
          (p.toPresheafFiber U x (liftedSectionPresheaf.{m} O F)
            (ULift.up (ψ.app (op U) s)))))) = _
  rw [hfinal, ← hnat, (liftedPresheafFiberEquiv p O F ψ).symm_apply_apply]
  exact toPresheafFiber_liftedPresheafFiberDesc (Q := M₀.presheaf) p φ hφ U x s

/-- The homomorphism `moduleStalkLargeDescOfLocallyBijective` is semilinear if the given ones are.
-/
theorem moduleStalkLargeDescOfLocallyBijective_smul {R' : Type*} [Ring R'] [Module R' A]
    (θ : ((p.presheafFiber (A := CommRingCat.{w})).obj O.obj) →+* R')
    (hψ : ∀ (X : Cᵒᵖ) (r : (commRingSheafToRingSheaf O).obj.obj X) (s : M₀.obj X),
      ψ.app X (r • s) = r • ψ.app X s)
    (hsmul : ∀ (U : C) (x : p.fiber.obj U)
      (r : (commRingSheafToRingSheaf O).obj.obj (op U)) (s : M₀.obj (op U)),
      φ U x (r • s) = θ (p.toPresheafFiber U x O.obj r) • φ U x s)
    (r : (p.presheafFiber (A := CommRingCat.{w})).obj O.obj)
    (z : moduleStalkLarge.{m} p O F) :
    moduleStalkLargeDescOfLocallyBijective p O F ψ φ hφ (r • z) =
      θ r • moduleStalkLargeDescOfLocallyBijective p O F ψ φ hφ z := by
  refine stalk_smul_of_germ p O F (fun U x s ↦ moduleStalkLargeGerm p O F U x (ψ.app (op U) s)) _
    φ θ (moduleStalkLargeGerm_exists_of_locallyBijective p O F ψ) (fun {U V} f x s ↦ ?_)
    (fun U x r s ↦ ?_) (moduleStalkLargeDescOfLocallyBijective_germ p O F ψ φ hφ) hsmul r z
  · exact (congrArg (moduleStalkLargeGerm p O F U x)
      (ConcreteCategory.congr_hom (ψ.naturality f.op) s)).trans
      (moduleStalkLargeGerm_w p O F f x _)
  · exact (congrArg (moduleStalkLargeGerm p O F U x) (hψ _ r s)).trans
      (moduleStalkLargeGerm_smul p O F U x r _)

end LocallyBijective

end DCAG

end
