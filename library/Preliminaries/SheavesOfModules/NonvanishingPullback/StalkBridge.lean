/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NonvanishingPullback/StalkBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.AmplePowers.ModuleStalk
public import Preliminaries.SheavesOfModules.NonvanishingTrivialize.Basic
public import Preliminaries.SheavesOfModules.PullbackTensorIso.PullbackStalkTensor

/-!
# The module structures on a stalk and the homomorphism of stalks

## Main results

* `DCAG.NonvanishingPullback.stalkModule_eq`: the two definitions of the module structure on a stalk
  of a module on a ringed space agree.
* `DCAG.NonvanishingPullback.stalkModule_eq_scheme`: the two definitions of the module structure on
  a stalk of a module on a scheme agree.
* `DCAG.NonvanishingPullback.mem_maximalSmul_iff`: the submodule `𝔪_y M_y` is the same for the two
  module structures.
* `DCAG.NonvanishingPullback.commStalkRingMap_germ`: the homomorphism of stalks sends the germ of
  `r` to the germ of its inverse image.
* `DCAG.NonvanishingPullback.commStalkRingMap_eq_stalkMap`: for a morphism of schemes,
  `DCAG.PullbackTensorIso.commStalkRingMap` is the homomorphism of local rings.
* `DCAG.NonvanishingPullback.isLocalHom_commStalkRingMap`: for a morphism of schemes,
  `DCAG.PullbackTensorIso.commStalkRingMap` is a local homomorphism.

## References

* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open RingedSpaceModuleAdjunction
open scoped DCAG.ModuleStalk

universe u

namespace DCAG.NonvanishingPullback

/-! ### The two module structures on a stalk -/

/-- The two definitions of the module structure on a stalk of a module on a ringed space agree. -/
theorem stalkModule_eq {Z : RingedSpace.{u, u}}
    (M : SheafOfModules.{u} (structureSheafRing Z)) (y
      : Z.carrier) :
    DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule Z M.val y =
      DCAG.NonvanishingTrivialize.stalkModule Z M y :=
  rfl

/-- The two definitions of the module structure on a stalk of a module on a scheme agree. -/
theorem stalkModule_eq_scheme {X : Scheme.{u}} (M : X.Modules) (y : X) :
    DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace M.val y =
      DCAG.ModuleStalk.stalkModule M y :=
  stalkModule_eq (Z := X.toRingedSpace) M y

/-- The submodule `𝔪_y M_y` is the same for the two module structures. -/
theorem mem_maximalSmul_iff {X : Scheme.{u}} (M : X.Modules) (y : X)
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf y) :
    m ∈ DCAG.ModuleStalk.maximalSmul M y ↔
      letI := DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace M.val y
      m ∈ IsLocalRing.maximalIdeal (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk
        X.toRingedSpace y) •
        (⊤ : Submodule (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X.toRingedSpace y)
          (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk X.toRingedSpace M.val y)) := by
  change m ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y) •
    (⊤ : Submodule (X.presheaf.stalk y)
      (TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf y)) ↔ _
  rw [← stalkModule_eq_scheme M y]
  exact Iff.rfl

/-! ### The comparison ring homomorphism is the stalk map -/

variable {X' X : Scheme.{u}} (i : X' ⟶ X) (x' : X')

/-- The homomorphism of stalks sends the germ of `r` to the germ of its inverse image. -/
theorem commStalkRingMap_germ {Z' Z : RingedSpace.{u, u}} (g : Z' ⟶ Z) (z' : Z'.carrier)
    (V : Opens Z.carrier) (hV : g.hom.base z' ∈ V) (r : Z.presheaf.obj (op V)) :
    DCAG.PullbackTensorIso.commStalkRingMap g z'
        ((Z.presheaf.germ V (g.hom.base z') hV).hom r) =
      (Z'.presheaf.germ ((Opens.map g.hom.base).obj V) z' hV).hom
        ((structureSheafHom g).hom.app (op V) r) := by
  have h1 : (DCAG.PullbackTensorIso.stalkRingEquiv Z (g.hom.base z'))
      ((Z.presheaf.germ V (g.hom.base z') hV).hom r) =
      DCAG.ModuleSkyscraper.germ (structureSheafRing Z) (g.hom.base z') V hV r :=
    DCAG.PullbackTensorIso.stalkRingEquiv_germ Z (g.hom.base z') V hV r
  have h2 := DCAG.ModuleSkyscraper.stalkRingMap_germ g.hom.base
      (structureSheafRing Z') (structureSheafRing Z) (structureSheafHom g) z' V hV r
  have h3 : (DCAG.PullbackTensorIso.stalkRingEquiv Z' z')
      ((Z'.presheaf.germ ((Opens.map g.hom.base).obj V) z' hV).hom
        ((structureSheafHom g).hom.app (op V) r)) =
      DCAG.ModuleSkyscraper.germ (structureSheafRing Z') z' ((Opens.map g.hom.base).obj V) hV
        ((structureSheafHom g).hom.app (op V) r) :=
    DCAG.PullbackTensorIso.stalkRingEquiv_germ Z' z' ((Opens.map g.hom.base).obj V) hV _
  refine (DCAG.PullbackTensorIso.stalkRingEquiv Z' z').injective ?_
  refine Eq.trans ?_ h3.symm
  change (DCAG.PullbackTensorIso.stalkRingEquiv Z' z')
      ((DCAG.PullbackTensorIso.stalkRingEquiv Z' z').symm
        ((DCAG.ModuleSkyscraper.ringedSpaceStalkRingMap g z').hom
          ((DCAG.PullbackTensorIso.stalkRingEquiv Z (g.hom.base z'))
            ((Z.presheaf.germ V (g.hom.base z') hV).hom r)))) = _
  refine (RingEquiv.apply_symm_apply _ _).trans ?_
  exact Eq.trans (congrArg (fun z ↦
    (DCAG.ModuleSkyscraper.ringedSpaceStalkRingMap g z').hom z) h1) h2

/-- For a morphism of schemes, `DCAG.PullbackTensorIso.commStalkRingMap` is the homomorphism of
local rings. -/
theorem commStalkRingMap_eq_stalkMap :
    DCAG.PullbackTensorIso.commStalkRingMap i.toLRSHom.toShHom x' = (i.stalkMap x').hom := by
  refine RingHom.ext fun t ↦ ?_
  obtain ⟨V, hV, r, hr⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf t
  refine Eq.trans (congrArg _ hr.symm)
    (Eq.trans (commStalkRingMap_germ i.toLRSHom.toShHom x' V hV r) ?_)
  exact Eq.trans (AlgebraicGeometry.Scheme.Hom.germ_stalkMap_apply i V x' hV r).symm
    (congrArg _ hr)

/-- For a morphism of schemes, `DCAG.PullbackTensorIso.commStalkRingMap` is a local homomorphism. -/
theorem isLocalHom_commStalkRingMap :
    IsLocalHom (DCAG.PullbackTensorIso.commStalkRingMap i.toLRSHom.toShHom x') :=
  (commStalkRingMap_eq_stalkMap i x') ▸ (inferInstance : IsLocalHom (i.stalkMap x').hom)

end DCAG.NonvanishingPullback

end
