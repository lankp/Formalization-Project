/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePullbackCompIsoEtaleRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.Canonical
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.EtaleComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RestrictExtensionByZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData

/-!
# Étale restriction of modules and composition

Let `h : D ⟶ A` and `g : A ⟶ C` be étale morphisms of algebraic spaces. The inverse image of modules
along an étale morphism is étale restriction (Stacks 03LW). Étale restrictions compose strictly, the
inverse images only up to `modulePullbackCompIso`. That the two are compatible is
`AlgebraicGeometry.Space.modulePullbackCompIso_hom_comp_etaleRestriction`, once the
adjunction defined here is known to have the same unit as the one for `h ≫ g`.

## Main definitions

* `AlgebraicGeometry.Space.etaleModulePullbackComp`: iterated étale restriction is étale
  restriction along the composite.
* `AlgebraicGeometry.Space.etaleModulePullbackCompAdjunction`: the adjunction for `h ≫ g` composed
  from those for `g` and `h`.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LV](https://stacks.math.columbia.edu/tag/03LV)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace CategoryTheory.Adjunction

universe v₁ v₂ u₁ u₂

variable {CC : Type u₁} [Category.{v₁} CC] {DD : Type u₂} [Category.{v₂} DD]

/-- The comparison of two left adjoints of a functor depends on the second adjunction only through
its unit. -/
theorem leftAdjointUniq_hom_congr_unit {F F' : CC ⥤ DD} {G : DD ⥤ CC} (adj1 : F ⊣ G)
    (adj2 adj3 : F' ⊣ G) (hu : adj2.unit = adj3.unit) :
    (leftAdjointUniq adj1 adj2).hom = (leftAdjointUniq adj1 adj3).hom := by
  refine natTrans_ext adj1 fun A ↦ ?_
  rw [unit_leftAdjointUniq_hom_app, unit_leftAdjointUniq_hom_app, hu]

/-- If the second adjunction is transported along `iso : F' ≅ F''`, then the comparison of left
adjoints is composed with `iso`. -/
theorem leftAdjointUniq_hom_ofNatIsoLeft {F F' F'' : CC ⥤ DD} {G : DD ⥤ CC} (adj1 : F ⊣ G)
    (adj2 : F' ⊣ G) (iso : F' ≅ F'') :
    (leftAdjointUniq adj1 (adj2.ofNatIsoLeft iso)).hom =
      (leftAdjointUniq adj1 adj2).hom ≫ iso.hom := by
  refine natTrans_ext adj1 fun A ↦ ?_
  rw [unit_leftAdjointUniq_hom_app, NatTrans.comp_app, G.map_comp, ← Category.assoc,
    unit_leftAdjointUniq_hom_app, ofNatIsoLeft_unit, NatTrans.comp_app,
    Functor.whiskerRight_app]

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {A C D X Y : AlgebraicSpaces B S hS}

/-- The homomorphism of structure sheaves for étale restriction along `f : X ⟶ Y`: the identity of
`𝒪_X`. -/
def etaleRestrictionRingMap (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) ⟶
      ((smallEtalePostcomp B S hS f hf).sheafPushforwardContinuous RingCat.{u}
          (smallEtaleRingedSite B S hS X.1 X.2).J
          (smallEtaleRingedSite B S hS Y.1 Y.2).J).obj
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O) :=
  𝟙 _

/-- The function `etaleSect` is given by `modulePullbackIsoEtaleModulePullback`. -/
theorem etaleSect_eq (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (M : Modules.{u, u} B S hS Y.1 Y.2) (U : SmallEtale B S hS X.1)
    (m : ((modulePullback B S hS f).obj M).val.obj (op U)) :
    QuasiCoherentDescent.etaleSect B S hS f hf M U m =
      ((modulePullbackIsoEtaleModulePullback B S hS f hf).hom.app M).val.app (op U) m :=
  rfl

section Comp

variable (h : D ⟶ A) (g : A ⟶ C) (hh : IsEtale B S hS h.hom) (hg : IsEtale B S hS g.hom)
    (hhg : IsEtale B S hS (h ≫ g).hom)

/-- The composite of the functors of small étale sites given by `h` and `g` is continuous. -/
local instance smallEtaleRingedSite_isContinuous_smallEtalePostcomp_comp :
    (smallEtalePostcomp B S hS h hh ⋙ smallEtalePostcomp B S hS g hg).IsContinuous
      (smallEtaleRingedSite B S hS D.1 D.2).J (smallEtaleRingedSite B S hS C.1 C.2).J :=
  Functor.isContinuous_comp (smallEtalePostcomp B S hS h hh)
    (smallEtalePostcomp B S hS g hg) (smallEtaleRingedSite B S hS D.1 D.2).J
    (smallEtaleRingedSite B S hS A.1 A.2).J (smallEtaleRingedSite B S hS C.1 C.2).J

/-- The homomorphism of structure sheaves for the composite of étale restrictions along `g` and
`h`. -/
def etaleRestrictionRingMapComp :
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS D.1 D.2).O) ⟶
      ((smallEtalePostcomp B S hS h hh ⋙
            smallEtalePostcomp B S hS g hg).sheafPushforwardContinuous RingCat.{u}
          (smallEtaleRingedSite B S hS D.1 D.2).J
          (smallEtaleRingedSite B S hS C.1 C.2).J).obj
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS C.1 C.2).O) :=
  𝟙 _

/-- Étale restriction along `g` and then along `h` is étale restriction along `h ≫ g`. -/
def etaleModulePullbackComp :
    etaleModulePullback.{u, u} B S hS g hg ⋙ etaleModulePullback.{u, u} B S hS h hh ≅
      etaleModulePullback.{u, u} B S hS (h ≫ g) hhg :=
  (SheafOfModules.pushforwardComp (F := smallEtalePostcomp B S hS h hh)
      (G := smallEtalePostcomp B S hS g hg) (etaleRestrictionRingMap B S hS h hh)
      (etaleRestrictionRingMap B S hS g hg) :
    etaleModulePullback.{u, u} B S hS g hg ⋙ etaleModulePullback.{u, u} B S hS h hh ≅
      SheafOfModules.pushforward
        (F := smallEtalePostcomp B S hS h hh ⋙ smallEtalePostcomp B S hS g hg)
        (etaleRestrictionRingMapComp B S hS h g hh hg))

/-- The isomorphism `etaleModulePullbackComp` is the identity on sections. -/
theorem etaleModulePullbackComp_hom_app_val_app (M : Modules.{u, u} B S hS C.1 C.2)
    (U : SmallEtale B S hS D.1)
    (m : ((etaleModulePullback.{u, u} B S hS g hg).obj M).val.obj
      (op ((smallEtalePostcomp B S hS h hh).obj U))) :
    ((etaleModulePullbackComp B S hS h g hh hg hhg).hom.app M).val.app (op U) m = m :=
  rfl

/-- The adjunction between étale restriction and direct image along `h ≫ g` that is composed from
those for `g` and `h`. -/
def etaleModulePullbackCompAdjunction :
    etaleModulePullback.{u, u} B S hS (h ≫ g) hhg ⊣ modulePushforward B S hS (h ≫ g) :=
  (((etaleModulePullbackAdjunction B S hS g hg).comp
        (etaleModulePullbackAdjunction B S hS h hh)).ofNatIsoRight
      (modulePushforwardCompIso B S hS h g)).ofNatIsoLeft
    (etaleModulePullbackComp B S hS h g hh hg hhg)

/-- The étale restriction of a morphism `φ` has over a chart `U` the value of `φ` over `U` as a
chart of the target. -/
theorem etaleModulePullback_map_val_app {M N : Modules.{u, u} B S hS A.1 A.2} (φ : M ⟶ N)
    (U : SmallEtale B S hS D.1)
    (m : ((etaleModulePullback.{u, u} B S hS h hh).obj M).val.obj (op U)) :
    ((etaleModulePullback.{u, u} B S hS h hh).map φ).val.app (op U) m =
      φ.val.app (op ((smallEtalePostcomp B S hS h hh).obj U)) m := rfl

end Comp

end AlgebraicGeometry.Space

end
