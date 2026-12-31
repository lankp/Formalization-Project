/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PullbackPseudofunctor/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceDifferentials

/-!
# The pullback of sheaves of modules along a composition

Let `f' : X'' ⟶ X'` and `f : X' ⟶ X` be morphisms of ringed spaces.

## Main definitions

* `DCAG.PullbackPseudofunctor.modulePullbackIdIso`: the pullback along the identity is the identity.
* `DCAG.PullbackPseudofunctor.modulePullbackCompIso`: `(f' ≫ f)^* ≅ f'^* ∘ f^*`, the isomorphism
  compatible with the adjunctions between pullback and pushforward.

## Main results

* `DCAG.PullbackPseudofunctor.modulePullbackCompIso_eq_pullbackComp_symm`: it is the inverse of
  `SheafOfModules.pullbackComp`.
* `DCAG.PullbackPseudofunctor.modulePullbackCompIso_assoc`: it is associative.

## References

* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
* [Stacks Project, Tag 0097](https://stacks.math.columbia.edu/tag/0097)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Functor
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.PullbackPseudofunctor

variable {X X' X'' : RingedSpace.{u, u}}

/-- The adjunction between the identity and the pushforward along the identity. -/
noncomputable def idAdjunction (X : RingedSpace.{u, u}) :
    𝟭 (SheafOfModules.{u} (structureSheafRing X)) ⊣ modulePushforward (𝟙 X) :=
  Adjunction.id

/-- The pullback of sheaves of modules along the identity is the identity. -/
noncomputable def modulePullbackIdIso (X : RingedSpace.{u, u}) :
    modulePullback (𝟙 X) ≅ 𝟭 (SheafOfModules.{u} (structureSheafRing X)) :=
  Adjunction.leftAdjointUniq (modulePullbackPushforwardAdjunction (𝟙 X)) (idAdjunction X)

/-- The isomorphism `modulePullbackIdIso` is compatible with the units of the adjunctions. -/
theorem unit_comp_map_modulePullbackIdIso_hom_app (X : RingedSpace.{u, u})
    (M : SheafOfModules.{u} (structureSheafRing X)) :
    (modulePullbackPushforwardAdjunction (𝟙 X)).unit.app M ≫
        (modulePushforward (𝟙 X)).map ((modulePullbackIdIso X).hom.app M) =
      (idAdjunction X).unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app _ (idAdjunction X) M

/-- The adjunction between `f'^* ∘ f^*` and `(f' ≫ f)_*`. -/
noncomputable def compAdjunction (f : X' ⟶ X) (f' : X'' ⟶ X') :
    modulePullback f ⋙ modulePullback f' ⊣ modulePushforward (f' ≫ f) :=
  (modulePullbackPushforwardAdjunction f).comp (modulePullbackPushforwardAdjunction f')

/-- The unit of the adjunction between `f'^* ∘ f^*` and `(f' ≫ f)_*` is the composition of the two
units. -/
theorem compAdjunction_unit_app (f : X' ⟶ X) (f' : X'' ⟶ X')
    (M : SheafOfModules.{u} (structureSheafRing X)) :
    (compAdjunction f f').unit.app M =
      (modulePullbackPushforwardAdjunction f).unit.app M ≫
        (modulePushforward f).map
          ((modulePullbackPushforwardAdjunction f').unit.app ((modulePullback f).obj M)) :=
  Adjunction.comp_unit_app _ _ M

/-- The isomorphism `(f' ≫ f)^* ≅ f'^* ∘ f^*`. -/
noncomputable def modulePullbackCompIso (f : X' ⟶ X) (f' : X'' ⟶ X') :
    modulePullback (f' ≫ f) ≅ modulePullback f ⋙ modulePullback f' :=
  Adjunction.leftAdjointUniq (modulePullbackPushforwardAdjunction (f' ≫ f))
    (compAdjunction f f')

section Equations

variable (f : X' ⟶ X) (f' : X'' ⟶ X') (M : SheafOfModules.{u} (structureSheafRing X))

/-- The morphism `(f' ≫ f)^* M ⟶ f'^*(f^* M)` corresponds by adjunction to the composition of the
two units. -/
theorem homEquiv_modulePullbackCompIso_hom_app :
    (modulePullbackPushforwardAdjunction (f' ≫ f)).homEquiv M
        ((modulePullback f').obj ((modulePullback f).obj M))
        ((modulePullbackCompIso f f').hom.app M) =
      (modulePullbackPushforwardAdjunction f).unit.app M ≫
        (modulePushforward f).map
          ((modulePullbackPushforwardAdjunction f').unit.app ((modulePullback f).obj M)) :=
  (Adjunction.homEquiv_leftAdjointUniq_hom_app _ (compAdjunction f f') M).trans
    (compAdjunction_unit_app f f' M)

/-- A morphism `(f' ≫ f)^* M ⟶ f'^*(f^* M)` that corresponds by adjunction to the composition of the
two units is `modulePullbackComparison`. -/
private theorem eq_modulePullbackComparison_of_homEquiv
    (c : (modulePullback (f' ≫ f)).obj M ⟶
      (modulePullback f').obj ((modulePullback f).obj M))
    (hc : (modulePullbackPushforwardAdjunction (f' ≫ f)).homEquiv M
        ((modulePullback f').obj ((modulePullback f).obj M)) c =
      (modulePullbackPushforwardAdjunction f).unit.app M ≫
        (modulePushforward f).map
          ((modulePullbackPushforwardAdjunction f').unit.app ((modulePullback f).obj M))) :
    c = Sheaves.RingedSpaceDifferentials.modulePullbackComparison f f' M :=
  ((modulePullbackPushforwardAdjunction (f' ≫ f)).homEquiv M
    ((modulePullback f').obj ((modulePullback f).obj M))).injective
    (hc.trans
      (Sheaves.RingedSpaceDifferentials.homEquiv_modulePullbackComparison f f' M).symm)

/-- The components of `modulePullbackCompIso` are the morphisms `modulePullbackComparison`. -/
theorem modulePullbackCompIso_hom_app :
    (modulePullbackCompIso f f').hom.app M =
      Sheaves.RingedSpaceDifferentials.modulePullbackComparison f f' M :=
  eq_modulePullbackComparison_of_homEquiv f f' M _
    (homEquiv_modulePullbackCompIso_hom_app f f' M)

/-- The morphism `modulePullbackComparison f f' M : (f' ≫ f)^* M ⟶ f'^*(f^* M)` is an isomorphism.
-/
instance isIso_modulePullbackComparison :
    IsIso (Sheaves.RingedSpaceDifferentials.modulePullbackComparison f f' M) :=
  (modulePullbackCompIso_hom_app f f' M) ▸
    inferInstanceAs (IsIso ((modulePullbackCompIso f f').hom.app M))

/-- The isomorphism `modulePullbackCompIso` is compatible with the units of the adjunctions. -/
theorem unit_comp_map_modulePullbackCompIso_hom_app :
    (modulePullbackPushforwardAdjunction (f' ≫ f)).unit.app M ≫
        (modulePushforward (f' ≫ f)).map ((modulePullbackCompIso f f').hom.app M) =
      (modulePullbackPushforwardAdjunction f).unit.app M ≫
        (modulePushforward f).map
          ((modulePullbackPushforwardAdjunction f').unit.app ((modulePullback f).obj M)) :=
  (Adjunction.unit_leftAdjointUniq_hom_app _ (compAdjunction f f') M).trans
    (compAdjunction_unit_app f f' M)

/-- The morphism `(f' ≫ f)^* M ⟶ f'^*(f^* M)` is natural in `M`. -/
theorem modulePullbackComparison_naturality {M N : SheafOfModules.{u} (structureSheafRing X)}
    (g : M ⟶ N) :
    Sheaves.RingedSpaceDifferentials.modulePullbackComparison f f' M ≫
        (modulePullback f').map ((modulePullback f).map g) =
      (modulePullback (f' ≫ f)).map g ≫
        Sheaves.RingedSpaceDifferentials.modulePullbackComparison f f' N := by
  rw [← modulePullbackCompIso_hom_app, ← modulePullbackCompIso_hom_app]
  exact ((modulePullbackCompIso f f').hom.naturality g).symm

end Equations

/-- The isomorphism `modulePullbackCompIso` is the inverse of `SheafOfModules.pullbackComp`. -/
theorem modulePullbackCompIso_eq_pullbackComp_symm (f : X' ⟶ X) (f' : X'' ⟶ X') :
    modulePullbackCompIso f f' =
      letI : (SheafOfModules.pushforward (structureSheafHom f)).IsRightAdjoint :=
        modulePushforward_isRightAdjoint f
      letI : (SheafOfModules.pushforward (structureSheafHom f')).IsRightAdjoint :=
        modulePushforward_isRightAdjoint f'
      (SheafOfModules.pullbackComp (structureSheafHom f) (structureSheafHom f')).symm :=
  rfl

/-- For `X''' ⟶ X'' ⟶ X' ⟶ X`, given by `h`, `g` and `f`, the two isomorphisms `(h ≫ g ≫ f)^* M ≅
h^*(g^*(f^* M))` are equal. -/
theorem modulePullbackCompIso_assoc {X''' : RingedSpace.{u, u}} (f : X' ⟶ X) (g : X'' ⟶ X')
    (h : X''' ⟶ X'') (M : SheafOfModules.{u} (structureSheafRing X)) :
    (modulePullbackCompIso f (h ≫ g)).hom.app M ≫
        (modulePullbackCompIso g h).hom.app ((modulePullback f).obj M) =
      (modulePullbackCompIso (g ≫ f) h).hom.app M ≫
        (modulePullback h).map ((modulePullbackCompIso f g).hom.app M) := by
  have key := NatTrans.congr_app (congrArg Iso.inv (SheafOfModules.pullback_assoc.{u}
    (structureSheafHom f) (structureSheafHom g) (structureSheafHom h))) M
  simp only [Iso.trans_inv, NatTrans.comp_app, isoWhiskerLeft_inv, isoWhiskerRight_inv,
    whiskerLeft_app, whiskerRight_app, Iso.symm_inv, Functor.associator_hom_app,
    Category.comp_id, Category.assoc] at key
  simp only [modulePullbackCompIso_eq_pullbackComp_symm, Iso.symm_hom]
  exact key

end DCAG.PullbackPseudofunctor
