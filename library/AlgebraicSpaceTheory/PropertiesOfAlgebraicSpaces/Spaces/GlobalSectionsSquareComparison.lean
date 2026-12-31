/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GlobalSectionsSquareComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyBaseChange
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsRingHomComposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleBaseChangeHorizontal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ToposModuleBaseChangeSquare
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.BaseChangeMateHorizontalPasting
public import Preliminaries.SitesAndSheaves.GlobalSections.GlobalSectionsRingHomComposition
public import SchemeTheory.Descent.AssociatedModule.NatIsoSquare
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.Recognition

/-!
# Global sections around a commutative square of algebraic spaces

Let `f' ≫ g = g' ≫ f` be a commutative square of algebraic spaces with `f : X ⟶ Y`, `g : Y' ⟶ Y` and
`f' : X' ⟶ Y'`, and let `N` be a module on `X'`. The global sections of `f_*g'_*N` and of `g_*f'_*N`
are those of `N`, compatibly with the comparison `f_*g'_*N ⟶ g_*f'_*N`.

## Main results

* `DCAG.Cohomology.SiteModules.globalSectionsPushforwardEquiv_eq_terminal`: for a morphism of ringed
  topoi, the identification of the global sections of a direct image with those of the module is, on
  compatible families, the comparison `MorphismOfTopoi.pushforwardTerminalHomEquiv` for the
  underlying sheaves of sets.
* `AlgebraicGeometry.Space.globalSectionsPushforwardIsoSite_hom_app_apply`: the same for the direct
  image `AlgebraicGeometry.Space.modulePushforward` of modules on algebraic spaces.
* `AlgebraicGeometry.Space.pushforwardTerminalHomEquiv_squareComparison`: the compatibility for
  sheaves of sets, with the comparison of the direct image of a composite and the composite of the
  direct images.
* `AlgebraicGeometry.Space.globalSectionsPushforwardIsoSite_squareComparison`: the compatibility for
  modules.

## References

* [Stacks Project, Tag 0732](https://stacks.math.columbia.edu/tag/0732)
* [Stacks Project, Tag 0736](https://stacks.math.columbia.edu/tag/0736)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open DCAG.Sheaves.RingedToposModules (pushforwardModules pushforwardModulesUnitHomEquiv)
open DCAG.Cohomology.SiteModules (pushforwardUnitHomEquiv globalSectionsFunctor)
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe w w' v u v' u'

namespace DCAG.Cohomology.SiteModules

open _root_.AlgebraicGeometry (RingedTopos)
open DCAG.Sheaves.RingedToposModules (pushforwardModules)

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y)

/-- For a morphism of ringed topoi, `DCAG.Cohomology.SiteModules.globalSectionsPushforwardEquiv` is,
on compatible families of sections, the comparison `MorphismOfTopoi.pushforwardTerminalHomEquiv` of
the global sections of the underlying sheaves of sets. -/
theorem globalSectionsPushforwardEquiv_eq_terminal
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (s : ((pushforwardModules f).obj N).sections) :
    globalSectionsPushforwardEquiv f N s =
      terminalHomEquivSections (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N)
        (f.toToposHom.pushforwardTerminalHomEquiv
          (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N)
          ((terminalHomEquivSections (f.toToposHom.pushforward.obj
            (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N))).symm s)) := by
  rw [globalSectionsPushforwardEquiv_apply]
  refine (Equiv.apply_symm_apply (terminalHomEquivSections
    (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N)) _).symm.trans ?_
  refine (congrArg (terminalHomEquivSections
    (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N))
    (unitTerminalHomEquiv_pushforwardUnitHomEquiv f N _)).trans ?_
  exact congrArg (fun z ↦ terminalHomEquivSections
    (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N)
    (f.toToposHom.pushforwardTerminalHomEquiv _ ((terminalHomEquivSections _).symm z)))
    (Equiv.apply_symm_apply (SheafOfModules.unitHomEquiv ((pushforwardModules f).obj N)) s)

end DCAG.Cohomology.SiteModules

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X X' Y Y' : AlgebraicSpaces B S hS}

/-- The inverse of a component of `AlgebraicGeometry.Space.modulePushforwardIso` is the identity on
sections. -/
theorem modulePushforwardIso_inv_app_val_app {Z W : AlgebraicSpaces B S hS} (k : Z ⟶ W)
    (M : Modules.{u, u} B S hS Z.1 Z.2) (V : (SmallEtale B S hS W.1)ᵒᵖ)
    (y : ((modulePushforward B S hS k).obj M).val.obj V) :
    ((modulePushforwardIso B S hS k).inv.app M).val.app V y = y :=
  (modulePushforwardIso_hom_app_val_app B S hS k M V
      (((modulePushforwardIso B S hS k).inv.app M).val.app V y)).symm.trans
    (modulesHom_val_app_congr (Iso.inv_hom_id_app (modulePushforwardIso B S hS k) M) V y)

/-- The global sections of the direct image of a module are the global sections of the direct image
of its underlying sheaf of sets. -/
abbrev modulePushforwardSectionsEquivToposPushforward {Z W : AlgebraicSpaces B S hS}
    (k : Z ⟶ W) (N : Modules.{u, u} B S hS Z.1 Z.2) :
    ((modulePushforward B S hS k).obj N).sections ≃
      ((smallEtaleRingedToposModulesHom B S hS k).toToposHom.pushforward.obj
        ((Sheaf.moduleSheafFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedTopos B S hS Z).O)).obj N)).obj.sections :=
  Equiv.refl _

/-- The comparison of the global sections of `f_*N` and of `N` (Stacks 0732) is the comparison of
the global sections of the underlying sheaves of sets. -/
theorem globalSectionsPushforwardIsoSite_hom_app_apply {Z W : AlgebraicSpaces B S hS}
    (k : Z ⟶ W) (N : Modules.{u, u} B S hS Z.1 Z.2)
    (s : ((modulePushforward B S hS k).obj N).sections) :
    ((globalSectionsPushforwardIsoSite B S hS k).hom.app N).hom s =
      terminalHomEquivSections ((Sheaf.moduleSheafFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS Z).O)).obj N)
        ((smallEtaleRingedToposModulesHom B S hS k).toToposHom.pushforwardTerminalHomEquiv _
          ((terminalHomEquivSections _).symm
            (modulePushforwardSectionsEquivToposPushforward k N s))) := by
  have h₀ : ((globalSectionsPushforwardIsoSite B S hS k).hom.app N).hom s =
      DCAG.Cohomology.SiteModules.globalSectionsPushforwardEquiv
        (smallEtaleRingedToposModulesHom B S hS k) N
        (((globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS W.1 W.2).O)).map
          ((modulePushforwardIso B S hS k).inv.app N)).hom s) := rfl
  have hsec : (terminalHomEquivSections
        ((smallEtaleRingedToposModulesHom B S hS k).toToposHom.pushforward.obj
          ((Sheaf.moduleSheafFunctor
            (DCAG.SheafOfModules.Tensor.ringSheaf
              (smallEtaleRingedTopos B S hS Z).O)).obj N))).symm
        (((globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS W.1 W.2).O)).map
          ((modulePushforwardIso B S hS k).inv.app N)).hom s) =
      (terminalHomEquivSections _).symm (modulePushforwardSectionsEquivToposPushforward k N s) :=
    Sheaf.hom_ext_sections fun V _ ↦ modulePushforwardIso_inv_app_val_app k N V (s.val V)
  exact h₀.trans ((DCAG.Cohomology.SiteModules.globalSectionsPushforwardEquiv_eq_terminal
    (smallEtaleRingedToposModulesHom B S hS k) N _).trans
    (congrArg (fun z ↦ terminalHomEquivSections ((Sheaf.moduleSheafFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS Z).O)).obj N)
        ((smallEtaleRingedToposModulesHom B S hS k).toToposHom.pushforwardTerminalHomEquiv _ z))
      hsec))

/-- `globalSectionsPushforwardIsoSite_hom_app_apply` in terms of the forgetful functor
`AlgebraicGeometry.Space.moduleSetSheafFunctor`. -/
theorem globalSectionsPushforwardIsoSite_hom_app_apply_set {Z W : AlgebraicSpaces B S hS}
    (k : Z ⟶ W) (N : Modules.{u, u} B S hS Z.1 Z.2)
    (s : ((modulePushforward B S hS k).obj N).sections) :
    ((globalSectionsPushforwardIsoSite B S hS k).hom.app N).hom s =
      terminalHomEquivSections ((moduleSetSheafFunctor B S hS Z).obj N)
        ((smallEtaleRingedToposModulesHom B S hS k).toToposHom.pushforwardTerminalHomEquiv _
          ((terminalHomEquivSections ((smallEtaleDirectImage B S hS k).obj
            ((moduleSetSheafFunctor B S hS Z).obj N))).symm s)) :=
  globalSectionsPushforwardIsoSite_hom_app_apply k N s

variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)

/-- The comparison of the global sections of a direct image of sheaves of sets with those of the
sheaf commutes with the identification given by an equality of morphisms of algebraic spaces. -/
theorem pushforwardTerminalHomEquiv_comp_eqToHom {Z W : AlgebraicSpaces B S hS} {k k' : Z ⟶ W}
    (h : k = k') (F : Sheaf (SmallEtale.topology B S hS Z.1) (Type u))
    (c : ⊤_ (Sheaf (SmallEtale.topology B S hS W.1) (Type u)) ⟶
      (smallEtaleDirectImage B S hS k).obj F) :
    (smallEtaleRingedToposModulesHom B S hS k').toToposHom.pushforwardTerminalHomEquiv F
        (c ≫ (eqToHom (congrArg (fun m : Z ⟶ W ↦ smallEtaleDirectImage B S hS m) h)).app F) =
      (smallEtaleRingedToposModulesHom B S hS k).toToposHom.pushforwardTerminalHomEquiv F c := by
  subst h
  exact congrArg _ ((congrArg (c ≫ ·) (eqToHom_app rfl F)).trans (Category.comp_id c))

/-- For a commutative square of algebraic spaces and a sheaf of sets `E` on `X'`, the comparison
`f_*g'_*E ⟶ g_*f'_*E` (Stacks 03G2, part (3)) commutes with the identifications of the global
sections of the two sides with those of `E`. -/
theorem pushforwardTerminalHomEquiv_squareComparison (comm : g' ≫ f = f' ≫ g)
    (E : Sheaf (SmallEtale.topology B S hS X'.1) (Type u))
    (x : ⊤_ (Sheaf (SmallEtale.topology B S hS Y.1) (Type u)) ⟶
      (smallEtaleDirectImage B S hS f).obj ((smallEtaleDirectImage B S hS g').obj E)) :
    (smallEtaleRingedToposModulesHom B S hS f').toToposHom.pushforwardTerminalHomEquiv E
        ((smallEtaleRingedToposModulesHom B S hS g).toToposHom.pushforwardTerminalHomEquiv
          ((smallEtaleDirectImage B S hS f').obj E)
          (x ≫ ((smallEtaleDirectImageCompIso B S hS g' f).hom ≫
            eqToHom (congrArg (fun k : X' ⟶ Y ↦ smallEtaleDirectImage B S hS k) comm) ≫
            (smallEtaleDirectImageCompIso B S hS f' g).inv).app E)) =
      (smallEtaleRingedToposModulesHom B S hS g').toToposHom.pushforwardTerminalHomEquiv E
        ((smallEtaleRingedToposModulesHom B S hS f).toToposHom.pushforwardTerminalHomEquiv
          ((smallEtaleDirectImage B S hS g').obj E) x) := by
  have h₂ := MorphismOfTopoi.pushforwardTerminalHomEquiv_natTrans
    (smallEtaleRingedToposModulesHom B S hS f').toToposHom
    (smallEtaleRingedToposModulesHom B S hS g).toToposHom
    (smallEtaleRingedToposModulesHom B S hS (f' ≫ g)).toToposHom
    (smallEtaleDirectImageCompIso B S hS f' g).hom E
    (x ≫ ((smallEtaleDirectImageCompIso B S hS g' f).hom ≫
      eqToHom (congrArg (fun k : X' ⟶ Y ↦ smallEtaleDirectImage B S hS k) comm) ≫
      (smallEtaleDirectImageCompIso B S hS f' g).inv).app E)
  have h₁ := MorphismOfTopoi.pushforwardTerminalHomEquiv_natTrans
    (smallEtaleRingedToposModulesHom B S hS g').toToposHom
    (smallEtaleRingedToposModulesHom B S hS f).toToposHom
    (smallEtaleRingedToposModulesHom B S hS (g' ≫ f)).toToposHom
    (smallEtaleDirectImageCompIso B S hS g' f).hom E x
  have heq : (x ≫ ((smallEtaleDirectImageCompIso B S hS g' f).hom ≫
        eqToHom (congrArg (fun k : X' ⟶ Y ↦ smallEtaleDirectImage B S hS k) comm) ≫
        (smallEtaleDirectImageCompIso B S hS f' g).inv).app E) ≫
        (smallEtaleDirectImageCompIso B S hS f' g).hom.app E =
      (x ≫ (smallEtaleDirectImageCompIso B S hS g' f).hom.app E) ≫
        (eqToHom (congrArg (fun k : X' ⟶ Y ↦ smallEtaleDirectImage B S hS k) comm)).app E := by
    simp only [NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact h₂.symm.trans ((congrArg _ heq).trans
    ((pushforwardTerminalHomEquiv_comp_eqToHom comm E _).trans h₁))

/-- The passage from global sections of the sheaf of sets underlying `k_*N` to global sections of
the direct image of the sheaf of sets underlying `N`, and back, is the identity. -/
theorem terminalHomEquivSections_symm_modulePushforwardSections {Z W : AlgebraicSpaces B S hS}
    (k : Z ⟶ W) (N : Modules.{u, u} B S hS Z.1 Z.2)
    (z : ⊤_ (Sheaf (SmallEtale.topology B S hS W.1) (Type u)) ⟶
      (moduleSetSheafFunctor B S hS W).obj ((modulePushforward B S hS k).obj N)) :
    (terminalHomEquivSections ((smallEtaleDirectImage B S hS k).obj
        ((moduleSetSheafFunctor B S hS Z).obj N))).symm
        (terminalHomEquivSections _ z) = z :=
  Equiv.symm_apply_apply (terminalHomEquivSections _) z

/-- The map on global sections induced by a morphism of modules into a direct image is the one
induced by the morphism of the underlying sheaves of sets. -/
theorem terminalHomEquivSections_symm_globalSectionsFunctor_map {Z W : AlgebraicSpaces B S hS}
    (k : Z ⟶ W) (N : Modules.{u, u} B S hS Z.1 Z.2) {M : Modules.{u, u} B S hS W.1 W.2}
    (φ : M ⟶ (modulePushforward B S hS k).obj N) (s : M.sections) :
    (terminalHomEquivSections ((smallEtaleDirectImage B S hS k).obj
        ((moduleSetSheafFunctor B S hS Z).obj N))).symm
        (((globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS W.1 W.2).O)).map φ).hom s) =
      (terminalHomEquivSections ((moduleSetSheafFunctor B S hS W).obj M)).symm s ≫
        (moduleSetSheafFunctor B S hS W).map φ :=
  rfl

/-- `pushforwardTerminalHomEquiv_squareComparison` in terms of compatible families of sections, for
a morphism `m` equal to the comparison `f_*g'_*E ≅ g_*f'_*E` of direct images around the square. -/
theorem terminalHomEquivSections_squareComparison (comm : g' ≫ f = f' ≫ g)
    (E : Sheaf (SmallEtale.topology B S hS X'.1) (Type u))
    (x : ⊤_ (Sheaf (SmallEtale.topology B S hS Y.1) (Type u)) ⟶
      (smallEtaleDirectImage B S hS f).obj ((smallEtaleDirectImage B S hS g').obj E))
    (m : (smallEtaleDirectImage B S hS f).obj ((smallEtaleDirectImage B S hS g').obj E) ⟶
      (smallEtaleDirectImage B S hS g).obj ((smallEtaleDirectImage B S hS f').obj E))
    (hm : m = ((smallEtaleDirectImageCompIso B S hS g' f).hom ≫
        eqToHom (congrArg (fun k : X' ⟶ Y ↦ smallEtaleDirectImage B S hS k) comm) ≫
        (smallEtaleDirectImageCompIso B S hS f' g).inv).app E) :
    terminalHomEquivSections E
        ((smallEtaleRingedToposModulesHom B S hS f').toToposHom.pushforwardTerminalHomEquiv E
          ((smallEtaleRingedToposModulesHom B S hS g).toToposHom.pushforwardTerminalHomEquiv
            ((smallEtaleDirectImage B S hS f').obj E) (x ≫ m))) =
      terminalHomEquivSections E
        ((smallEtaleRingedToposModulesHom B S hS g').toToposHom.pushforwardTerminalHomEquiv E
          ((smallEtaleRingedToposModulesHom B S hS f).toToposHom.pushforwardTerminalHomEquiv
            ((smallEtaleDirectImage B S hS g').obj E) x)) := by
  subst hm
  exact congrArg (terminalHomEquivSections E)
    (pushforwardTerminalHomEquiv_squareComparison f g f' g' comm E x)

/-- The global sections of `j_*k_*N` are those of `N`, compatibly with the identification for the
underlying sheaves of sets. -/
private theorem globalSectionsPushforwardIsoSite_hom_app_comp_apply
    {Z W V : AlgebraicSpaces B S hS} (k : Z ⟶ W) (j : W ⟶ V) (N : Modules.{u, u} B S hS Z.1 Z.2)
    (t : ((modulePushforward B S hS j).obj ((modulePushforward B S hS k).obj N)).sections) :
    ((globalSectionsPushforwardIsoSite B S hS k).hom.app N).hom
        (((globalSectionsPushforwardIsoSite B S hS j).hom.app
          ((modulePushforward B S hS k).obj N)).hom t) =
      terminalHomEquivSections ((moduleSetSheafFunctor B S hS Z).obj N)
        ((smallEtaleRingedToposModulesHom B S hS k).toToposHom.pushforwardTerminalHomEquiv
          ((moduleSetSheafFunctor B S hS Z).obj N)
          ((smallEtaleRingedToposModulesHom B S hS j).toToposHom.pushforwardTerminalHomEquiv
            ((smallEtaleDirectImage B S hS k).obj ((moduleSetSheafFunctor B S hS Z).obj N))
            ((terminalHomEquivSections ((smallEtaleDirectImage B S hS j).obj
              ((smallEtaleDirectImage B S hS k).obj
                ((moduleSetSheafFunctor B S hS Z).obj N)))).symm t))) := by
  refine (globalSectionsPushforwardIsoSite_hom_app_apply_set k N _).trans ?_
  refine congrArg (fun z ↦ terminalHomEquivSections _
      ((smallEtaleRingedToposModulesHom B S hS k).toToposHom.pushforwardTerminalHomEquiv _ z)) ?_
  refine (congrArg (fun w ↦ (terminalHomEquivSections _).symm w)
    (globalSectionsPushforwardIsoSite_hom_app_apply_set j
      ((modulePushforward B S hS k).obj N) t)).trans
    ?_
  exact terminalHomEquivSections_symm_modulePushforwardSections k N _

/-- One side of `globalSectionsPushforwardIsoSite_squareComparison`, on underlying sheaves of
sets. -/
theorem globalSectionsPushforwardIsoSite_squareComparison_right
    (N : Modules.{u, u} B S hS X'.1 X'.2)
    (s : ((modulePushforward B S hS f).obj ((modulePushforward B S hS g').obj N)).sections) :
    ((globalSectionsPushforwardIsoSite B S hS g').hom.app N).hom
        (((globalSectionsPushforwardIsoSite B S hS f).hom.app
          ((modulePushforward B S hS g').obj N)).hom s) =
      terminalHomEquivSections ((moduleSetSheafFunctor B S hS X').obj N)
        ((smallEtaleRingedToposModulesHom B S hS g').toToposHom.pushforwardTerminalHomEquiv
          ((moduleSetSheafFunctor B S hS X').obj N)
          ((smallEtaleRingedToposModulesHom B S hS f).toToposHom.pushforwardTerminalHomEquiv
            ((smallEtaleDirectImage B S hS g').obj ((moduleSetSheafFunctor B S hS X').obj N))
            ((terminalHomEquivSections ((smallEtaleDirectImage B S hS f).obj
              ((smallEtaleDirectImage B S hS g').obj
                ((moduleSetSheafFunctor B S hS X').obj N)))).symm s))) := by
  exact globalSectionsPushforwardIsoSite_hom_app_comp_apply g' f N s

/-- The other side of `globalSectionsPushforwardIsoSite_squareComparison`, on underlying sheaves of
sets. -/
theorem globalSectionsPushforwardIsoSite_squareComparison_left (comm : g' ≫ f = f' ≫ g)
    (N : Modules.{u, u} B S hS X'.1 X'.2)
    (s : ((modulePushforward B S hS f).obj ((modulePushforward B S hS g').obj N)).sections) :
    ((globalSectionsPushforwardIsoSite B S hS f').hom.app N).hom
        (((globalSectionsPushforwardIsoSite B S hS g).hom.app
          ((modulePushforward B S hS f').obj N)).hom
          (((globalSectionsFunctor.{u + 1, u, u, u}
            (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)).map
            ((modulePushforwardSquareComparison B S hS g' f' f g comm).app N)).hom s)) =
      terminalHomEquivSections ((moduleSetSheafFunctor B S hS X').obj N)
        ((smallEtaleRingedToposModulesHom B S hS f').toToposHom.pushforwardTerminalHomEquiv
          ((moduleSetSheafFunctor B S hS X').obj N)
          ((smallEtaleRingedToposModulesHom B S hS g).toToposHom.pushforwardTerminalHomEquiv
            ((smallEtaleDirectImage B S hS f').obj ((moduleSetSheafFunctor B S hS X').obj N))
            ((terminalHomEquivSections ((smallEtaleDirectImage B S hS f).obj
              ((smallEtaleDirectImage B S hS g').obj
                ((moduleSetSheafFunctor B S hS X').obj N)))).symm s ≫
              (moduleSetSheafFunctor B S hS Y).map
                ((modulePushforwardSquareComparison B S hS g' f' f g comm).app N)))) := by
  have h₂ := terminalHomEquivSections_symm_globalSectionsFunctor_map g
    ((modulePushforward B S hS f').obj N)
    ((modulePushforwardSquareComparison B S hS g' f' f g comm).app N) s
  refine (globalSectionsPushforwardIsoSite_hom_app_comp_apply f' g N _).trans ?_
  exact congrArg (fun z ↦ terminalHomEquivSections _
    ((smallEtaleRingedToposModulesHom B S hS f').toToposHom.pushforwardTerminalHomEquiv _
      ((smallEtaleRingedToposModulesHom B S hS g).toToposHom.pushforwardTerminalHomEquiv _ z))) h₂

/-- For a commutative square of algebraic spaces and a module `N` on `X'`, the comparison
`f_*g'_*N ⟶ g_*f'_*N` commutes with the identifications of the global sections of the two sides with
those of `N` (Stacks 0732). -/
theorem globalSectionsPushforwardIsoSite_squareComparison (comm : g' ≫ f = f' ≫ g)
    (N : Modules.{u, u} B S hS X'.1 X'.2)
    (s : ((modulePushforward B S hS f).obj ((modulePushforward B S hS g').obj N)).sections) :
    ((globalSectionsPushforwardIsoSite B S hS f').hom.app N).hom
        (((globalSectionsPushforwardIsoSite B S hS g).hom.app
          ((modulePushforward B S hS f').obj N)).hom
          (((globalSectionsFunctor.{u + 1, u, u, u}
            (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)).map
            ((modulePushforwardSquareComparison B S hS g' f' f g comm).app N)).hom s)) =
      ((globalSectionsPushforwardIsoSite B S hS g').hom.app N).hom
        (((globalSectionsPushforwardIsoSite B S hS f).hom.app
          ((modulePushforward B S hS g').obj N)).hom s) := by
  refine (globalSectionsPushforwardIsoSite_squareComparison_left f g f' g' comm N s).trans ?_
  refine Eq.trans ?_ (globalSectionsPushforwardIsoSite_squareComparison_right f g' N s).symm
  exact terminalHomEquivSections_squareComparison f g f' g' comm _ _ _
    (moduleSetSheafFunctor_map_modulePushforwardSquareComparison B S hS g' f' f g comm N)

end AlgebraicGeometry.Space
