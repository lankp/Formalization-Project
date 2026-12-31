/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ToposModuleDerivedBaseChangeAffineChartwise.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ToposModuleDerivedBaseChangeChartwise
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartwiseIsomorphismDetection

/-!
# The base change map in the derived category on families of charts

Let `P` be a property of the étale charts of an algebraic space `Y'` such that every chart has a
covering by charts with `P`. The base change map `g^*Rf_* ⟶ Rf'_*(g')^*` is an isomorphism if it is
one over the charts of `Y'` with `P`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] enoughInjectives_modules

attribute [local instance] chartwiseLocalityHasDerivedCategory

attribute [local instance] chartwiseReductionPreservesFiniteLimits
attribute [local instance] chartwiseReductionPreservesFiniteColimits
attribute [local instance] chartwiseLocalityAdditiveModulePullback

/-! ### Detection on a family of charts with enough objects -/

section Detection

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of `𝒪_Y`-modules is an isomorphism if its inverse images on the charts with `P` are.
-/
theorem isIso_of_forall_isIso_etaleModulePullback_chartToSpace_of_hasEnoughObjects
    (Y : AlgebraicSpaces B S hS) {P : ObjectProperty (SmallEtale B S hS Y.obj)}
    (hP : (SmallEtale.topology B S hS Y.obj).HasEnoughObjects P)
    {M N : Modules.{u, u} B S hS Y.obj Y.property} (φ : M ⟶ N)
    (hφ : ∀ V : SmallEtale B S hS Y.obj, P V →
      IsIso ((etaleModulePullback B S hS (chartToSpace B S hS Y V)
        (isEtale_chartToSpace B S hS Y V)).map φ)) :
    IsIso φ := by
  refine DCAG.SheafOfModules.isIso_of_hasEnoughObjects_bijective_val_app φ hP
    fun V hV ↦ ?_
  have hiso : IsIso (φ.val.app (op V)) := by
    rw [← etaleModulePullback_chartToSpace_map_val_app_idEtaleChart B S hS φ V]
    have := hφ V hV
    exact DCAG.SheafOfModules.isIso_val_app_of_isIso_freeModuleUniverse _ _
  exact ConcreteCategory.bijective_of_isIso (φ.val.app (op V))

/-- A morphism of `D⁺(𝒪_Y)` is an isomorphism if its inverse images on the charts with `P` are. -/
theorem isIso_of_forall_isIso_rightDerivedFunctorPlus_chartToSpace_of_hasEnoughObjects
    (Y : AlgebraicSpaces B S hS) {P : ObjectProperty (SmallEtale B S hS Y.obj)}
    (hP : (SmallEtale.topology B S hS Y.obj).HasEnoughObjects P)
    {K L : DerivedCategory.Plus (Modules.{u, u} B S hS Y.obj Y.property)} (φ : K ⟶ L)
    (h : ∀ V : SmallEtale B S hS Y.obj, P V →
      IsIso ((modulePullback B S hS (chartToSpace B S hS Y V)).rightDerivedFunctorPlus.map φ)) :
    IsIso φ := by
  rw [DerivedCategory.Plus.isIso_iff]
  intro n
  refine isIso_of_forall_isIso_etaleModulePullback_chartToSpace_of_hasEnoughObjects B S hS Y hP
    ((DerivedCategory.Plus.homologyFunctor (Modules.{u, u} B S hS Y.obj Y.property) n).map φ)
    fun V hV ↦ ?_
  rw [← NatIso.isIso_map_iff
    (modulePullbackIsoEtaleModulePullback B S hS (chartToSpace B S hS Y V)
      (isEtale_chartToSpace B S hS Y V))]
  exact DCAG.AlgebraicGeometry.ModuleBaseChange.isIso_map_homologyFunctor_map
    (modulePullback B S hS (chartToSpace B S hS Y V)) φ (h V hV) n

end Detection

/-! ### The reduction over a family of charts with enough objects -/

section Chartwise

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X X' Y Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X)
    [PreservesFiniteLimits (modulePullback B S hS g)]
    [PreservesFiniteColimits (modulePullback B S hS g)]

/-- The base change map of a square at `M` is an isomorphism if, over every chart `V` of `Y'` with
`P`, there is a square whose base change map at `(g')^*M` and that of the composed square at `M` are
isomorphisms. -/
theorem isIso_toposModuleDerivedBaseChangeMap_app_of_forall_chart_of_hasEnoughObjects
    (comm : g' ≫ f = f' ≫ g)
    {P : ObjectProperty (SmallEtale B S hS Y'.obj)}
    (hP : (SmallEtale.topology B S hS Y'.obj).HasEnoughObjects P)
    (M : DerivedCategory.Plus (Modules.{u, u} B S hS X.1 X.2))
    (hchart : ∀ V : SmallEtale B S hS Y'.obj, P V →
      ∃ (X'' : AlgebraicSpaces B S hS) (f'' : X'' ⟶ chartSpace B S hS Y' V) (g'' : X'' ⟶ X')
        (comm' : g'' ≫ f' = f'' ≫ chartToSpace B S hS Y' V)
        (_ : PreservesFiniteLimits
          (modulePullback B S hS (chartToSpace B S hS Y' V ≫ g)))
        (_ : PreservesFiniteColimits
          (modulePullback B S hS (chartToSpace B S hS Y' V ≫ g)))
        (_ : PreservesFiniteLimits (modulePullback B S hS g''))
        (_ : PreservesFiniteColimits (modulePullback B S hS g'')),
        IsIso ((toposModuleDerivedBaseChangeMap f (chartToSpace B S hS Y' V ≫ g) f''
            (g'' ≫ g') (pasteBaseComm f g f' g' (chartToSpace B S hS Y' V) f'' g''
              comm comm')).app M) ∧
          IsIso ((toposModuleDerivedBaseChangeMap f' (chartToSpace B S hS Y' V) f'' g''
            comm').app ((modulePullback B S hS g').rightDerivedFunctorPlus.obj M))) :
    IsIso ((toposModuleDerivedBaseChangeMap f g f' g' comm).app M) := by
  refine isIso_of_forall_isIso_rightDerivedFunctorPlus_chartToSpace_of_hasEnoughObjects B S hS Y'
    hP ((toposModuleDerivedBaseChangeMap f g f' g' comm).app M) fun V hV ↦ ?_
  obtain ⟨X'', f'', g'', comm', _, _, _, _, hrect, hsq⟩ := hchart V hV
  exact isIso_rightDerivedFunctorPlus_map_toposModuleDerivedBaseChangeMap_app f f' f'' g g'
    (chartToSpace B S hS Y' V) g'' comm comm' M hrect hsq

end Chartwise

/-! ### Composed squares -/

section Paste

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X X' X'' Y Y' Y'' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (f'' : X'' ⟶ Y'') (g : Y' ⟶ Y) (g' : X' ⟶ X) (h : Y'' ⟶ Y') (g'' : X'' ⟶ X')
    [PreservesFiniteLimits (modulePullback B S hS g)]
    [PreservesFiniteColimits (modulePullback B S hS g)]
    [PreservesFiniteLimits (modulePullback B S hS h)]
    [PreservesFiniteColimits (modulePullback B S hS h)]
    [PreservesFiniteLimits (modulePullback B S hS (h ≫ g))]
    [PreservesFiniteColimits (modulePullback B S hS (h ≫ g))]
    [PreservesFiniteLimits (modulePullback B S hS g'')]
    [PreservesFiniteColimits (modulePullback B S hS g'')]

/-- The base change map of a composed square at `M` is an isomorphism if that of the first square at
`M` and that of the second at `(g')^*M` are. -/
theorem isIso_toposModuleDerivedBaseChangeMap_app_paste (comm : g' ≫ f = f' ≫ g)
    (comm' : g'' ≫ f' = f'' ≫ h)
    (M : DerivedCategory.Plus (Modules.{u, u} B S hS X.1 X.2))
    (hsquare : IsIso ((toposModuleDerivedBaseChangeMap f g f' g' comm).app M))
    (hright : IsIso ((toposModuleDerivedBaseChangeMap f' h f'' g'' comm').app
      ((modulePullback B S hS g').rightDerivedFunctorPlus.obj M))) :
    IsIso ((toposModuleDerivedBaseChangeMap f (h ≫ g) f'' (g'' ≫ g')
      (pasteBaseComm f g f' g' h f'' g'' comm comm')).app M) := by
  rw [toposModuleDerivedBaseChangeMap_horizontal f f' f'' g g' h g'' comm comm' M]
  have := hsquare
  have := hright
  have : IsIso ((modulePullback B S hS h).rightDerivedFunctorPlus.map
      ((toposModuleDerivedBaseChangeMap f g f' g' comm).app M)) := Functor.map_isIso _ _
  infer_instance

end Paste

end AlgebraicGeometry.Space
