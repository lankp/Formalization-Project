/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleModulePullbackUnitSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RestrictExtensionByZero

/-!
# The unit of étale restriction on sections

Let `j : V ⟶ X` be an étale morphism of algebraic spaces over `S` and let `F` be an `𝒪_X`-module.
The unit `F ⟶ j_*(F|_V)` is injective on the sections over a chart of `X` that comes from a chart of
`V`. So a section of `F` that the unit kills is zero on every chart of `X` that factors through `V`.

## Main results

* `AlgebraicGeometry.Space.injective_etaleModulePullbackAdjunction_unit_val_app`: the injectivity.
* `AlgebraicGeometry.Space.restrict_eq_zero_of_etaleModulePullbackAdjunction_unit_eq_zero`: the
  restrictions of a section that the unit kills.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LV](https://stacks.math.columbia.edu/tag/03LV)
* [Stacks Project, Tag 0859](https://stacks.math.columbia.edu/tag/0859)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Sections of a morphism of modules -/

section Sections

variable {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hY : IsAlgebraicSpace B S hS Y}

/-- Equal morphisms of modules on an algebraic space agree on sections. -/
theorem modulesHom_val_app_congr {M N : Modules.{u, u} B S hS Y hY} {f g : M ⟶ N} (h : f = g)
    (W : (SmallEtale B S hS Y)ᵒᵖ) (x : M.val.obj W) :
    f.val.app W x = g.val.app W x := by rw [h]

/-- The value of a composite of morphisms of modules on a section. -/
theorem modulesHom_comp_val_app_apply {M N P : Modules.{u, u} B S hS Y hY} (f : M ⟶ N)
    (g : N ⟶ P) (W : (SmallEtale B S hS Y)ᵒᵖ) (x : M.val.obj W) :
    (f ≫ g).val.app W x = g.val.app W (f.val.app W x) := rfl

/-- The value of the identity of a module on a section. -/
theorem modulesHom_id_val_app_apply {M : Modules.{u, u} B S hS Y hY}
    (W : (SmallEtale B S hS Y)ᵒᵖ) (x : M.val.obj W) :
    (𝟙 M : M ⟶ M).val.app W x = x := rfl

/-- A morphism of modules kills the restrictions of a section it kills. -/
theorem val_app_map_eq_zero {M N : Modules.{u, u} B S hS Y hY} (φ : M ⟶ N)
    {W W' : (SmallEtale B S hS Y)ᵒᵖ} (m : W ⟶ W') (s : M.val.obj W)
    (hs : φ.val.app W s = 0) : φ.val.app W' (M.val.map m s) = 0 :=
  (PresheafOfModules.naturality_apply φ.val m s).trans
    ((congrArg (fun y ↦ N.val.map m y) hs).trans (map_zero _))

end Sections

/-! ### The unit of an arbitrary adjunction, on sections -/

section Adjunction

variable {Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hY : IsAlgebraicSpace B S hS Y}
    {hZ : IsAlgebraicSpace B S hS Z}
    {L : Modules.{u, u} B S hS Y hY ⥤ Modules.{u, u} B S hS Z hZ}
    {R : Modules.{u, u} B S hS Z hZ ⥤ Modules.{u, u} B S hS Y hY}

/-- For an adjunction `L ⊣ R` of functors between modules on algebraic spaces the morphism `L(η_F)`
is injective on sections. -/
theorem injective_map_unit_val_app (adj : L ⊣ R) (F : Modules.{u, u} B S hS Y hY)
    (U : (SmallEtale B S hS Z)ᵒᵖ) :
    Function.Injective ((L.map (adj.unit.app F)).val.app U) := by
  have key : ∀ x, (adj.counit.app (L.obj F)).val.app U
      ((L.map (adj.unit.app F)).val.app U x) = x := fun x ↦
    (modulesHom_comp_val_app_apply (L.map (adj.unit.app F))
        (adj.counit.app (L.obj F)) U x).symm.trans
      ((modulesHom_val_app_congr (adj.left_triangle_components F) U x).trans
        (modulesHom_id_val_app_apply U x))
  exact fun a b hab ↦ (key a).symm.trans ((congrArg _ hab).trans (key b))

/-- If the unit of an adjunction kills a section of `F` over `W` and is injective over `W'`, then
the restriction of the section along a morphism `W' ⟶ W` is zero. -/
theorem eq_zero_of_unit_val_app_eq_zero_of_injective (adj : L ⊣ R)
    (F : Modules.{u, u} B S hS Y hY) {W' : (SmallEtale B S hS Y)ᵒᵖ}
    (hinj : Function.Injective ((adj.unit.app F).val.app W'))
    {W : (SmallEtale B S hS Y)ᵒᵖ} (m : W ⟶ W') (s : F.val.obj W)
    (hs : (adj.unit.app F).val.app W s = 0) :
    F.val.map m s = (0 : F.val.obj W') :=
  hinj ((val_app_map_eq_zero (adj.unit.app F) m s hs).trans (map_zero _).symm)

end Adjunction

/-! ### The unit of étale restriction -/

section Etale

variable {V X : AlgebraicSpaces B S hS}

/-- Let `j : V ⟶ X` be étale and let `F` be an `𝒪_X`-module. The unit `F ⟶ j_*(F|_V)` is injective
on the sections over a chart of `V`, as a chart of `X`. -/
theorem injective_etaleModulePullbackAdjunction_unit_val_app (j : V ⟶ X)
    (hj : IsEtale B S hS j.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    (U : SmallEtale B S hS V.1) :
    Function.Injective
      (((etaleModulePullbackAdjunction B S hS j hj).unit.app F).val.app
        (op ((smallEtalePostcomp B S hS j hj).obj U))) :=
  injective_map_unit_val_app (etaleModulePullbackAdjunction B S hS j hj) F (op U)

/-- Let `j : V ⟶ X` be étale and let `s` be a section of `F` over a chart `W` of `X` that the unit
`F ⟶ j_*(F|_V)` kills. Then the restriction of `s` along every morphism to `W` from a chart of `V`
is zero. -/
theorem restrict_eq_zero_of_etaleModulePullbackAdjunction_unit_eq_zero (j : V ⟶ X)
    (hj : IsEtale B S hS j.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    (W : SmallEtale B S hS X.1) (s : F.val.obj (op W))
    (hs : ((etaleModulePullbackAdjunction B S hS j hj).unit.app F).val.app (op W) s = 0)
    (U : SmallEtale B S hS V.1) (m : (smallEtalePostcomp B S hS j hj).obj U ⟶ W) :
    F.val.map m.op s = 0 :=
  eq_zero_of_unit_val_app_eq_zero_of_injective (etaleModulePullbackAdjunction B S hS j hj) F
    (injective_etaleModulePullbackAdjunction_unit_val_app j hj F U) m.op s hs

end Etale

end AlgebraicGeometry.Space

end
