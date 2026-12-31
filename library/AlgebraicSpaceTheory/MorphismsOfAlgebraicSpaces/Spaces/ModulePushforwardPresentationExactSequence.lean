/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePushforwardPresentationExactSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PushforwardForkSheafCanonical
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartUnitArrowSheafTransfer
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardPresentationArrows
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardCompIsoSheafTransfer
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ModulePresentationForkTransports
public import Preliminaries.ModulesOnSites.Sheaf.ModuleSheafForkReflection
public import Preliminaries.Tags.StacksAttribute
public meta import Preliminaries.HomologicalAlgebra.HEqCongr

/-!
# The exact sequence of an étale presentation for modules

Let `f : X ⟶ Y` be a morphism of algebraic spaces, `U` a surjective étale chart of `X` and `R = U
×_X U`. Let `a : U ⟶ Y` and `b : R ⟶ Y` be the composites with `f`. For an `𝒪_X`-module `F` the
sequence `0 ⟶ f_*F ⟶ a_*(F|_U) ⟶ b_*(F|_R)` is exact. The last arrow is the difference of the
restrictions along the two projections (Stacks 03M8).

## References

* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03H7](https://stacks.math.columbia.edu/tag/03H7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe v₁ v₂ u₁ u₂ u

/-! ### Congruence for heterogeneous equality -/

section HEq

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

private theorem heq_comp {X Y Z X' Y' Z' : C} (a : X ⟶ Y) (b : Y ⟶ Z) (a' : X' ⟶ Y')
    (b' : Y' ⟶ Z') (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (ha : HEq a a') (hb : HEq b b') :
    HEq (a ≫ b) (a' ≫ b') := by
  subst hX hY hZ
  cases ha; cases hb; rfl

private theorem heq_map (G : C ⥤ D) {X Y X' Y' : C} (m : X ⟶ Y) (m' : X' ⟶ Y') (hX : X = X')
    (hY : Y = Y') (h : HEq m m') : HEq (G.map m) (G.map m') := by
  subst hX hY
  cases h; rfl

private theorem heq_app {F G F' G' : C ⥤ D} (η : F ⟶ G) (η' : F' ⟶ G') (X X' : C)
    (hF : F = F') (hG : G = G') (hη : HEq η η') (hX : X = X') : HEq (η.app X) (η'.app X') := by
  subst hF hG hX; cases hη; rfl

private theorem heq_app_id {G G' : C ⥤ C} (η : 𝟭 C ⟶ G) (η' : 𝟭 C ⟶ G') (X X' : C)
    (hG : G = G') (hη : HEq η η') (hX : X = X') :
    @HEq (X ⟶ G.obj X) (η.app X) (X' ⟶ G'.obj X') (η'.app X') := by
  subst hG hX; cases hη; rfl

private theorem map_eq_comp_of_eq (G : C ⥤ D) {X Y Z : C} {k : X ⟶ Z} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hk : k = f ≫ g) : G.map k = G.map f ≫ G.map g := by
  rw [hk, G.map_comp]

/-- A fork is a limit if a fork with equal objects and heterogeneously equal arrows is. -/
private noncomputable def isLimitForkOfHEq {A M N A' M' N' : C} {ι : A ⟶ M} {φ ψ : M ⟶ N}
    {ι' : A' ⟶ M'} {φ' ψ' : M' ⟶ N'} (w : ι ≫ φ = ι ≫ ψ) (w' : ι' ≫ φ' = ι' ≫ ψ')
    (hA : A = A') (hM : M = M') (hN : N = N') (hι : HEq ι ι') (hφ : HEq φ φ') (hψ : HEq ψ ψ')
    (h : IsLimit (Fork.ofι ι' w')) : IsLimit (Fork.ofι ι w) := by
  subst hA hM hN
  obtain rfl := eq_of_heq hι
  obtain rfl := eq_of_heq hφ
  obtain rfl := eq_of_heq hψ
  exact h

end HEq

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y U R : AlgebraicSpaces B S hS}

/-! ### The objects -/

private theorem moduleSheaf_restriction_unit_obj {τ : U ⟶ X} (hτ : IsEtale B S hS τ.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj
        ((modulePushforward B S hS τ).obj ((etaleModulePullback.{u, u} B S hS τ hτ).obj F)) =
      (smallEtaleSetRestriction B S hS τ hτ ⋙ smallEtaleDirectImage B S hS τ).obj
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F) :=
  (moduleSheaf_modulePushforward_etaleModulePullback B S hS τ τ hτ F).trans
    (Functor.comp_obj _ _ _).symm

/-! ### The underlying maps of sheaves of sets -/

/-- The direct image along `f` of the unit `F ⟶ τ_*(F|_U)` is that of the underlying sheaves of
sets. -/
private theorem heq_moduleSheaf_unit (f : X ⟶ Y) {τ : U ⟶ X} (hτ : IsEtale B S hS τ.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    HEq ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).map
        ((modulePushforward B S hS f).map ((etaleModulePullbackAdjunction B S hS τ hτ).unit.app F)))
      ((smallEtaleDirectImage B S hS f).map
        ((smallEtaleSetRestrictionAdjunction B S hS τ hτ).unit.app
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F))) :=
  (heq_of_eq (moduleSheafFunctor_map_modulePushforward_map_unit_app B S hS f hτ F)).trans
    (heq_map (smallEtaleDirectImage B S hS f) _ _ (Functor.id_obj _).symm
      (moduleSheaf_restriction_unit_obj B S hS hτ F) HEq.rfl)

/-- The isomorphism `f_*τ_*(F|_U) ≅ (τ ≫ f)_*(F|_U)` is that of the underlying sheaves of sets. -/
private theorem heq_moduleSheaf_compIso_hom (f : X ⟶ Y) {τ : U ⟶ X} (hτ : IsEtale B S hS τ.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    HEq ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).map
        ((modulePushforwardCompIso B S hS τ f).hom.app
          ((etaleModulePullback.{u, u} B S hS τ hτ).obj F)))
      ((smallEtaleDirectImageCompIso B S hS τ f).hom.app
        ((smallEtaleSetRestriction B S hS τ hτ).obj
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F))) :=
  (heq_of_eq (moduleSheafFunctor_map_modulePushforwardCompIso_hom_app B S hS τ f
      ((etaleModulePullback.{u, u} B S hS τ hτ).obj F))).trans
    (heq_app _ _ _ _ rfl rfl HEq.rfl rfl)

/-- The inverse of `f_*τ_*(F|_U) ≅ (τ ≫ f)_*(F|_U)` is that of the underlying sheaves of sets. -/
private theorem heq_moduleSheaf_compIso_inv (f : X ⟶ Y) {τ : U ⟶ X} (hτ : IsEtale B S hS τ.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    HEq ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).map
        ((modulePushforwardCompIso B S hS τ f).inv.app
          ((etaleModulePullback.{u, u} B S hS τ hτ).obj F)))
      ((smallEtaleDirectImageCompIso B S hS τ f).inv.app
        ((smallEtaleSetRestriction B S hS τ hτ).obj
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F))) :=
  (heq_of_eq (moduleSheafFunctor_map_modulePushforwardCompIso_inv_app B S hS τ f
      ((etaleModulePullback.{u, u} B S hS τ hτ).obj F))).trans
    (heq_app _ _ _ _ rfl rfl HEq.rfl rfl)

/-! ### The arrows -/

/-- The arrow `f_*F ⟶ a_*(F|_U)` of modules is that of the underlying sheaves of sets. -/
theorem heq_moduleSheafFunctor_map_moduleChartDirectImageUnitArrow (f : X ⟶ Y) {τ : U ⟶ X}
    (hτ : IsEtale B S hS τ.hom) (F : Modules.{u, u} B S hS X.1 X.2) :
    HEq ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).map
        (moduleChartDirectImageUnitArrow B S hS f hτ F))
      (chartDirectImageUnitArrow B S hS f hτ
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)) := by
  refine (heq_of_eq (map_eq_comp_of_eq (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)) _ _
      (moduleChartDirectImageUnitArrow.eq_1 B S hS f hτ F))).trans
    (HEq.trans (heq_comp _ _ _ _ ?o1 ?o2 ?o3 ?ha ?hb)
      (heq_of_eq (chartDirectImageUnitArrow.eq_1 B S hS f hτ _).symm))
  case o1 => exact moduleSheaf_modulePushforward B S hS f F
  case o2 =>
    exact (moduleSheaf_modulePushforward B S hS f _).trans
      (congrArg (smallEtaleDirectImage B S hS f).obj
        ((congrArg (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj
          (Functor.comp_obj _ _ _)).trans (moduleSheaf_restriction_unit_obj B S hS hτ F)))
  case o3 => exact moduleSheaf_modulePushforward_etaleModulePullback B S hS (τ ≫ f) τ hτ F
  case ha =>
    refine HEq.trans ?_ (heq_moduleSheaf_unit B S hS f hτ F)
    refine heq_map _ _ _ ?_ rfl ?_
    · exact congrArg (modulePushforward B S hS f).obj (Functor.id_obj F).symm
    · exact heq_map _ _ _ (Functor.id_obj F).symm rfl HEq.rfl
  case hb =>
    refine HEq.trans ?_ (heq_moduleSheaf_compIso_hom B S hS f hτ F)
    refine heq_map _ _ _ ?_ rfl ?_
    · exact (congrArg (modulePushforward B S hS f).obj (Functor.comp_obj _ _ _)).trans
        (Functor.comp_obj _ _ _).symm
    · exact heq_app _ _ _ _ rfl rfl HEq.rfl rfl

/-- The arrow `τ_*(F|_U) ⟶ ρ_*(F|_R)` of modules is that of the underlying sheaves of sets. -/
theorem heq_moduleSheafFunctor_map_moduleRestrictionUnitArrow {τ : U ⟶ X}
    (hτ : IsEtale B S hS τ.hom) {h : R ⟶ U} (hh : IsEtale B S hS h.hom) {ρ : R ⟶ X}
    (hρ : IsEtale B S hS ρ.hom) (hfac : h ≫ τ = ρ) (F : Modules.{u, u} B S hS X.1 X.2) :
    HEq ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).map
        (moduleRestrictionUnitArrow B S hS hτ hh hρ hfac F))
      (restrictionUnitArrow B S hS hτ hh hρ hfac
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)) := by
  subst hfac
  refine (heq_of_eq (map_eq_comp_of_eq (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)) _ _
      (moduleRestrictionUnitArrow.eq_1 B S hS hτ hh hρ rfl F))).trans
    (HEq.trans (heq_comp _ _ _ _ ?o1 ?o2 ?o3 ?ha ?hb)
      (heq_of_eq (restrictionUnitArrow.eq_1 B S hS hτ hh hρ rfl _).symm))
  case o1 => exact moduleSheaf_modulePushforward_etaleModulePullback B S hS τ τ hτ F
  case o2 =>
    exact (moduleSheaf_modulePushforward B S hS τ _).trans
      (congrArg (smallEtaleDirectImage B S hS τ).obj
        ((congrArg (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS U)).obj
          (Functor.comp_obj _ _ _)).trans
          ((moduleSheaf_restriction_unit_obj B S hS hh _).trans
            (congrArg (smallEtaleSetRestriction B S hS h hh ⋙ smallEtaleDirectImage B S hS h).obj
              (moduleSheaf_etaleModulePullback B S hS τ hτ F)))))
  case o3 => exact moduleSheaf_modulePushforward_etaleModulePullback B S hS (h ≫ τ) (h ≫ τ) hρ F
  case ha =>
    refine HEq.trans ?_ ((heq_moduleSheaf_unit B S hS τ hh
      ((etaleModulePullback.{u, u} B S hS τ hτ).obj F)).trans ?_)
    · heq_congr
    · heq_congr
  case hb =>
    refine HEq.trans ?_ ((heq_moduleSheaf_compIso_hom B S hS τ hh
      ((etaleModulePullback.{u, u} B S hS τ hτ).obj F)).trans ?_)
    · heq_congr
    · exact heq_app _ _ _ _ rfl rfl HEq.rfl
        ((congrArg (smallEtaleSetRestriction B S hS h hh).obj
          (moduleSheaf_etaleModulePullback B S hS τ hτ F)).trans
          (smallEtaleSetRestriction_comp_obj B S hS h τ hh hτ hρ _))

/-- The underlying sheaf of sets of `f_*τ_*(F|_U)` is that of `F|_U`, pushed forward twice. -/
private theorem moduleSheaf_modulePushforward_comp_etaleModulePullback (f : X ⟶ Y) {τ : U ⟶ X}
    (hτ : IsEtale B S hS τ.hom) (F : Modules.{u, u} B S hS X.1 X.2) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).obj
        ((modulePushforward B S hS τ ⋙ modulePushforward B S hS f).obj
          ((etaleModulePullback.{u, u} B S hS τ hτ).obj F)) =
      (smallEtaleDirectImage B S hS τ ⋙ smallEtaleDirectImage B S hS f).obj
        ((smallEtaleSetRestriction B S hS τ hτ).obj
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)) :=
  (congrArg (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).obj
    (Functor.comp_obj _ _ _)).trans ((moduleSheaf_modulePushforward B S hS f _).trans
      ((congrArg (smallEtaleDirectImage B S hS f).obj
        (moduleSheaf_modulePushforward_etaleModulePullback B S hS τ τ hτ F)).trans
        (Functor.comp_obj _ _ _).symm))

/-- The arrow `a_*(F|_U) ⟶ b_*(F|_R)` of modules is that of the underlying sheaves of sets. -/
theorem heq_moduleSheafFunctor_map_moduleChartDirectImageParallelArrow (f : X ⟶ Y) {τ : U ⟶ X}
    (hτ : IsEtale B S hS τ.hom) {h : R ⟶ U} (hh : IsEtale B S hS h.hom) {ρ : R ⟶ X}
    (hρ : IsEtale B S hS ρ.hom) (hfac : h ≫ τ = ρ) (F : Modules.{u, u} B S hS X.1 X.2) :
    HEq ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).map
        (moduleChartDirectImageParallelArrow B S hS f hτ hh hρ hfac F))
      (chartDirectImageParallelArrow B S hS f hτ hh hρ hfac
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)) := by
  have o2 := moduleSheaf_modulePushforward_comp_etaleModulePullback B S hS f hτ F
  refine (heq_of_eq (map_eq_comp_of_eq (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)) _ _
      (moduleChartDirectImageParallelArrow.eq_1 B S hS f hτ hh hρ hfac F))).trans
    (HEq.trans (heq_comp _ _ _ _ ?o1 o2 ?o3 ?hinv ?hrest)
      (heq_of_eq (chartDirectImageParallelArrow.eq_1 B S hS f hτ hh hρ hfac _).symm))
  case o1 => exact moduleSheaf_modulePushforward_etaleModulePullback B S hS (τ ≫ f) τ hτ F
  case o3 => exact moduleSheaf_modulePushforward_etaleModulePullback B S hS (ρ ≫ f) ρ hρ F
  case hinv =>
    refine HEq.trans ?_ ((heq_moduleSheaf_compIso_inv B S hS f hτ F).trans ?_) <;> heq_congr
  case hrest =>
    heq_split_map_comp
    refine (heq_comp _ _ _ _ o2 ?p2
        (moduleSheaf_modulePushforward_etaleModulePullback B S hS (ρ ≫ f) ρ hρ F) ?hm ?hhom)
    case p2 =>
      exact (moduleSheaf_modulePushforward B S hS f _).trans
        (congrArg (smallEtaleDirectImage B S hS f).obj
          (moduleSheaf_modulePushforward_etaleModulePullback B S hS ρ ρ hρ F))
    case hm =>
      refine HEq.trans ?_ ((heq_of_eq (moduleSheafFunctor_map_modulePushforward_map B S hS f
        (moduleRestrictionUnitArrow B S hS hτ hh hρ hfac F))).trans
        ((heq_map (smallEtaleDirectImage B S hS f) _
          (restrictionUnitArrow B S hS hτ hh hρ hfac
            ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F))
          (moduleSheaf_modulePushforward_etaleModulePullback B S hS τ τ hτ F)
          (moduleSheaf_modulePushforward_etaleModulePullback B S hS ρ ρ hρ F)
          (heq_moduleSheafFunctor_map_moduleRestrictionUnitArrow B S hS hτ hh hρ hfac F)).trans
            ?_)) <;> heq_congr
    case hhom =>
      refine HEq.trans ?_ ((heq_moduleSheaf_compIso_hom B S hS f hρ F).trans ?_) <;> heq_congr

/-! ### The exact sequence -/

section Sequence

variable (f : X ⟶ Y) {U R : SmallEtale B S hS X.1}

/-- The arrow `a_*(F|_U) ⟶ b_*(F|_R)` of a morphism of charts `R ⟶ U` is that of the underlying
sheaves of sets. -/
private theorem heq_parallel_chart (t : R ⟶ U) (F : Modules.{u, u} B S hS X.1 X.2) :
    HEq ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).map
        (moduleChartDirectImageParallelArrow B S hS f ((comparisonFunctor B S hS X).obj U).2
          (isEtale_chartMap B S hS X t) ((comparisonFunctor B S hS X).obj R).2
          (Over.w ((comparisonFunctor B S hS X).map t).hom) F))
      (chartDirectImageParallelArrow B S hS f ((comparisonFunctor B S hS X).obj U).2
        (isEtale_chartMap B S hS X t) ((comparisonFunctor B S hS X).obj R).2
        (Over.w ((comparisonFunctor B S hS X).map t).hom)
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)) :=
  heq_moduleSheafFunctor_map_moduleChartDirectImageParallelArrow B S hS f
    ((comparisonFunctor B S hS X).obj U).2 (isEtale_chartMap B S hS X t)
    ((comparisonFunctor B S hS X).obj R).2
    (Over.w ((comparisonFunctor B S hS X).map t).hom) F

/-- The composite `f_*F ⟶ a_*(F|_U) ⟶ b_*(F|_R)` is that of the underlying sheaves of sets. -/
private theorem heq_moduleSheafFunctor_map_comp (t : R ⟶ U) (F : Modules.{u, u} B S hS X.1 X.2) :
    HEq ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).map
        (moduleChartDirectImageUnitArrow B S hS f ((comparisonFunctor B S hS X).obj U).2 F ≫
          moduleChartDirectImageParallelArrow B S hS f ((comparisonFunctor B S hS X).obj U).2
            (isEtale_chartMap B S hS X t) ((comparisonFunctor B S hS X).obj R).2
            (Over.w ((comparisonFunctor B S hS X).map t).hom) F))
      (chartDirectImageUnitArrow B S hS f ((comparisonFunctor B S hS X).obj U).2
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F) ≫
        chartDirectImageParallelArrow B S hS f ((comparisonFunctor B S hS X).obj U).2
          (isEtale_chartMap B S hS X t) ((comparisonFunctor B S hS X).obj R).2
          (Over.w ((comparisonFunctor B S hS X).map t).hom)
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)) := by
  heq_split_map_comp
  refine HEq.trans ?_ ((heq_comp _ _ _ _ (moduleSheaf_modulePushforward B S hS f F)
    (moduleSheaf_modulePushforward_etaleModulePullback B S hS _ _ _ F)
    (moduleSheaf_modulePushforward_etaleModulePullback B S hS _ _ _ F)
    (heq_moduleSheafFunctor_map_moduleChartDirectImageUnitArrow B S hS f
      ((comparisonFunctor B S hS X).obj U).2 F)
    (heq_parallel_chart B S hS f t F)).trans ?_)
  · heq_congr
  · heq_congr

/-- The composites of `f_*F ⟶ a_*(F|_U)` with the arrows of two morphisms of charts `R ⇉ U` agree.
-/
theorem moduleChartDirectImage_fork_condition (t s : R ⟶ U) (F : Modules.{u, u} B S hS X.1 X.2) :
    moduleChartDirectImageUnitArrow B S hS f ((comparisonFunctor B S hS X).obj U).2 F ≫
        moduleChartDirectImageParallelArrow B S hS f ((comparisonFunctor B S hS X).obj U).2
          (isEtale_chartMap B S hS X t) ((comparisonFunctor B S hS X).obj R).2
          (Over.w ((comparisonFunctor B S hS X).map t).hom) F =
      moduleChartDirectImageUnitArrow B S hS f ((comparisonFunctor B S hS X).obj U).2 F ≫
        moduleChartDirectImageParallelArrow B S hS f ((comparisonFunctor B S hS X).obj U).2
          (isEtale_chartMap B S hS X s) ((comparisonFunctor B S hS X).obj R).2
          (Over.w ((comparisonFunctor B S hS X).map s).hom) F :=
  by
  apply DCAG.Sheaves.RingedToposModules.hom_ext_moduleSheafFunctor
    (R := structureRingSheaf B S hS Y)
  have h1 := heq_moduleSheafFunctor_map_comp B S hS f t F
  have h2 := heq_moduleSheafFunctor_map_comp B S hS f s F
  have h3 := fork_condition_chartDirectImageCanonical B S hS f
    ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F) t s
  refine eq_of_heq (HEq.trans ?_ (h1.trans (HEq.trans ?_ ((heq_of_eq h3).trans
    (HEq.trans ?_ (h2.symm.trans ?_))))))
  all_goals heq_congr

/-- The composite of `f_*F ⟶ a_*(F|_U)` with the difference of the arrows of two morphisms of charts
`R ⇉ U` is zero. -/
theorem moduleChartDirectImage_comp_sub_eq_zero (t s : R ⟶ U)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    moduleChartDirectImageUnitArrow B S hS f ((comparisonFunctor B S hS X).obj U).2 F ≫
        (moduleChartDirectImageParallelArrow B S hS f ((comparisonFunctor B S hS X).obj U).2
            (isEtale_chartMap B S hS X t) ((comparisonFunctor B S hS X).obj R).2
            (Over.w ((comparisonFunctor B S hS X).map t).hom) F -
          moduleChartDirectImageParallelArrow B S hS f ((comparisonFunctor B S hS X).obj U).2
            (isEtale_chartMap B S hS X s) ((comparisonFunctor B S hS X).obj R).2
            (Over.w ((comparisonFunctor B S hS X).map s).hom) F) = 0 :=
  (Preadditive.comp_sub _ _ _).trans
    (sub_eq_zero.mpr (moduleChartDirectImage_fork_condition B S hS f t s F))

/-- Let `U` be a surjective étale chart of `X` and `R = U ×_X U`. For an `𝒪_X`-module `F`, the arrow
`f_*F ⟶ a_*(F|_U)` is the equalizer of `a_*(F|_U) ⇉ b_*(F|_R)`. -/
theorem nonempty_isLimitForkModuleChartDirectImage (hU : IsSurjective B S hS U.1.hom)
    {t s : R ⟶ U}
    (hR : IsPullback ((comparisonFunctor B S hS X).map t) ((comparisonFunctor B S hS X).map s)
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U))
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U)))
    (F : Modules.{u, u} B S hS X.1 X.2) :
    Nonempty (IsLimit (Fork.ofι
      (moduleChartDirectImageUnitArrow B S hS f ((comparisonFunctor B S hS X).obj U).2 F)
      (moduleChartDirectImage_fork_condition B S hS f t s F))) := by
  refine ⟨DCAG.Sheaves.RingedToposModules.isLimitForkOfIsLimitForkModuleSheaf
    (R := structureRingSheaf B S hS Y) (moduleChartDirectImage_fork_condition B S hS f t s F) ?_⟩
  refine isLimitForkOfHEq _ (fork_condition_chartDirectImageCanonical B S hS f
      ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F) t s) ?hA ?hM ?hN ?hι ?hφ ?hψ
    (isLimitForkSheafChartDirectImageCanonical B S hS f
      ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F) hU hR)
  case hA => exact moduleSheaf_modulePushforward B S hS f F
  case hM => exact moduleSheaf_modulePushforward_etaleModulePullback B S hS _ _ _ F
  case hN => exact moduleSheaf_modulePushforward_etaleModulePullback B S hS _ _ _ F
  case hι =>
    exact heq_moduleSheafFunctor_map_moduleChartDirectImageUnitArrow B S hS f
      ((comparisonFunctor B S hS X).obj U).2 F
  case hφ => exact heq_parallel_chart B S hS f t F
  case hψ => exact heq_parallel_chart B S hS f s F

/-- Let `U` be a surjective étale chart of `X` and `R = U ×_X U`. For an `𝒪_X`-module `F` the
sequence `0 ⟶ f_*F ⟶ a_*(F|_U) ⟶ b_*(F|_R)` of `𝒪_Y`-modules is exact. -/
@[stacks 03M8]
theorem exact_moduleChartDirectImage (hU : IsSurjective B S hS U.1.hom) {t s : R ⟶ U}
    (hR : IsPullback ((comparisonFunctor B S hS X).map t) ((comparisonFunctor B S hS X).map s)
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U))
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U)))
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (ShortComplex.mk
        (moduleChartDirectImageUnitArrow B S hS f ((comparisonFunctor B S hS X).obj U).2 F)
        (moduleChartDirectImageParallelArrow B S hS f ((comparisonFunctor B S hS X).obj U).2
            (isEtale_chartMap B S hS X t) ((comparisonFunctor B S hS X).obj R).2
            (Over.w ((comparisonFunctor B S hS X).map t).hom) F -
          moduleChartDirectImageParallelArrow B S hS f ((comparisonFunctor B S hS X).obj U).2
            (isEtale_chartMap B S hS X s) ((comparisonFunctor B S hS X).obj R).2
            (Over.w ((comparisonFunctor B S hS X).map s).hom) F)
        (moduleChartDirectImage_comp_sub_eq_zero B S hS f t s F)).Exact ∧
      Mono (moduleChartDirectImageUnitArrow B S hS f ((comparisonFunctor B S hS X).obj U).2 F) :=
  ShortComplex.exact_and_mono_of_isLimit_fork _ _ _ _
    (nonempty_isLimitForkModuleChartDirectImage B S hS f hU hR F)

end Sequence

end AlgebraicGeometry.Space

end
