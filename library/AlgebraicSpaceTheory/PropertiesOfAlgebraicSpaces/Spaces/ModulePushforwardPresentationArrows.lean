/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePushforwardPresentationArrows.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondenceComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackAssoc
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RestrictExtensionByZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageIsoComp

/-!
# The arrows of the sequence `0 → f_*F → a_*(F|_U) → b_*(F|_R)`

Let `f : X ⟶ Y` be a morphism of algebraic spaces, `τ : U ⟶ X` a surjective étale morphism with
`R = U ×_X U`, and let `a : U ⟶ Y` and `b : R ⟶ Y` be the composites. This file defines the arrows
of the sequence `0 → f_*F → a_*(F|_U) → b_*(F|_R)`, for sheaves of sets and for modules, and proves
for sheaves of sets that the two arrows `a_*(F|_U) ⇉ b_*(F|_R)` agree on `f_*F`. The sequence is
exact for modules (`AlgebraicGeometry.Space.exact_moduleChartDirectImage`).

## Main definitions

* `AlgebraicGeometry.Space.chartDirectImageUnitArrow`,
  `AlgebraicGeometry.Space.chartDirectImageParallelArrow`: the arrows for sheaves of sets.
* `AlgebraicGeometry.Space.moduleChartDirectImageUnitArrow`,
  `AlgebraicGeometry.Space.moduleChartDirectImageParallelArrow`: the arrows for modules.

## Main results

* `AlgebraicGeometry.Space.chartDirectImageUnitArrow_comp_parallelArrow_eq`: the parallel arrows
  agree on `f_*F`.

## References

* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Restriction along a composite -/

section Composite

variable {U V W : AlgebraicSpaces B S hS}

/-- Restriction of sheaves of sets along a composite of étale morphisms is the composite of the
restrictions. -/
theorem smallEtaleSetRestriction_comp_obj (h : U ⟶ V) (g : V ⟶ W) (hh : IsEtale B S hS h.hom)
    (hg : IsEtale B S hS g.hom) (hhg : IsEtale B S hS (h ≫ g).hom)
    (P : Sheaf (SmallEtale.topology B S hS W.1) (Type u)) :
    (smallEtaleSetRestriction B S hS h hh).obj ((smallEtaleSetRestriction B S hS g hg).obj P) =
      (smallEtaleSetRestriction B S hS (h ≫ g) hhg).obj P := rfl

/-- The isomorphism `h_* ⋙ g_* ≅ (h ≫ g)_*` for sheaves of sets on the small étale sites (Stacks
03G2, part (3)). -/
noncomputable abbrev smallEtaleDirectImageCompIso (h : U ⟶ V) (g : V ⟶ W) :
    smallEtaleDirectImage B S hS h ⋙ smallEtaleDirectImage B S hS g ≅
      smallEtaleDirectImage B S hS (h ≫ g) :=
  smallToposMorphismTypeUComp B S hS h g

end Composite

/-! ### The underlying sheaves of sets of the terms of the sequence -/

section ModuleSheaf

variable {U V : AlgebraicSpaces B S hS}

/-- The isomorphism `h_* ⋙ g_* ≅ (h ≫ g)_*` on the small étale sites is the restriction of the one
on the sites of all étale algebraic spaces. -/
theorem smallEtaleDirectImageCompIso_hom_app {U V W : AlgebraicSpaces B S hS} (h : U ⟶ V)
    (g : V ⟶ W) (P : Sheaf (SmallEtale.topology B S hS U.1) (Type u)) :
    (smallEtaleDirectImageCompIso B S hS h g).hom.app P =
      (smallEtaleComparisonRestriction B S hS W).map
        ((spacesSetBaseChange B S hS g).map
            ((smallEtaleComparisonRestriction B S hS V).asEquivalence.unitIso.inv.app
              ((spacesSetBaseChange B S hS h).obj
                ((smallEtaleComparisonRestriction B S hS U).asEquivalence.inverse.obj P))) ≫
          (spacesBaseChangePushforwardCompTypeU B S hS h g).hom.app
            ((smallEtaleComparisonRestriction B S hS U).asEquivalence.inverse.obj P)) :=
  ((smallEtaleComparisonRestriction B S hS W).map_comp _ _).symm

/-- The sheaf of sets underlying the restriction `F|_U` of a module is the restriction of the sheaf
of sets underlying `F`. -/
theorem moduleSheaf_etaleModulePullback (h : U ⟶ V) (hh : IsEtale B S hS h.hom)
    (M : Modules.{u, u} B S hS V.1 V.2) :
    Sheaf.moduleSheaf.{u, u, u + 1} (structureRingSheaf B S hS U)
        ((etaleModulePullback.{u, u} B S hS h hh).obj M) =
      (smallEtaleSetRestriction B S hS h hh).obj
        (Sheaf.moduleSheaf.{u, u, u + 1} (structureRingSheaf B S hS V) M) := rfl

end ModuleSheaf

section MiddleTerm

variable {X Y U : AlgebraicSpaces B S hS}

/-- The sheaf of sets underlying `a_*(F|_U)` is `a_*` of the restriction of the sheaf of sets
underlying `F`. -/
theorem moduleSheaf_modulePushforward_etaleModulePullback (a : U ⟶ Y) (τ : U ⟶ X)
    (hτ : IsEtale B S hS τ.hom) (F : Modules.{u, u} B S hS X.1 X.2) :
    Sheaf.moduleSheaf.{u, u, u + 1} (structureRingSheaf B S hS Y)
        ((modulePushforward B S hS a).obj ((etaleModulePullback.{u, u} B S hS τ hτ).obj F)) =
      (smallEtaleDirectImage B S hS a).obj
        ((smallEtaleSetRestriction B S hS τ hτ).obj
          (Sheaf.moduleSheaf.{u, u, u + 1} (structureRingSheaf B S hS X) F)) := rfl

end MiddleTerm

/-! ### The arrow attached to a factorization -/

section Arrows

variable {X U R : AlgebraicSpaces B S hS}

/-- For étale morphisms `h : R ⟶ U` and `τ : U ⟶ X` with composite `ρ`, the arrow `τ_*(P|_U) ⟶
ρ_*(P|_R)` of sheaves of sets given by restriction along `h`. -/
noncomputable def restrictionUnitArrow {τ : U ⟶ X} (hτ : IsEtale B S hS τ.hom) {h : R ⟶ U}
    (hh : IsEtale B S hS h.hom) {ρ : R ⟶ X} (hρ : IsEtale B S hS ρ.hom) (hfac : h ≫ τ = ρ)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :
    (smallEtaleDirectImage B S hS τ).obj ((smallEtaleSetRestriction B S hS τ hτ).obj P) ⟶
      (smallEtaleDirectImage B S hS ρ).obj
        ((smallEtaleSetRestriction B S hS ρ hρ).obj P) := by
  subst hfac
  exact (smallEtaleDirectImage B S hS τ).map
      ((smallEtaleSetRestrictionAdjunction B S hS h hh).unit.app
        ((smallEtaleSetRestriction B S hS τ hτ).obj P)) ≫
    (smallEtaleDirectImageCompIso B S hS h τ).hom.app
      ((smallEtaleSetRestriction B S hS (h ≫ τ) hρ).obj P)

/-- The composite `P ⟶ τ_*(P|_U) ⟶ ρ_*(P|_R)` is the unit of `ρ`. -/
theorem unit_comp_restrictionUnitArrow {τ : U ⟶ X} (hτ : IsEtale B S hS τ.hom) {h : R ⟶ U}
    (hh : IsEtale B S hS h.hom) {ρ : R ⟶ X} (hρ : IsEtale B S hS ρ.hom) (hfac : h ≫ τ = ρ)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :
    (smallEtaleSetRestrictionAdjunction B S hS τ hτ).unit.app P ≫
        restrictionUnitArrow B S hS hτ hh hρ hfac P =
      (smallEtaleSetRestrictionAdjunction B S hS ρ hρ).unit.app P := by
  subst hfac
  exact smallEtaleSetRestrictionAdjunction_unit_comp_app B S hS h τ hh hτ hρ P

end Arrows

/-! ### The direct image of a sheaf of sets and its restrictions to a chart -/

section Sequence

variable {X Y U R : AlgebraicSpaces B S hS}

/-- The first arrow `f_*P ⟶ (τ ≫ f)_*(P|_U)` given by the unit `P ⟶ τ_*(P|_U)`, for sheaves of sets.
-/
noncomputable def chartDirectImageUnitArrow (f : X ⟶ Y) {τ : U ⟶ X}
    (hτ : IsEtale B S hS τ.hom) (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :
    (smallEtaleDirectImage B S hS f).obj P ⟶
      (smallEtaleDirectImage B S hS (τ ≫ f)).obj
        ((smallEtaleSetRestriction B S hS τ hτ).obj P) :=
  (smallEtaleDirectImage B S hS f).map
      ((smallEtaleSetRestrictionAdjunction B S hS τ hτ).unit.app P) ≫
    (smallEtaleDirectImageCompIso B S hS τ f).hom.app
      ((smallEtaleSetRestriction B S hS τ hτ).obj P)

/-- The arrow `(τ ≫ f)_*(P|_U) ⟶ (ρ ≫ f)_*(P|_R)` given by restriction along `h : R ⟶ U` with
`h ≫ τ = ρ`, for sheaves of sets. The two projections `h` of `R = U ×_X U` give two such arrows,
which agree on `f_*P`. -/
noncomputable def chartDirectImageParallelArrow (f : X ⟶ Y) {τ : U ⟶ X}
    (hτ : IsEtale B S hS τ.hom) {h : R ⟶ U} (hh : IsEtale B S hS h.hom) {ρ : R ⟶ X}
    (hρ : IsEtale B S hS ρ.hom) (hfac : h ≫ τ = ρ)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :
    (smallEtaleDirectImage B S hS (τ ≫ f)).obj
        ((smallEtaleSetRestriction B S hS τ hτ).obj P) ⟶
      (smallEtaleDirectImage B S hS (ρ ≫ f)).obj
        ((smallEtaleSetRestriction B S hS ρ hρ).obj P) :=
  (smallEtaleDirectImageCompIso B S hS τ f).inv.app
      ((smallEtaleSetRestriction B S hS τ hτ).obj P) ≫
    (smallEtaleDirectImage B S hS f).map
      (restrictionUnitArrow B S hS hτ hh hρ hfac P) ≫
    (smallEtaleDirectImageCompIso B S hS ρ f).hom.app
      ((smallEtaleSetRestriction B S hS ρ hρ).obj P)

/-- The composite `f_*P ⟶ (τ ≫ f)_*(P|_U) ⟶ (ρ ≫ f)_*(P|_R)` is the first arrow for `ρ`. -/
theorem chartDirectImageUnitArrow_comp_parallelArrow (f : X ⟶ Y) {τ : U ⟶ X}
    (hτ : IsEtale B S hS τ.hom) {h : R ⟶ U} (hh : IsEtale B S hS h.hom) {ρ : R ⟶ X}
    (hρ : IsEtale B S hS ρ.hom) (hfac : h ≫ τ = ρ)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :
    chartDirectImageUnitArrow B S hS f hτ P ≫
        chartDirectImageParallelArrow B S hS f hτ hh hρ hfac P =
      chartDirectImageUnitArrow B S hS f hρ P := by
  rw [chartDirectImageUnitArrow, chartDirectImageParallelArrow, Category.assoc,
    ← Category.assoc ((smallEtaleDirectImageCompIso B S hS τ f).hom.app _),
    Iso.hom_inv_id_app, Category.id_comp, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
    unit_comp_restrictionUnitArrow, chartDirectImageUnitArrow]

/-- Let `t, s : R ⟶ U` be étale with `t ≫ τ = ρ = s ≫ τ`. The two arrows
`(τ ≫ f)_*(P|_U) ⇉ (ρ ≫ f)_*(P|_R)` agree on `f_*P`. -/
theorem chartDirectImageUnitArrow_comp_parallelArrow_eq (f : X ⟶ Y) {τ : U ⟶ X}
    (hτ : IsEtale B S hS τ.hom) {t s : R ⟶ U} (ht : IsEtale B S hS t.hom)
    (hs : IsEtale B S hS s.hom) {ρ : R ⟶ X} (hρ : IsEtale B S hS ρ.hom) (hfact : t ≫ τ = ρ)
    (hfacs : s ≫ τ = ρ) (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :
    chartDirectImageUnitArrow B S hS f hτ P ≫
        chartDirectImageParallelArrow B S hS f hτ ht hρ hfact P =
      chartDirectImageUnitArrow B S hS f hτ P ≫
        chartDirectImageParallelArrow B S hS f hτ hs hρ hfacs P :=
  (chartDirectImageUnitArrow_comp_parallelArrow B S hS f hτ ht hρ hfact P).trans
    (chartDirectImageUnitArrow_comp_parallelArrow B S hS f hτ hs hρ hfacs P).symm

end Sequence

/-! ### The direct image of a module and its restrictions to a chart -/

section ModuleSequence

variable {X Y U R : AlgebraicSpaces B S hS}

/-- For étale morphisms `h : R ⟶ U` and `τ : U ⟶ X` with composite `ρ`, the arrow `τ_*(F|_U) ⟶
ρ_*(F|_R)` of modules given by restriction along `h`. -/
noncomputable def moduleRestrictionUnitArrow {τ : U ⟶ X} (hτ : IsEtale B S hS τ.hom)
    {h : R ⟶ U} (hh : IsEtale B S hS h.hom) {ρ : R ⟶ X} (hρ : IsEtale B S hS ρ.hom)
    (hfac : h ≫ τ = ρ) (F : Modules.{u, u} B S hS X.1 X.2) :
    (modulePushforward B S hS τ).obj ((etaleModulePullback.{u, u} B S hS τ hτ).obj F) ⟶
      (modulePushforward B S hS ρ).obj
        ((etaleModulePullback.{u, u} B S hS ρ hρ).obj F) := by
  subst hfac
  exact (modulePushforward B S hS τ).map
      ((etaleModulePullbackAdjunction B S hS h hh).unit.app
        ((etaleModulePullback.{u, u} B S hS τ hτ).obj F)) ≫
    (modulePushforwardCompIso B S hS h τ).hom.app
      ((etaleModulePullback.{u, u} B S hS h hh).obj
        ((etaleModulePullback.{u, u} B S hS τ hτ).obj F))

/-- The first arrow `f_*F ⟶ (τ ≫ f)_*(F|_U)` given by the unit `F ⟶ τ_*(F|_U)`, for modules. -/
noncomputable def moduleChartDirectImageUnitArrow (f : X ⟶ Y) {τ : U ⟶ X}
    (hτ : IsEtale B S hS τ.hom) (F : Modules.{u, u} B S hS X.1 X.2) :
    (modulePushforward B S hS f).obj F ⟶
      (modulePushforward B S hS (τ ≫ f)).obj
        ((etaleModulePullback.{u, u} B S hS τ hτ).obj F) :=
  (modulePushforward B S hS f).map
      ((etaleModulePullbackAdjunction B S hS τ hτ).unit.app F) ≫
    (modulePushforwardCompIso B S hS τ f).hom.app
      ((etaleModulePullback.{u, u} B S hS τ hτ).obj F)

/-- The arrow `(τ ≫ f)_*(F|_U) ⟶ (ρ ≫ f)_*(F|_R)` given by restriction along `h : R ⟶ U` with
`h ≫ τ = ρ`, for modules. The second arrow of the sequence
`0 → f_*F → (τ ≫ f)_*(F|_U) → (ρ ≫ f)_*(F|_R)` is the difference of those of the two projections of
`R = U ×_X U`. -/
noncomputable def moduleChartDirectImageParallelArrow (f : X ⟶ Y) {τ : U ⟶ X}
    (hτ : IsEtale B S hS τ.hom) {h : R ⟶ U} (hh : IsEtale B S hS h.hom) {ρ : R ⟶ X}
    (hρ : IsEtale B S hS ρ.hom) (hfac : h ≫ τ = ρ) (F : Modules.{u, u} B S hS X.1 X.2) :
    (modulePushforward B S hS (τ ≫ f)).obj
        ((etaleModulePullback.{u, u} B S hS τ hτ).obj F) ⟶
      (modulePushforward B S hS (ρ ≫ f)).obj
        ((etaleModulePullback.{u, u} B S hS ρ hρ).obj F) :=
  (modulePushforwardCompIso B S hS τ f).inv.app
      ((etaleModulePullback.{u, u} B S hS τ hτ).obj F) ≫
    (modulePushforward B S hS f).map
      (moduleRestrictionUnitArrow B S hS hτ hh hρ hfac F) ≫
    (modulePushforwardCompIso B S hS ρ f).hom.app
      ((etaleModulePullback.{u, u} B S hS ρ hρ).obj F)

end ModuleSequence

end AlgebraicGeometry.Space
