/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartStalkTensorComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartLocalRingGermsOnOpens
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartZariskiStalkGerm

/-!
# The comparison of the stalk at a geometric point with the stalk on a chart

Let $F$ be an $𝒪_X$-module on an algebraic space $X$ and let $V$ be a small étale neighbourhood of a
geometric point $x̄$, with chart $U$ and point $u ∈ U$. This file constructs the canonical map $F_u
⊗_{𝒪_{U,u}} 𝒪_{X,x̄} → F_{x̄}$, where $F_u$ is the stalk of the restriction of $F$ to $U$. It is an
isomorphism for quasi-coherent $F$.

## Main definitions

* `AlgebraicGeometry.Space.chartStalkTensorComparison`: the canonical map.
* `AlgebraicGeometry.Space.baseChangeLift`: the linear map on an extension of scalars given by a
  semilinear map.
* `AlgebraicGeometry.Space.chartZariskiToGeometricStalk`: the semilinear map $F_u → F_{x̄}$.

## Main results

* `AlgebraicGeometry.Space.chartStalkTensorComparison_germ`: the canonical map sends $1 ⊗ s_u$ to
  $s_{x̄}$, for a section $s$ of $F$ over an open of $U$ that contains $u$.

## References

* [Stacks Project, Tag 05VP](https://stacks.math.columbia.edu/tag/05VP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ChangeOfRings

universe u m

namespace AlgebraicGeometry.Space

section BaseChange

universe r k c n

/-- The `A`-linear map $A ⊗_R M → N$ with $a ⊗ s ↦ a g(s)$, for a map `g : M → N` that is semilinear
along a ring map `f : R →+* A`. -/
noncomputable def baseChangeLift {R : Type r} {A : Type k} [CommRing R] [CommRing A]
    (f : R →+* A) (M : ModuleCat.{c} R) {N : Type n} [AddCommGroup N] [Module A N]
    (g : M →ₛₗ[f] N) :
    (ModuleCat.extendScalars f).obj M →ₗ[A] N :=
  letI : Algebra R A := f.toAlgebra
  letI : Module R N := Module.compHom N f
  letI : IsScalarTower R A N := ⟨fun r a n ↦ mul_smul (f r) a n⟩
  letI : IsScalarTower R A ((ModuleCat.restrictScalars f).obj (ModuleCat.of A A)) :=
    ⟨fun r a b ↦ mul_assoc (f r) a b⟩
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton A (M →ₗ[R] N) { g with map_smul' := g.map_smul' })

/-- The map `AlgebraicGeometry.Space.baseChangeLift` sends $a ⊗ s$ to $a g(s)$. -/
theorem baseChangeLift_tmul {R : Type r} {A : Type k} [CommRing R] [CommRing A]
    (f : R →+* A) (M : ModuleCat.{c} R) {N : Type n} [AddCommGroup N] [Module A N]
    (g : M →ₛₗ[f] N) (a : A) (s : M) :
    baseChangeLift f M g (a ⊗ₜ[R, f] s) = a • g s := rfl

/-- The map `AlgebraicGeometry.Space.baseChangeLift` as a morphism of modules. -/
noncomputable def baseChangeLiftHom {R : Type r} {A : Type k} [CommRing R] [CommRing A]
    (f : R →+* A) (M : ModuleCat.{c} R) (N : ModuleCat.{max k c} A) (g : M →ₛₗ[f] N) :
    (ModuleCat.extendScalars f).obj M ⟶ N :=
  ModuleCat.homEquiv.symm (baseChangeLift f M g)

end BaseChange

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)

/-- The morphism of small étale neighbourhoods given by an inclusion of opens of the chart that
contain the point. -/
noncomputable def chartOpenNeighborhoodMap {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) {W W' : (chartScheme V.chart).Opens} (i : W' ⟶ W)
    (hw' : chartPoint B S hS X V ∈ W') (hw : chartPoint B S hS X V ∈ W) :
    chartOpenNeighborhood B S hS V W' hw' ⟶ chartOpenNeighborhood B S hS V W hw where
  hom := (chartOpens B S hS V.chart).map i
  point_comp := by
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    refine (cancel_mono W.ι).1 ?_
    change (chartOpenLift B S hS V W' hw' ≫ (chartScheme V.chart).homOfLE i.le) ≫ W.ι =
      chartOpenLift B S hS V W hw ≫ W.ι
    rw [Category.assoc, Scheme.homOfLE_ι, chartOpenLift_comp, chartOpenLift_comp]

/-- The structure sheaf of the scheme of a small étale neighbourhood, as a sheaf of commutative
rings on its opens. -/
abbrev chartZariskiRingSheaf {x : GeometricPoint B S hS X} (V : SmallEtaleNeighborhood x) :
    Sheaf (Opens.grothendieckTopology (chartScheme V.chart)) CommRingCat.{u} :=
  (chartScheme V.chart).sheaf

/-- The fibre of the structure sheaf of the chart at its point. It is isomorphic to the local ring
$𝒪_{U,u}$ by `AlgebraicGeometry.Space.chartZariskiFiberIso`. -/
noncomputable abbrev chartZariskiFiber {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) : CommRingCat.{u} :=
  ((chartZariskiPoint B S hS X V).presheafFiber (A := CommRingCat.{u})).obj
    (chartZariskiRingSheaf B S hS V).obj

/-- The stalk at $u$ of the restriction of an $𝒪_X$-module to the chart, as a module over the fibre
of the structure sheaf. -/
noncomputable abbrev chartZariskiModuleStalkLarge {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, m} B S hS X hX) :
    ModuleCat.{max u m} (chartZariskiFiber B S hS V) :=
  DCAG.moduleStalkLarge (chartZariskiPoint B S hS X V) (chartZariskiRingSheaf B S hS V)
    (restrictToChart B S hS hX F V.chart)

/-- The stalk of an $𝒪_X$-module at a geometric point, as a module over the fibre of the structure
sheaf. -/
noncomputable abbrev geometricModuleStalkLarge (x : GeometricPoint B S hS X)
    (F : Modules.{u, m} B S hS X hX) :
    ModuleCat.{max u m} (((etaleSitePoint B S hS X x hX).presheafFiber
      (A := CommRingCat.{u})).obj (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O.obj) :=
  DCAG.moduleStalkLarge (etaleSitePoint B S hS X x hX)
    (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O F

/-- The ring map $𝒪_{U,u} → 𝒪_{X,x̄}$ between the fibres of the two structure sheaves. -/
noncomputable def chartZariskiFiberToEtaleFiber {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) :
    (((chartZariskiPoint B S hS X V).presheafFiber (A := CommRingCat.{u})).obj
        (chartZariskiRingSheaf B S hS V).obj) →+*
      (((etaleSitePoint B S hS X x hX).presheafFiber (A := CommRingCat.{u})).obj
        (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O.obj) :=
  ((pointStalkRingEquiv B S hS ⟨X, hX⟩ x).symm.toRingHom).comp
    ((chartLocalRingToEtaleLocalRing B S hS X hX V).comp
      (chartZariskiFiberIso B S hS X V).hom.hom)

/-- The map between the two fibres sends the germ of a regular function on an open of the chart to
the germ of its restriction to the small étale neighbourhood given by that open. -/
theorem chartZariskiFiberToEtaleFiber_apply {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (W : (chartScheme V.chart).Opens)
    (hw : chartPoint B S hS X V ∈ W) (r : Γ(chartScheme V.chart, W)) :
    chartZariskiFiberToEtaleFiber B S hS hX V
        ((chartZariskiPoint B S hS X V).toPresheafFiber W ⟨⟨hw⟩⟩
          (chartZariskiRingSheaf B S hS V).obj r) =
      (etaleSitePoint B S hS X x hX).toPresheafFiber
        ((chartOpens B S hS V.chart).obj W)
        ⟨(chartOpenNeighborhood B S hS V W hw).point,
          (chartOpenNeighborhood B S hS V W hw).point_comp⟩
        (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O.obj
        (((chartRestrictionRingHom B S hS hX V.chart).app (op W)).hom r) := by
  apply (pointStalkRingEquiv B S hS ⟨X, hX⟩ x).injective
  refine Eq.trans ((pointStalkRingEquiv B S hS ⟨X, hX⟩ x).apply_symm_apply _) ?_
  refine Eq.trans ?_ (pointStalkRingEquiv_germ_neighborhood B S hS ⟨X, hX⟩ x
    (chartOpenNeighborhood B S hS V W hw) _).symm
  exact Eq.trans (congrArg (chartLocalRingToEtaleLocalRing B S hS X hX V)
    (ConcreteCategory.congr_hom (Opens.toPresheafFiber_pointFiberStalkHom
      (chartPoint B S hS X V) (chartZariskiRingSheaf B S hS V).obj W ⟨⟨hw⟩⟩) r))
    (chartLocalRingToEtaleLocalRing_germ_open' B S hS hX V W hw r)

/-- The germ at $x̄$ of a section of $F$ over an open of the chart. -/
noncomputable def chartOpenGeometricGerm {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, m} B S hS X hX)
    (W : (chartScheme V.chart).Opens) (xw : (chartZariskiPoint B S hS X V).fiber.obj W) :
    (chartRestrictionPresheaf B S hS hX F V.chart).obj (op W) →+
      DCAG.moduleStalkLarge (etaleSitePoint B S hS X x hX)
        (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O F :=
  (DCAG.moduleStalkLargeGerm (etaleSitePoint B S hS X x hX)
      (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O F ((chartOpens B S hS V.chart).obj W)
      ⟨(chartOpenNeighborhood B S hS V W xw.down.down).point,
        (chartOpenNeighborhood B S hS V W xw.down.down).point_comp⟩).comp
    (AddMonoidHom.mk' ULift.down (fun _ _ ↦ rfl))

/-- The germ at $x̄$ of a section of $F$ over an open of the chart equals that of its restriction to
a smaller open. -/
theorem chartOpenGeometricGerm_w {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, m} B S hS X hX)
    ⦃W' W : (chartScheme V.chart).Opens⦄ (i : W' ⟶ W)
    (xw' : (chartZariskiPoint B S hS X V).fiber.obj W')
    (s : (chartRestrictionPresheaf B S hS hX F V.chart).obj (op W)) :
    chartOpenGeometricGerm B S hS hX V F W' xw'
        ((chartRestrictionPresheaf B S hS hX F V.chart).map i.op s) =
      chartOpenGeometricGerm B S hS hX V F W
        ((chartZariskiPoint B S hS X V).fiber.map i xw') s :=
  Eq.trans (DCAG.moduleStalkLargeGerm_w (etaleSitePoint B S hS X x hX)
      (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O F ((chartOpens B S hS V.chart).map i) _ s.down)
    (congrArg (fun y ↦ DCAG.moduleStalkLargeGerm (etaleSitePoint B S hS X x hX)
        (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O F ((chartOpens B S hS V.chart).obj W) y s.down)
      (Subtype.ext (chartOpenNeighborhoodMap B S hS V i xw'.down.down
        ((chartZariskiPoint B S hS X V).fiber.map i xw').down.down).point_comp))

/-- The germ map at $x̄$ of the sections of $F$ over an open of the chart is semilinear along the
map between the two fibres. -/
theorem chartOpenGeometricGerm_smul {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, m} B S hS X hX)
    (W : (chartScheme V.chart).Opens) (xw : (chartZariskiPoint B S hS X V).fiber.obj W)
    (r : (chartScheme V.chart).ringCatSheaf.obj.obj (op W))
    (s : (chartRestrictionPresheaf B S hS hX F V.chart).obj (op W)) :
    chartOpenGeometricGerm B S hS hX V F W xw (r • s) =
      chartZariskiFiberToEtaleFiber B S hS hX V
          ((chartZariskiPoint B S hS X V).toPresheafFiber W xw
            (chartZariskiRingSheaf B S hS V).obj r) •
        chartOpenGeometricGerm B S hS hX V F W xw s :=
  Eq.trans (DCAG.moduleStalkLargeGerm_smul (etaleSitePoint B S hS X x hX)
      (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O F ((chartOpens B S hS V.chart).obj W) _ _ s.down)
    (congrArg (fun c ↦ c • chartOpenGeometricGerm B S hS hX V F W xw s)
      (chartZariskiFiberToEtaleFiber_apply B S hS hX V W xw.down.down r).symm)

/-- The map $F_u → F_{x̄}$, semilinear along the map between the fibres of the two structure
sheaves. -/
noncomputable def chartZariskiToGeometricStalk {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, m} B S hS X hX) :
    ↥(chartZariskiModuleStalkLarge B S hS hX V F) →ₛₗ[chartZariskiFiberToEtaleFiber B S hS hX V]
      ↥(geometricModuleStalkLarge B S hS hX x F) :=
  { DCAG.moduleStalkLargeDescOfLocallyBijective (chartZariskiPoint B S hS X V)
      (chartZariskiRingSheaf B S hS V) (restrictToChart B S hS hX F V.chart)
      (toRestrictToChart B S hS hX F V.chart) (chartOpenGeometricGerm B S hS hX V F)
      (chartOpenGeometricGerm_w B S hS hX V F) with
    map_smul' := DCAG.moduleStalkLargeDescOfLocallyBijective_smul (chartZariskiPoint B S hS X V)
      (chartZariskiRingSheaf B S hS V) (restrictToChart B S hS hX F V.chart)
      (toRestrictToChart B S hS hX F V.chart) (chartOpenGeometricGerm B S hS hX V F)
      (chartOpenGeometricGerm_w B S hS hX V F) (chartZariskiFiberToEtaleFiber B S hS hX V)
      (toRestrictToChart_app_smul B S hS hX F V.chart) (chartOpenGeometricGerm_smul B S hS hX V F) }

/-- The map $F_u → F_{x̄}$ sends the germ at $u$ of a section of $F$ over an open of the chart to
its germ at $x̄$. -/
theorem chartZariskiToGeometricStalk_germ {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, m} B S hS X hX)
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (s : F.val.obj (op ((chartOpens B S hS V.chart).obj W))) :
    chartZariskiToGeometricStalk B S hS hX V F (chartZariskiSectionGerm B S hS hX V F W hw s) =
      DCAG.moduleStalkLargeGerm (etaleSitePoint B S hS X x hX)
        (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O F ((chartOpens B S hS V.chart).obj W)
        ⟨(chartOpenNeighborhood B S hS V W hw).point,
          (chartOpenNeighborhood B S hS V W hw).point_comp⟩ s :=
  DCAG.moduleStalkLargeDescOfLocallyBijective_germ (chartZariskiPoint B S hS X V)
    (chartZariskiRingSheaf B S hS V) (restrictToChart B S hS hX F V.chart)
    (toRestrictToChart B S hS hX F V.chart) (chartOpenGeometricGerm B S hS hX V F)
    (chartOpenGeometricGerm_w B S hS hX V F) W ⟨⟨hw⟩⟩ (ULift.up s)

/-- The map $F_u → F_{x̄}$, semilinear along $𝒪_{U,u} → 𝒪_{X,x̄}$. -/
noncomputable def geometricStalkSemilinear {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, m} B S hS X hX) :
    chartZariskiModuleStalk B S hS X hX V F →ₛₗ[chartLocalRingToEtaleLocalRing B S hS X hX V]
      geometricModuleStalk B S hS ⟨X, hX⟩ x F where
  toFun z := geometricModuleStalkAddEquiv B S hS ⟨X, hX⟩ x F
    (chartZariskiToGeometricStalk B S hS hX V F z)
  map_add' z z' := Eq.trans
    (congrArg (geometricModuleStalkAddEquiv B S hS ⟨X, hX⟩ x F)
      (map_add (chartZariskiToGeometricStalk B S hS hX V F) z z'))
    (map_add (geometricModuleStalkAddEquiv B S hS ⟨X, hX⟩ x F) _ _)
  map_smul' b z := by
    refine Eq.trans (congrArg (geometricModuleStalkAddEquiv B S hS ⟨X, hX⟩ x F)
      ((chartZariskiToGeometricStalk B S hS hX V F).map_smulₛₗ
        ((chartZariskiFiberIso B S hS X V).inv.hom b) z)) ?_
    refine Eq.trans (geometricModuleStalkAddEquiv_smul B S hS ⟨X, hX⟩ x F _ _) ?_
    refine congrArg (fun c ↦ c • geometricModuleStalkAddEquiv B S hS ⟨X, hX⟩ x F
      (chartZariskiToGeometricStalk B S hS hX V F z)) ?_
    refine Eq.trans ((pointStalkRingEquiv B S hS ⟨X, hX⟩ x).apply_symm_apply _) ?_
    exact congrArg (chartLocalRingToEtaleLocalRing B S hS X hX V)
      (ConcreteCategory.congr_hom (chartZariskiFiberIso B S hS X V).inv_hom_id b)

/-- The canonical map $F_u ⊗_{𝒪_{U,u}} 𝒪_{X,x̄} → F_{x̄}$ (Tag 05VP). -/
@[stacks 05VP "the comparison map (phi^* F)_u tensor O_{U, u} O_{X, xbar} to F_xbar"]
noncomputable def chartStalkTensorComparison {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, m} B S hS X hX) :
    chartStalkTensorEtaleLocalRing B S hS X hX V F ⟶
      geometricModuleStalk B S hS ⟨X, hX⟩ x F :=
  baseChangeLiftHom (chartLocalRingToEtaleLocalRing B S hS X hX V)
    (chartZariskiModuleStalk B S hS X hX V F) (geometricModuleStalk B S hS ⟨X, hX⟩ x F)
    (geometricStalkSemilinear B S hS hX V F)

/-- The canonical map sends $1 ⊗ s_u$ to $s_{x̄}$, for a section $s$ of $F$ over an open of the
chart that contains $u$. -/
@[stacks 05VP "the comparison map is the identity on germs of sections"]
theorem chartStalkTensorComparison_germ {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, m} B S hS X hX)
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (s : F.val.obj (op ((chartOpens B S hS V.chart).obj W))) :
    chartStalkTensorComparison B S hS hX V F
        ((1 : ↥(etaleLocalRing B S hS X x)) ⊗ₜ[↥(chartLocalRing B S hS X V),
            chartLocalRingToEtaleLocalRing B S hS X hX V]
          chartZariskiSectionGerm B S hS hX V F W hw s :
          chartStalkTensorEtaleLocalRing B S hS X hX V F) =
      geometricModuleStalkGerm B S hS ⟨X, hX⟩ x F
        (chartOpenNeighborhood B S hS V W hw) s :=
  (baseChangeLift_tmul (chartLocalRingToEtaleLocalRing B S hS X hX V)
    (chartZariskiModuleStalk B S hS X hX V F) (geometricStalkSemilinear B S hS hX V F) 1
    (chartZariskiSectionGerm B S hS hX V F W hw s)).trans <|
    (one_smul _ _).trans <| congrArg (geometricModuleStalkAddEquiv B S hS ⟨X, hX⟩ x F)
      (chartZariskiToGeometricStalk_germ B S hS hX V F W hw s)

end AlgebraicGeometry.Space

end
