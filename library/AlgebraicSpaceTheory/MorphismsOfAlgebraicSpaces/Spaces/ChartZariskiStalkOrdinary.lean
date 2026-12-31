/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartZariskiStalkOrdinary.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleAtGeometricPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartStalkTensorComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleStalkLargeFiber

/-!
# The stalk of the restriction of a module to an étale chart

Let `F` be an `𝒪_X`-module on an algebraic space `X` and `U` an étale chart with a point `u`. The
stalk of `F|_U` at the point of the Zariski site given by `u` is its stalk at `u` in the sense of
ringed spaces.

## Main definitions

* `AlgebraicGeometry.Space.chartZariskiModuleStalkStalkEquiv`: the two stalks agree as modules over
  `𝒪_{U, u}`.
* `AlgebraicGeometry.Space.targetNeighborhood`: the étale neighbourhood in `Y` given by a
  commutative square of étale charts of `X ⟶ Y`.

## Main results

* `AlgebraicGeometry.Space.isFlatOverAtOnChartDiagram_iff_flat_chartZariskiModuleStalk`: `F|_U` is
  flat over a chart `V` of the target at `u` if and only if its Zariski stalk is flat over the local
  ring of `V`.
* `AlgebraicGeometry.topIso_inv_comp_Γ_map_morphismRestrict`: the global sections of the restriction
  of a morphism of schemes to an open of the target.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The inverse of the isomorphism `Γ(W, ⊤) ≅ Γ(X, W)` is a restriction map. -/
private theorem topIso_inv_eq_map_presheaf {X : Scheme.{u}} (W : X.Opens) :
    (W.topIso.inv : Γ(X, W) ⟶ Γ(W.toScheme, ⊤)) =
      X.presheaf.map (homOfLE (le_of_eq W.ι_image_top)).op := rfl

/-- On global sections, the restriction of `k : A ⟶ C` to an open `W` of `C` is the map `k.app W`.
-/
theorem topIso_inv_comp_Γ_map_morphismRestrict {A C : Scheme.{u}} (k : A ⟶ C) (W : C.Opens) :
    (W.topIso.inv ≫ Scheme.Γ.map (k ∣_ W).op : Γ(C, W) ⟶ Γ((k ⁻¹ᵁ W).toScheme, ⊤)) =
      k.app W ≫ (k ⁻¹ᵁ W).topIso.inv := by
  rw [topIso_inv_eq_map_presheaf W, topIso_inv_eq_map_presheaf (k ⁻¹ᵁ W), Scheme.Γ_map_op,
    Scheme.Hom.appTop, morphismRestrict_app' k W ⊤]
  refine Eq.trans (Scheme.Hom.map_appLE k _ (homOfLE (le_of_eq W.ι_image_top)).op) ?_
  refine Eq.trans ?_ (congrArg (fun φ ↦ φ ≫ A.presheaf.map
    (homOfLE (le_of_eq (k ⁻¹ᵁ W).ι_image_top)).op) (Scheme.Hom.app_eq_appLE k)).symm
  exact (Scheme.Hom.appLE_map k le_rfl
    (homOfLE (le_of_eq (k ⁻¹ᵁ W).ι_image_top)).op).symm

end AlgebraicGeometry

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
  {x : GeometricPoint B S hS X} (V : SmallEtaleNeighborhood x)
  (F : Modules.{u, u} B S hS X hX)

/-- The restriction of an `𝒪_X`-module to an étale chart, as a presheaf of modules over the
structure sheaf composed with the forgetful functor to rings. -/
noncomputable abbrev chartRestrictionPresheafOfModules :
    PresheafOfModules.{u}
      ((chartScheme V.chart).presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}) :=
  (restrictToChart B S hS hX F V.chart).val

/-- The stalk of the restriction to a chart at a point of the Zariski site is the stalk of its
underlying presheaf of abelian groups. -/
noncomputable abbrev chartZariskiStalkIso :=
  Opens.moduleStalkLargeStalkIso (chartPoint B S hS X V) (chartZariskiRingSheaf B S hS V)
    (restrictToChart B S hS hX F V.chart)

/-- The action of the local ring of the chart on the stalk of the restriction does not depend on
whether the ring is read as a fibre at the Zariski site or as a stalk of commutative rings. -/
theorem chartZariskiStalk_smul_aux (c : ↥(chartLocalRing B S hS X V))
    (m : ↥(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
      (chartRestrictionPresheafOfModules B S hS hX V F).presheaf (chartPoint B S hS X V))) :
    (show ↥(TopCat.Presheaf.stalk (C := RingCat.{u})
        ((chartScheme V.chart).presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u})
        (chartPoint B S hS X V)) from
      Opens.commRingFiberStalkHom (chartPoint B S hS X V) (chartZariskiRingSheaf B S hS V)
        ((chartZariskiFiberIso B S hS X V).inv c)) • m = c • m := by
  refine Eq.trans (congrArg (fun d ↦ d • m)
    (Opens.commRingFiberStalkHom_pointFiberStalkIso_inv (chartPoint B S hS X V)
      (chartZariskiRingSheaf B S hS V) c)) ?_
  refine Eq.trans (SemilinearStalk.comm_smul_eq (chartScheme V.chart).presheaf
    (chartPoint B S hS X V) _ _ m).symm ?_
  exact congrArg (fun d ↦ d • m)
    (ConcreteCategory.congr_hom
      (SemilinearStalk.commStalkIso (chartScheme V.chart).presheaf
        (chartPoint B S hS X V)).inv_hom_id c)

/-- `chartZariskiStalkIso` as an additive equivalence. -/
noncomputable def chartZariskiStalkAddEquiv :
    ↥(chartZariskiModuleStalk B S hS X hX V F) ≃+
      ↥(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        (chartRestrictionPresheafOfModules B S hS hX V F).presheaf
        (chartPoint B S hS X V)) :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun z ↦ (chartZariskiStalkIso B S hS hX V F).hom z)
      (fun z z' ↦ map_add
        (ConcreteCategory.hom (chartZariskiStalkIso B S hS hX V F).hom) z z'))
    (ConcreteCategory.bijective_of_isIso (chartZariskiStalkIso B S hS hX V F).hom)

/-- `chartZariskiStalkAddEquiv` is linear over the local ring of the chart. -/
theorem chartZariskiStalkAddEquiv_smul (c : ↥(chartLocalRing B S hS X V))
    (z : ↥(chartZariskiModuleStalk B S hS X hX V F)) :
    chartZariskiStalkAddEquiv B S hS hX V F (c • z) =
      c • chartZariskiStalkAddEquiv B S hS hX V F z :=
  (map_smul (ConcreteCategory.hom (chartZariskiStalkIso B S hS hX V F).hom)
      (show ↥(((chartZariskiPoint B S hS X V).presheafFiber (A := CommRingCat.{u})).obj
        (chartZariskiRingSheaf B S hS V).obj) from (chartZariskiFiberIso B S hS X V).inv c)
      (show ↥(DCAG.moduleStalkLarge.{u} (chartZariskiPoint B S hS X V)
        (chartZariskiRingSheaf B S hS V) (restrictToChart B S hS hX F V.chart)) from z)).trans
    (chartZariskiStalk_smul_aux B S hS hX V F c _)

/-- The Zariski stalk of the restriction to a chart is its stalk in the sense of ringed spaces, as a
module over the local ring of the chart. -/
noncomputable def chartZariskiModuleStalkStalkEquiv :
    ↥(chartZariskiModuleStalk B S hS X hX V F) ≃ₗ[↥(chartLocalRing B S hS X V)]
      ↥(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        (chartRestrictionPresheafOfModules B S hS hX V F).presheaf
        (chartPoint B S hS X V)) where
  toFun := chartZariskiStalkAddEquiv B S hS hX V F
  map_add' := map_add (chartZariskiStalkAddEquiv B S hS hX V F)
  map_smul' := chartZariskiStalkAddEquiv_smul B S hS hX V F
  invFun := (chartZariskiStalkAddEquiv B S hS hX V F).symm
  left_inv := (chartZariskiStalkAddEquiv B S hS hX V F).left_inv
  right_inv := (chartZariskiStalkAddEquiv B S hS hX V F).right_inv

section Diagram

variable {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}

/-- For a commutative square of étale charts `U ⟶ V` of `f` and a lift `u` of a geometric point to
`U`, the restriction of `F` to `U` is flat over `V` at `u` if and only if its Zariski stalk at `u`
is flat over the local ring of `V` at the image of `u`. -/
theorem isFlatOverAtOnChartDiagram_iff_flat_chartZariskiModuleStalk
    (N : SmallEtaleNeighborhood x) (W : SmallEtale B S hS Y)
    (g : (SmallEtale.toOver B S hS X).obj N.chart ⟶ (SmallEtale.toOver B S hS Y).obj W)
    (hcomm : N.chart.obj.hom ≫ f = yoneda.map g ≫ W.obj.hom) :
    IsFlatOverAtOnChartDiagram B S hS hX F
        { U := N.chart, V := W, g := g, comm := hcomm } (chartPoint B S hS X N) ↔
      letI : Module ↥((chartScheme W).presheaf.stalk
          (((BigFppfOver.toScheme B S hS).map g).base (chartPoint B S hS X N)))
          ↥(chartZariskiModuleStalk B S hS X hX N F) :=
        Module.compHom _ (((BigFppfOver.toScheme B S hS).map g).stalkMap
          (chartPoint B S hS X N)).hom
      Module.Flat ↥((chartScheme W).presheaf.stalk
          (((BigFppfOver.toScheme B S hS).map g).base (chartPoint B S hS X N)))
        ↥(chartZariskiModuleStalk B S hS X hX N F) := by
  let : Module ↥((chartScheme W).presheaf.stalk
      (((BigFppfOver.toScheme B S hS).map g).base (chartPoint B S hS X N)))
      ↥(chartZariskiModuleStalk B S hS X hX N F) :=
    Module.compHom _ (((BigFppfOver.toScheme B S hS).map g).stalkMap
      (chartPoint B S hS X N)).hom
  let : Module ↥((chartScheme W).presheaf.stalk
      (((BigFppfOver.toScheme B S hS).map g).base (chartPoint B S hS X N)))
      ↥(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        (chartRestrictionPresheafOfModules B S hS hX N F).presheaf
        (chartPoint B S hS X N)) :=
    Module.compHom _ (((BigFppfOver.toScheme B S hS).map g).stalkMap
      (chartPoint B S hS X N)).hom
  let Ψ : ↥(chartZariskiModuleStalk B S hS X hX N F) ≃ₗ[↥((chartScheme W).presheaf.stalk
      (((BigFppfOver.toScheme B S hS).map g).base (chartPoint B S hS X N)))]
      ↥(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        (chartRestrictionPresheafOfModules B S hS hX N F).presheaf (chartPoint B S hS X N)) :=
    { (chartZariskiModuleStalkStalkEquiv B S hS hX N F).toAddEquiv with
      map_smul' := fun c z ↦ (chartZariskiModuleStalkStalkEquiv B S hS hX N F).map_smul _ z }
  exact (Module.Flat.equiv_iff Ψ).symm

/-- The chart `V` of a commutative square of étale charts `U ⟶ V` of `f`, as an étale neighbourhood
of the image of the geometric point lifted to `U`. -/
noncomputable def targetNeighborhood (N : SmallEtaleNeighborhood x) (W : SmallEtale B S hS Y)
    (g : (SmallEtale.toOver B S hS X).obj N.chart ⟶ (SmallEtale.toOver B S hS Y).obj W)
    (hcomm : N.chart.obj.hom ≫ f = yoneda.map g ≫ W.obj.hom) :
    SmallEtaleNeighborhood (geometricPointMap f x) where
  chart := W
  point := N.point ≫ g
  point_comp := by
    change W.obj.hom.app _ (N.point ≫ g) = f.app _ x.val.value
    have hc := congrArg
      (fun k : yoneda.obj N.chart.obj.left ⟶ Y ↦ k.app _ N.point) hcomm
    change f.app _ (N.chart.obj.hom.app _ N.point) = W.obj.hom.app _ (N.point ≫ g) at hc
    exact hc.symm.trans (congrArg (f.app _) N.point_comp)

end Diagram

end AlgebraicGeometry.Space

end
