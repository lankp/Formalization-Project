/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatModuleAtGeometricPointEquiv.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartLocalRingSquare
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.GeometricPointNeighborhoodLift
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.LocalProperties.EtaleLocalList
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartStalkTensorIsomorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocalRingDimension
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnMorphisms.Fibres

/-!
# Flatness at a geometric point and flatness on charts

Let `f : X ⟶ Y` be a morphism of algebraic spaces, `F` a quasi-coherent `𝒪_X`-module and `x̄` a
geometric point of `X` with image `ȳ`. The stalk `F_{x̄}` is flat over `𝒪_{Y, ȳ}` if and only if `F`
is flat over `Y` on some square of étale charts at a point above `x̄` (Stacks 05VU).

## References

* [Stacks Project, Tag 05VU](https://stacks.math.columbia.edu/tag/05VU)
* [Stacks Project, Tag 05VP](https://stacks.math.columbia.edu/tag/05VP)
* [Stacks Project, Tag 05VN](https://stacks.math.columbia.edu/tag/05VN)
* [Stacks Project, Tag 0584](https://stacks.math.columbia.edu/tag/0584)
* [Stacks Project, Tag 02X1](https://stacks.math.columbia.edu/tag/02X1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits IsLocalRing Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The Zariski stalk and the geometric stalk -/

/-- Let `N ⟶ E` be a faithfully flat homomorphism of `A`-algebras and `M` an `N`-module. Then `M` is
flat over `A` if and only if `E ⊗[N] M` is. -/
private theorem flat_iff_of_tensorProduct_equiv {A N E M G : Type*} [CommRing A] [CommRing N]
    [CommRing E] [Algebra A N] [Algebra N E] [Algebra A E] [IsScalarTower A N E]
    [Module.FaithfullyFlat N E] [AddCommGroup M] [Module N M] [Module A M] [IsScalarTower A N M]
    [AddCommGroup G] [Module E G] [Module A G] [IsScalarTower A E G]
    (e : TensorProduct N E M ≃ₗ[E] G) : Module.Flat A M ↔ Module.Flat A G :=
  (Module.Flat.tensorProduct_iff_of_faithfullyFlat (R := A) (S := N) (S' := E)
    (M := M)).symm.trans (Module.Flat.equiv_iff (e.restrictScalars A))

section Stalks

variable {Xs Ys : AlgebraicSpaces B S hS} (f : Xs ⟶ Ys)
  {xbar : GeometricPoint B S hS Xs.1} (N : SmallEtaleNeighborhood xbar)
  (V : SmallEtaleNeighborhood (geometricPointMap f.hom xbar))
  (F : Modules.{u, u} B S hS Xs.1 Xs.2)

/-- Let `U` be an étale chart of `X` at `x̄` and `u` its point, and `V` an étale chart of `Y` at `ȳ`
with point `v`. The Zariski stalk of `F|_U` at `u` is flat over `𝒪_{V, v}` if and only if the
geometric stalk `F_{x̄}` is. -/
theorem flat_chartZariskiModuleStalk_iff_flat_geometricModuleStalk
    [F.IsQuasicoherentOnSite]
    (φ : ↥(chartLocalRing B S hS Ys.1 V) →+* ↥(chartLocalRing B S hS Xs.1 N))
    (χ : ↥(chartLocalRing B S hS Ys.1 V) →+* ↥(etaleLocalRing B S hS Xs.1 xbar))
    (hφ : (chartLocalRingToEtaleLocalRing B S hS Xs.1 Xs.2 N).comp φ = χ) :
    letI : Module ↥(chartLocalRing B S hS Ys.1 V)
        ↥(chartZariskiModuleStalk B S hS Xs.1 Xs.2 N F) := Module.compHom _ φ
    letI : Module ↥(chartLocalRing B S hS Ys.1 V)
        ↥(geometricModuleStalk B S hS Xs xbar F) := Module.compHom _ χ
    (Module.Flat ↥(chartLocalRing B S hS Ys.1 V)
        ↥(chartZariskiModuleStalk B S hS Xs.1 Xs.2 N F) ↔
      Module.Flat ↥(chartLocalRing B S hS Ys.1 V)
        ↥(geometricModuleStalk B S hS Xs xbar F)) := by
  subst hφ
  let _ := φ.toAlgebra
  let _ := (chartLocalRingToEtaleLocalRing B S hS Xs.1 Xs.2 N).toAlgebra
  let _ := ((chartLocalRingToEtaleLocalRing B S hS Xs.1 Xs.2 N).comp φ).toAlgebra
  let _ : Module ↥(chartLocalRing B S hS Ys.1 V)
      ↥(chartZariskiModuleStalk B S hS Xs.1 Xs.2 N F) := Module.compHom _ φ
  let _ : Module ↥(chartLocalRing B S hS Ys.1 V) ↥(geometricModuleStalk B S hS Xs xbar F) :=
    Module.compHom _ ((chartLocalRingToEtaleLocalRing B S hS Xs.1 Xs.2 N).comp φ)
  have _ : IsScalarTower ↥(chartLocalRing B S hS Ys.1 V) ↥(chartLocalRing B S hS Xs.1 N)
      ↥(etaleLocalRing B S hS Xs.1 xbar) := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower ↥(chartLocalRing B S hS Ys.1 V) ↥(chartLocalRing B S hS Xs.1 N)
      ↥(chartZariskiModuleStalk B S hS Xs.1 Xs.2 N F) := .of_algebraMap_smul fun _ _ ↦ rfl
  have _ : IsScalarTower ↥(chartLocalRing B S hS Ys.1 V) ↥(etaleLocalRing B S hS Xs.1 xbar)
      ↥(geometricModuleStalk B S hS Xs xbar F) := .of_algebraMap_smul fun _ _ ↦ rfl
  have _ : Module.FaithfullyFlat ↥(chartLocalRing B S hS Xs.1 N)
      ↥(etaleLocalRing B S hS Xs.1 xbar) :=
    faithfullyFlat_chartLocalRingToEtaleLocalRing B S hS Xs.1 Xs.2 N
  have _ := isIso_chartStalkTensorComparison B S hS Xs.2 N F
  exact flat_iff_of_tensorProduct_equiv
    (asIso (chartStalkTensorComparison B S hS Xs.2 N F)).toLinearEquiv

end Stalks

/-! ### Flatness on a square of charts -/

section Pointed

variable {Xs Ys : AlgebraicSpaces B S hS} (f : Xs ⟶ Ys)
  (F : Modules.{u, u} B S hS Xs.1 Xs.2) [F.IsQuasicoherentOnSite]
  {xbar : GeometricPoint B S hS Xs.1}

/-- Let `U ⟶ V` be a square of étale charts of `f` with a lift of `x̄` to `U`. The module `F` is
flat over `V` at the point of `U` if and only if `F_{x̄}` is flat over `𝒪_{Y, ȳ}`. -/
theorem isFlatOverAtOnChartDiagram_iff_isFlatOverAtGeometricPoint
    (N : SmallEtaleNeighborhood xbar) (Wc : SmallEtale B S hS Ys.1)
    (g : N.chart.obj.left ⟶ Wc.obj.left)
    (hcomm : N.chart.obj.hom ≫ f.hom = yoneda.map g ≫ Wc.obj.hom) :
    IsFlatOverAtOnChartDiagram B S hS Xs.2 F
        { U := N.chart, V := Wc, g := g, comm := hcomm } (chartPoint B S hS Xs.1 N) ↔
      IsFlatOverAtGeometricPoint B S hS f F xbar := by
  let Vn := targetNeighborhood B S hS N Wc g hcomm
  refine Iff.trans (isFlatOverAtOnChartDiagram_iff_flat_chartZariskiModuleStalk
    B S hS Xs.2 F N Wc g hcomm) ?_
  refine Iff.trans (flat_chartZariskiModuleStalk_iff_flat_geometricModuleStalk B S hS f N Vn F
    ((((BigFppfOver.toScheme B S hS).map g).stalkMap (chartPoint B S hS Xs.1 N)).hom)
    ((etaleLocalRingMap Xs.2 f.hom xbar).comp
      (chartLocalRingToEtaleLocalRing B S hS Ys.1 Ys.2 Vn))
    (etaleLocalRingMap_comp_chartLocalRingToEtaleLocalRing B S hS f xbar N Wc g hcomm)) ?_
  exact flat_chartLocalRing_geometricModuleStalk_iff B S hS f F xbar Vn

end Pointed

/-! ### Points of a chart -/

section ChartPoints

variable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism `Spec K' ⟶ Spec K` of spectra of fields does not change the point that a morphism
`Spec K ⟶ U` gives. -/
private theorem toScheme_map_comp_closedPoint {X' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p : FieldValuedPoint B S hS X'} {q : FieldValuedPoint B S hS X} {U : BigFppfOver B S hS}
    (m : q.siteObject ⟶ p.siteObject) (v : p.siteObject ⟶ U) :
    (BigFppfOver.toScheme B S hS).map (m ≫ v) (IsLocalRing.closedPoint q.carrier) =
      (BigFppfOver.toScheme B S hS).map v (IsLocalRing.closedPoint p.carrier) := by
  have h : (BigFppfOver.toScheme B S hS).map m (IsLocalRing.closedPoint q.carrier) =
      IsLocalRing.closedPoint p.carrier := by
    change (_ : Spec (.of p.carrier)) = _
    exact Subsingleton.elim _ _
  rw [Functor.map_comp]
  exact congrArg ((BigFppfOver.toScheme B S hS).map v) h

/-- Let `u` be a point of an étale chart of `X` that lies above the image of the geometric point
`x̄`. Then `x̄` lifts to the chart with image `u`. -/
theorem exists_chartLift_of_chartPoint (hX : IsAlgebraicSpace B S hS X)
    (xbar : GeometricPoint B S hS X) (U : SmallEtale B S hS X) (u : chartScheme U)
    (hu : ChartPoint B S hS U.obj.left U.obj.hom u xbar.image) :
    ∃ (q : xbar.val.siteObject ⟶ U.obj.left)
      (_ : U.obj.hom.app (Opposite.op xbar.val.siteObject) q = xbar.val.value),
      ((BigFppfOver.toScheme B S hS).map q)
        (IsLocalRing.closedPoint xbar.val.carrier) = u := by
  obtain ⟨p, hpu, hpx⟩ := hu
  obtain ⟨ubar, hlies, hmap⟩ := exists_geometricPoint_lift_of_isEtale B S hS
    (isAlgebraicSpace_yoneda B S hS U.obj.left) hX U.obj.hom
    (isEtale_of_presheaf_etale B S hS U.property) xbar
    (p.class B S hS (yoneda.obj U.obj.left)) hpx
  have hsite : Opposite.op ubar.val.siteObject = Opposite.op xbar.val.siteObject :=
    congrArg Opposite.op
      (congrArg (fun w : FieldValuedPoint B S hS X ↦ w.siteObject) hmap)
  have hvalue : hsite ▸ U.obj.hom.app (Opposite.op ubar.val.siteObject) ubar.val.value =
      xbar.val.value :=
    fieldValuedPoint_map_value_eq U.obj.hom ubar.val xbar.val hsite hmap
  refine ⟨(yoneda.obj U.obj.left).map (eqToHom hsite) ubar.val.value, ?_, ?_⟩
  · calc U.obj.hom.app (Opposite.op xbar.val.siteObject)
            ((yoneda.obj U.obj.left).map (eqToHom hsite) ubar.val.value) =
          X.map (eqToHom hsite)
            (U.obj.hom.app (Opposite.op ubar.val.siteObject) ubar.val.value) := by
            simpa only [types_comp_apply] using
              congrArg (fun k ↦ k ubar.val.value) (U.obj.hom.naturality (eqToHom hsite))
      _ = xbar.val.value := (map_eqToHom_eq_cast hsite _).trans hvalue
  · refine Eq.trans ?_ ((congrArg (pointsToScheme B S hS U.obj.left) hlies).trans hpu)
    exact toScheme_map_comp_closedPoint B S hS (eqToHom hsite).unop ubar.val.value

/-- The point of an étale neighbourhood of `x̄` lies above the image of `x̄`. -/
theorem chartPoint_isChartPoint (xbar : GeometricPoint B S hS X)
    (N : SmallEtaleNeighborhood xbar) :
    ChartPoint B S hS N.chart.obj.left N.chart.obj.hom (chartPoint B S hS X N) xbar.image := by
  let p : FieldValuedPoint B S hS (yoneda.obj N.chart.obj.left) :=
    { carrier := xbar.val.carrier
      contained := xbar.val.contained
      toBase := xbar.val.toBase
      value := N.point }
  refine ⟨p, rfl, ?_⟩
  refine Eq.trans (pointsMap_class B S hS (yoneda.obj N.chart.obj.left) N.chart.obj.hom p) ?_
  refine Quot.sound
    ⟨FieldValuedPoint.map B S hS (yoneda.obj N.chart.obj.left) N.chart.obj.hom p,
      FieldValuedPoint.dominates_refl B S hS X _, ⟨𝟙 _, ?_⟩⟩
  change (X.map (𝟙 (Opposite.op (FieldValuedPoint.siteObject B S hS X xbar.val)))) _ = _
  rw [X.map_id]
  exact N.point_comp.symm

end ChartPoints

/-! ### The equivalence -/

/-- Let `F` be a quasi-coherent `𝒪_X`-module and `x̄` a geometric point of `X` with image `ȳ`. There
are a square of étale charts `U ⟶ V` of `f` and a point of `U` above `x̄` at which `F|_U` is flat
over `V` if and only if `F_{x̄}` is flat over `𝒪_{Y, ȳ}`. -/
@[stacks 05VU]
theorem isFlatOverAt_exists_chartDiagram_iff_isFlatOverAtGeometricPoint
    {Xs Ys : AlgebraicSpaces B S hS} (f : Xs ⟶ Ys)
    (F : Modules.{u, u} B S hS Xs.1 Xs.2) [F.IsQuasicoherentOnSite]
    (xbar : GeometricPoint B S hS Xs.1) :
    (∃ (d : ChartDiagram B S hS Xs.1 Ys.1 f.hom) (u : chartScheme d.U),
        ChartPoint B S hS d.U.obj.left d.U.obj.hom u xbar.image ∧
        IsFlatOverAtOnChartDiagram B S hS Xs.2 F d u) ↔
      IsFlatOverAtGeometricPoint B S hS f F xbar := by
  constructor
  · rintro ⟨d, u, hcp, hflat⟩
    obtain ⟨q, hq, hu⟩ := exists_chartLift_of_chartPoint B S hS Xs.2 xbar d.U u hcp
    subst hu
    exact (isFlatOverAtOnChartDiagram_iff_isFlatOverAtGeometricPoint B S hS f F
      ⟨d.U, q, hq⟩ d.V d.g d.comm).1 hflat
  · intro h
    obtain ⟨V₀, b, hbSurjective, hbEtale⟩ := Ys.2.exists_atlas
    obtain ⟨U₀, a, g, hcomm, haSurjective, haEtale⟩ :=
      exists_surjective_etale_presentation_lift B S hS Xs.2 Ys.2 f.hom V₀ b
        hbSurjective hbEtale
    obtain ⟨z, hz⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS Xs.1 Xs.2 U₀ a).mp
      haSurjective xbar.image
    have hcp : ChartPoint B S hS U₀ a (pointsToScheme B S hS U₀ z) xbar.image :=
      hz ▸ chartPoint_pointsToScheme B S hS U₀ a z
    let Uc : SmallEtale B S hS Xs.1 := ⟨CostructuredArrow.mk a, haEtale⟩
    let Vc : SmallEtale B S hS Ys.1 := ⟨CostructuredArrow.mk b, hbEtale⟩
    obtain ⟨q, hq, -⟩ := exists_chartLift_of_chartPoint B S hS Xs.2 xbar Uc _ hcp
    let N : SmallEtaleNeighborhood xbar := ⟨Uc, q, hq⟩
    exact ⟨{ U := Uc, V := Vc, g := g, comm := hcomm },
      chartPoint B S hS Xs.1 N, chartPoint_isChartPoint B S hS xbar N,
      (isFlatOverAtOnChartDiagram_iff_isFlatOverAtGeometricPoint B S hS f F
        N Vc g hcomm).2 h⟩

end AlgebraicGeometry.Space

end
