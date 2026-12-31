/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentationGeneration/GeometryAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondenceComp
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageAlgebraAffineTarget

/-!
# Sections of a quasi-coherent module on an affine algebraic space

Let `e : V ≅ T₀` be an isomorphism of an affine algebraic space with an affine scheme.  The chart
`e⁻¹ : T₀ ⟶ V` is terminal in the small étale site of `V`, so the global sections of an `𝒪_V`-module
are its sections over this chart.  For a quasi-coherent module they generate the sections over every
affine chart (Stacks 03DX).

## Main definitions

* `AlgebraicGeometry.Space.isoChartIsTerminal`: the chart `e⁻¹` is terminal.

## Main results

* `AlgebraicGeometry.Space.exists_sum_smul_sections_eval_of_isAffineSpace`: the sections over an
  affine chart are linear combinations of global sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- For an isomorphism `e : F ≅ T₀` with a representable presheaf, the chart `e⁻¹` is terminal in
the small étale site of `F`. -/
noncomputable def isoChartIsTerminal {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {T₀ : BigFppfOver B S hS}
    (e : F ≅ yoneda.obj T₀) : IsTerminal (isoChart B S hS e.symm) :=
  IsTerminal.ofUniqueHom
    (fun Y ↦ ObjectProperty.homMk (CostructuredArrow.homMk (yoneda.preimage (Y.1.hom ≫ e.hom)) (by
      change yoneda.map (yoneda.preimage (Y.1.hom ≫ e.hom)) ≫ e.inv = Y.1.hom
      simp)))
    fun Y m ↦ ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (yoneda.map_injective
      ((Iso.cancel_iso_inv_right _ _ e).1
        ((CostructuredArrow.w m.hom).trans (CostructuredArrow.w _).symm))))

/-- A section of a quasi-coherent module over an affine chart of an affine algebraic space is a
finite linear combination of restrictions of global sections. -/
theorem exists_sum_smul_sections_eval_of_isAffineSpace {V : AlgebraicSpaces B S hS}
    (hV : IsAffineSpace B S hS V.1) (F : Modules.{u, u} B S hS V.1 V.2)
    (hF : F.IsQuasicoherentOnSite) (A : SmallEtale B S hS V.1)
    (hA : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS V.1).obj A)))
    (y : F.val.obj (op A)) :
    ∃ (n : ℕ) (m : Fin n → F.val.sections)
      (a : Fin n → (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS V.1 V.2).O).obj.obj (op A)),
      y = ∑ i, a i • (m i).eval (op A) := by
  obtain ⟨T₀, hT₀, ⟨e⟩⟩ := hV
  have hcart := (isQuasicoherentOnSite_iff_isCartesianOnAffineCharts B S hS V.1 V.2 F).1 hF
  let f := (isoChartIsTerminal B S hS e).from A
  have hspan := (surjective_sectionsBaseChange_iff F f).1
    (hcart (isoChart B S hS e.symm) A hT₀ hA f).2
  have hy : y ∈ Submodule.span (chartRing B S hS V.1 V.2 A)
      (Set.range fun x : F.val.obj (op (isoChart B S hS e.symm)) ↦ chartRestrictLinear F f x) :=
    hspan ▸ Submodule.mem_top
  obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.1 hy
  choose x hx using fun i ↦ (g i).2
  exact ⟨n, fun i ↦ (DCAG.SheafOfModules.FiniteTypeKernel.sectionsEquivOfTerminal F
    (isoChartIsTerminal B S hS e)).symm (x i), c,
      hg.symm.trans (Finset.sum_congr rfl fun i _ ↦ congrArg (c i • ·) (hx i).symm)⟩

end AlgebraicGeometry.Space
