/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundleConormal/ChartTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.AffineRestrictTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjDegreeOne.Epi
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ChartGamma
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.LimitsOfSchemes.AffineHom
public import SchemeTheory.LimitsOfSchemes.CanonicalRestriction
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The tautological map of a projective bundle over an affine open

Let `E` be a quasi-coherent module on a scheme `X` and `W` an affine open. Over `W` the projective
bundle of `E` is `Proj Γ(W, Sym E)`. The tautological map `π^*E ⟶ 𝒪(1)` maps the pullback of a
section `m` of `E` over `W` to the section of `𝒪(1)` given by `m`, as an element of degree one of
`Γ(W, Sym E)`.

## Main definitions

* `DCAG.ProjectiveBundleConormal.chartDegreeOneSection`: the section of `𝒪(1)` on the chart given by
  a section of `E`.

## Main results

* `DCAG.ProjectiveBundleConormal.mapSection_degreeSection_tautologicalMap`
* `DCAG.ProjectiveBundleConormal.projectiveBundle_chartTwistIso_hom_pullbackSection`

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists
open DCAG.SymGraded

universe u

namespace DCAG.ProjectiveBundleConormal

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent]
  (hqc : IsQuasicoherentPieces E) {W : X.Opens} (hW : IsAffineOpen W)

/-! ### The chart over `W` -/

/-- The chart of the projective bundle over `W` is an open immersion. -/
instance isOpenImmersion_relativeProjChart :
    IsOpenImmersion ((relativeProj (schemeSheafGradedAlgebra E hqc)).chart W hW) :=
  (projectiveBundleTwistData E hqc).chartData.chart_isOpenImmersion W hW

/-! ### The tautological map on the chart -/

/-- The section of `Sym¹ E` over `W` given by a section `m` of `E`. -/
def chartPiece (m : Γ(E, W)) : (schemeSheafGradedAlgebra E hqc).sectionPieces W 1 :=
  AffinePieces.pieceSectionsEquiv E hW ((1 : ℕ) : ℤ)
    (SymmetricAlgebra.toGradingOne Γ(X, W) Γ(E, W) m)

/-- The section of `𝒪(1)` on the chart over `W` given by a section `m` of `E`. -/
def chartDegreeOneSection (m : Γ(E, W)) :
    twistGlobalSections ((schemeSheafGradedAlgebra E hqc).grading W) 1 :=
  degreeSection ((schemeSheafGradedAlgebra E hqc).grading W) 1
    ⟨DirectSum.of ((schemeSheafGradedAlgebra E hqc).sectionPieces W) 1 (chartPiece E hqc hW m),
      (schemeSheafGradedAlgebra E hqc).of_mem_grading W (chartPiece E hqc hW m)⟩

/-- The morphism `E ⟶ Sym¹ E` maps `m` to `chartPiece E hqc hW m`. -/
theorem symmetricAlgebraGen_app (m : Γ(E, W)) :
    (Scheme.Modules.symmetricAlgebraGen X E).val.app (op W) m = chartPiece E hqc hW m := by
  refine Eq.trans (congrArg
    (fun z ↦ ((PresheafOfModules.symPowIntGradedAlgebra E.val).sheafifyGen
        (𝟙 X.ringCatSheaf.obj) (PresheafOfModules.symPowIntGen E.val)).val.app (op W) z)
    (PresheafOfModules.sheafifyCounitIso_inv_apply (𝟙 X.ringCatSheaf.obj) E (op W) m)) ?_
  exact (PresheafOfModules.symPowIntGradedAlgebra E.val).sheafifyGen_unit
    (𝟙 X.ringCatSheaf.obj) (PresheafOfModules.symPowIntGen E.val) (op W) m

omit [E.IsQuasicoherent] in
/-- On the chart over `W`, the morphism `π^* Sym¹ E ⟶ 𝒪(1)` maps the pullback of a section `a` to
the section of `𝒪(1)` given by `a`. -/
theorem mapSection_degreeSection_tautologicalTwistMap
    (a : (schemeSheafGradedAlgebra E hqc).sectionPieces W 1) :
    (projectiveBundleTwistData E hqc).chartData.mapSection W hW ((1 : ℕ) : ℤ) ⊤
        (degreeSection ((schemeSheafGradedAlgebra E hqc).grading W) 1
          ⟨DirectSum.of ((schemeSheafGradedAlgebra E hqc).sectionPieces W) 1 a,
            (schemeSheafGradedAlgebra E hqc).of_mem_grading W a⟩) =
      ((projectiveBundleTwistData E hqc).chartData.chart_range W hW).symm ▸
        ((DCAG.ProjectiveBundleSplitting.tautologicalTwistMap E hqc 1).val.app
            (op ((relativeProj (schemeSheafGradedAlgebra E hqc)).toBase ⁻¹ᵁ W))
          (DCAG.AlgebraicGeometry.RelativeProjDegreeOne.unitSection
            (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase
            ((schemeSheafGradedAlgebra E hqc).piece ((1 : ℕ) : ℤ)) W a)) :=
  ((projectiveBundleTwistData E hqc).ψ_chart W hW 1 a).trans
    (congrArg (fun z ↦ ((projectiveBundleTwistData E hqc).chartData.chart_range W hW).symm ▸ z)
      (DCAG.AlgebraicGeometry.RelativeProjDegreeOne.app_homEquiv_symm
          (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase
          ((projectiveBundleTwistData E hqc).ψ 1) W a).symm)

omit [E.IsQuasicoherent] in
/-- The chart of the projective bundle over `W` maps into the inverse image of `W`. -/
theorem top_le_chart_preimage :
    (⊤ : (AlgebraicGeometry.Proj ((schemeSheafGradedAlgebra E hqc).grading W)).Opens) ≤
      (relativeProj (schemeSheafGradedAlgebra E hqc)).chart W hW ⁻¹ᵁ
        ((relativeProj (schemeSheafGradedAlgebra E hqc)).toBase ⁻¹ᵁ W) := by
  rw [← Scheme.Hom.comp_preimage,
    DCAG.AlgebraicGeometry.RelativeProjMapDomain.chart_comp_toBase,
    Scheme.Hom.comp_preimage, W.ι_preimage_self, Scheme.Hom.preimage_top]

/-- On the chart over `W`, the tautological map `π^*E ⟶ 𝒪(1)` maps the pullback of `m` to the
section of `𝒪(1)` given by `m`. -/
@[ega "II 4.1.5" "Identification of α₁♯"]
theorem mapSection_degreeSection_tautologicalMap (m : Γ(E, W)) :
    (projectiveBundleTwistData E hqc).chartData.mapSection W hW ((1 : ℕ) : ℤ) ⊤
        (degreeSection ((schemeSheafGradedAlgebra E hqc).grading W) 1
          ⟨DirectSum.of ((schemeSheafGradedAlgebra E hqc).sectionPieces W) 1
              (chartPiece E hqc hW m),
            (schemeSheafGradedAlgebra E hqc).of_mem_grading W (chartPiece E hqc hW m)⟩) =
      ((projectiveBundleTwistData E hqc).chartData.chart_range W hW).symm ▸
        ((DCAG.ProjectiveBundleSplitting.tautologicalMap E hqc).val.app
            (op ((relativeProj (schemeSheafGradedAlgebra E hqc)).toBase ⁻¹ᵁ W))
          (DCAG.AlgebraicGeometry.RelativeProjDegreeOne.unitSection
            (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase E W m)) :=
  (mapSection_degreeSection_tautologicalTwistMap E hqc hW (chartPiece E hqc hW m)).trans
    (congrArg (fun z ↦ ((projectiveBundleTwistData E hqc).chartData.chart_range W hW).symm ▸ z)
      (congrArg
        (fun z : Γ((Scheme.Modules.pullback
              (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase).obj
            ((schemeSheafGradedAlgebra E hqc).piece ((1 : ℕ) : ℤ)),
            (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase ⁻¹ᵁ W) ↦
          (DCAG.ProjectiveBundleSplitting.tautologicalTwistMap E hqc 1).val.app
            (op ((relativeProj (schemeSheafGradedAlgebra E hqc)).toBase ⁻¹ᵁ W)) z)
        (((Scheme.Modules.unit_app_val_app_naturality
            (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase
            (Scheme.Modules.symmetricAlgebraGen X E) W m).trans
          (congrArg
            (DCAG.AlgebraicGeometry.RelativeProjDegreeOne.unitSection
              (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase
              ((schemeSheafGradedAlgebra E hqc).piece ((1 : ℕ) : ℤ)) W)
            (symmetricAlgebraGen_app E hqc hW m))).symm)))

/-! ### The twisting sheaf on the chart -/

/-- The transport of a section along an equality of opens is its restriction. -/
private theorem eqRec_eq_map {Y : Scheme.{u}} (M : Y.Modules) {U₁ U₂ : Y.Opens} (e : U₁ = U₂)
    (x : Γ(M, U₂)) : (e ▸ x : Γ(M, U₁)) = M.val.map (homOfLE e.le).op x := by
  subst e
  exact (PresheafOfModules.map_id_apply M.val _ x).symm

omit [E.IsQuasicoherent] in
/-- The isomorphism `chartTwistIso` on global sections, as a composite. -/
private theorem chartTwistIso_hom_app
    (s : Γ((Scheme.Modules.pullback
      ((relativeProj (schemeSheafGradedAlgebra E hqc)).chart W hW)).obj
        (DCAG.ProjectiveBundleSplitting.tautologicalTwist E hqc), ⊤)) :
    (DCAG.ProjectiveBundle.chartTwistIso E hqc hW).hom.val.app (op ⊤) s =
      ((projectiveBundleTwistData E hqc).chartData.chartIso W hW ((1 : ℕ) : ℤ)).hom.val.app
        (op ⊤) (((Scheme.Modules.restrictFunctorIsoPullback
            ((relativeProj (schemeSheafGradedAlgebra E hqc)).chart W hW)).inv.app
          (DCAG.ProjectiveBundleSplitting.tautologicalTwist E hqc)).val.app (op ⊤) s) :=
  rfl

/-- The isomorphism between the pullback of the twisting sheaf to the chart over `W` and `𝒪(1)` maps
the image of `m` under the tautological map to `chartDegreeOneSection E hqc hW m`. -/
theorem projectiveBundle_chartTwistIso_hom_pullbackSection (m : Γ(E, W)) :
    (DCAG.ProjectiveBundle.chartTwistIso E hqc hW).hom.val.app (op ⊤)
        (Scheme.Modules.pullbackSection
          ((relativeProj (schemeSheafGradedAlgebra E hqc)).chart W hW)
          (DCAG.ProjectiveBundleSplitting.tautologicalTwist E hqc)
          ((relativeProj (schemeSheafGradedAlgebra E hqc)).toBase ⁻¹ᵁ W) ⊤
          (top_le_chart_preimage E hqc hW)
          ((DCAG.ProjectiveBundleSplitting.tautologicalMap E hqc).val.app
            (op ((relativeProj (schemeSheafGradedAlgebra E hqc)).toBase ⁻¹ᵁ W))
            (DCAG.AlgebraicGeometry.RelativeProjDegreeOne.unitSection
              (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase E W m))) =
      chartDegreeOneSection E hqc hW m := by
  have hrange := (projectiveBundleTwistData E hqc).chartData.chart_range W hW
  have hstrip : (projectiveBundleTwistData E hqc).chartData.mapSection W hW ((1 : ℕ) : ℤ) ⊤
      (chartDegreeOneSection E hqc hW m) =
      ((projectiveBundleTwistData E hqc).chartData.chartIso W hW ((1 : ℕ) : ℤ)).inv.val.app
        (op ⊤) (chartDegreeOneSection E hqc hW m) :=
    DCAG.AlgebraicGeometry.ModuleLimits.restrictAppIso_hom_apply _ _ _ _
  refine (chartTwistIso_hom_app E hqc hW _).trans (Eq.trans (congrArg
    (fun z ↦ ((projectiveBundleTwistData E hqc).chartData.chartIso W hW
        ((1 : ℕ) : ℤ)).hom.val.app (op ⊤) z)
    ((Scheme.Modules.restrictFunctorIsoPullback_inv_pullbackSection
      ((relativeProj (schemeSheafGradedAlgebra E hqc)).chart W hW)
      (DCAG.ProjectiveBundleSplitting.tautologicalTwist E hqc)
      ((relativeProj (schemeSheafGradedAlgebra E hqc)).toBase ⁻¹ᵁ W) ⊤
      (top_le_chart_preimage E hqc hW) hrange.le _).trans
      ((hstrip.symm.trans (mapSection_degreeSection_tautologicalMap E hqc hW m)).trans
        (eqRec_eq_map (DCAG.ProjectiveBundleSplitting.tautologicalTwist E hqc) hrange _)).symm)) ?_)
  exact DCAG.AlgebraicGeometry.RelativeProjDegreeOne.iso_inv_hom_app
    ((projectiveBundleTwistData E hqc).chartData.chartIso W hW ((1 : ℕ) : ℤ)).symm (op ⊤) _

/-! ### The section in terms of the symmetric algebra -/

/-- The section `chartDegreeOneSection E hqc hW m` is given by the image of `m` under `E ⟶ Sym¹ E`.
-/
theorem chartDegreeOneSection_eq_degreeSection (m : Γ(E, W)) :
    chartDegreeOneSection E hqc hW m =
      degreeSection ((schemeSheafGradedAlgebra E hqc).grading W) 1
        ⟨DirectSum.of ((schemeSheafGradedAlgebra E hqc).sectionPieces W) 1
            ((Scheme.Modules.symmetricAlgebraGen X E).val.app (op W) m),
          (schemeSheafGradedAlgebra E hqc).of_mem_grading W _⟩ :=
  congrArg (degreeSection ((schemeSheafGradedAlgebra E hqc).grading W) 1)
    (Subtype.ext
      (congrArg (DirectSum.of ((schemeSheafGradedAlgebra E hqc).sectionPieces W) 1)
        (symmetricAlgebraGen_app E hqc hW m).symm))

end DCAG.ProjectiveBundleConormal

end
