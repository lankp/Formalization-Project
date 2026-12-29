/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundleConormal/ChartTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.AffineRestrictTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.AffineTwistSections
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistSectionRing
public import SchemeTheory.ConstructionsOfSchemes.ProjModelStructureMap.BaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Comparison
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ChartGamma
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.DegreeOneCover
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjDegreeOne.Epi
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistPowers.Clause
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.Nonvanishing
public import SchemeTheory.Schemes.PullbackSections.Affine
public import SchemeTheory.LimitsOfSchemes.CanonicalRestriction
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The chart of a projective bundle over an affine open, with the tautological map

Let `X` be a scheme, `ℰ` a quasi-coherent `𝒪_X`-module and `W ⊆ X` an affine open. Write
`A = Γ(X, W)` and `M = Γ(ℰ, W)`. This file identifies the part of the projective bundle
`π : 𝐏(ℰ) ⟶ X` lying over `W` with the **absolute** projective spectrum
`Proj(Sym_A M)`, and carries the tautological map `u : π^*ℰ ⟶ 𝒪_{𝐏(ℰ)}(1)` across that
identification to the canonical degree-one section map `SymmetricAlgebra.toTwistSections`.

## The presentation

Everything is stated at the `DCAG.SymGraded.schemeSheafGradedAlgebra` presentation of the
bundle, i.e. at `relativeProj (schemeSheafGradedAlgebra E hqc)`, and **not** at
`DCAG.RelativeProj.projectiveBundle`. That is where `Sym(ℰ)`'s twist datum
`DCAG.SymGraded.projectiveBundleTwistData` and the tautological map
`DCAG.ProjectiveBundleSplitting.tautologicalMap` live, so no transport along
`AlgebraicGeometry.projectiveBundlePresentationsAgree` appears anywhere below; a caller holding
the `DCAG.RelativeProj.Situation` presentation transports once, at the end, rather than at
every step of the twist computation.

## The route

The chart of the relative `Proj` over `W` is `Proj` of the graded ring of sections
`Γ(W, Sym(ℰ))`, and `DCAG.SymGraded.AffinePieces.symSectionRingEquiv` identifies that graded
ring with `Sym_A(M)`. So the chart is already the absolute `Proj(Sym_A M)`, up to the
`AlgebraicGeometry.Proj.map` of that graded isomorphism, which is an isomorphism by
`AlgebraicGeometry.Proj.isIso_map`. The twist travels with it: on the chart the degree-one twist
is the absolute twisting sheaf by `DCAG.ProjectiveBundle.chartTwistIso`, and the remaining
comparison across `Proj.map` is `DCAG.ProjTwistComparison.twistMap`, invertible because a
graded isomorphism is a degreewise localization away from `1`.

On sections the computation is three existing equations and no new mathematics:
`DCAG.AlgebraicGeometry.RelativeProjDegreeOne.app_homEquiv_symm` (the transpose of `ψ₁`
evaluated at a pulled-back section is `ψ₁` of that section),
`DCAG.AlgebraicGeometry.RelativeProjTwists.TwistData.ψ_chart` (the chart identification carries
the absolute degree-one section to `ψ₁`), and
`DCAG.ProjTwistComparison.twistMap_degreeSection` (the twist comparison carries a degree-one
section to the degree-one section of the image).

## Main results

* `DCAG.ProjectiveBundleConormal.mapSection_degreeSection_tautologicalMap` and
  `twistMap_degreeSection_chartPiece`, combined in
  `exists_chartDegreeOneSection_tautologicalMap_toTwistSections`: **the tautological map, read on
  the chart over `W`, is the canonical degree-one section map of `Sym_A(M)`.**
* `DCAG.ProjectiveBundleConormal.projectiveBundle_chartTwistIso_hom_pullbackSection` and
  `chartTwistIso_hom_pullbackSection`: the same statement **on sections**, first across the
  chart's own twist comparison and then across `chartTwistIso`, where the value of the
  tautological map at `m` becomes `SymmetricAlgebra.toTwistSections Γ(X, W) Γ(E, W) m`.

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

/-! ### `Proj(Sym_A M)` is the chart over `W` -/

/-- The chart of `𝐏(ℰ)` over `W` is an open immersion. -/
instance isOpenImmersion_relativeProjChart :
    IsOpenImmersion ((relativeProj (schemeSheafGradedAlgebra E hqc)).chart W hW) :=
  (projectiveBundleTwistData E hqc).chartData.chart_isOpenImmersion W hW

/-! ### The tautological map on the chart -/

/-- **The degree-one section of `Sym(ℰ)` over `W` attached to `m : Γ(ℰ, W)`**: the sheafification
unit applied to `m` read as a degree-one element of `Sym_{Γ(X, W)}(Γ(ℰ, W))`. It is
`DCAG.SymGraded.unitSection E W hqc 1 (SymmetricAlgebra.toGradingOne _ _ m)`, spelled through
`DCAG.SymGraded.AffinePieces.pieceSectionsEquiv` so that
`DCAG.SymGraded.AffinePieces.symSectionRingEquiv_of` applies to it on the nose. -/
def chartPiece (m : Γ(E, W)) : (schemeSheafGradedAlgebra E hqc).sectionPieces W 1 :=
  AffinePieces.pieceSectionsEquiv E hW ((1 : ℕ) : ℤ)
    (SymmetricAlgebra.toGradingOne Γ(X, W) Γ(E, W) m)

/-- **The absolute degree-one global section of `𝒪(1)` on the chart over `W` attached to
`m : Γ(ℰ, W)`**: the section of `DCAG.AlgebraicGeometry.ProjTwistSections.degreeSection`
attached to the degree-one homogeneous element `chartPiece E hqc hW m` of `Γ(W, Sym(ℰ))`. -/
def chartDegreeOneSection (m : Γ(E, W)) :
    twistGlobalSections ((schemeSheafGradedAlgebra E hqc).grading W) 1 :=
  degreeSection ((schemeSheafGradedAlgebra E hqc).grading W) 1
    ⟨DirectSum.of ((schemeSheafGradedAlgebra E hqc).sectionPieces W) 1 (chartPiece E hqc hW m),
      (schemeSheafGradedAlgebra E hqc).of_mem_grading W (chartPiece E hqc hW m)⟩

/-- **The degree-one generator `ℰ ⟶ Sym¹(ℰ)` sends a section `m` over `W` to the degree-one
section `chartPiece` attached to `m`.**

The generator is the sheafified sectionwise generator precomposed with the inverse of the
counit isomorphism of the sheafification; that inverse *is* the sheafification unit on local
sections (`PresheafOfModules.sheafifyCounitIso_inv_apply`), and
`DCAG.GradedAlgebra.sheafifyGen_unit` then says the sheafified generator agrees with the
sectionwise one on unit images. The sectionwise generator is `SymmetricAlgebra.ι`, which is what
`SymmetricAlgebra.toGradingOne` is. -/
theorem symmetricAlgebraGen_app (m : Γ(E, W)) :
    (Scheme.Modules.symmetricAlgebraGen X E).val.app (op W) m = chartPiece E hqc hW m := by
  refine Eq.trans (congrArg
    (fun z => ((PresheafOfModules.symPowIntGradedAlgebra E.val).sheafifyGen
        (𝟙 X.ringCatSheaf.obj) (PresheafOfModules.symPowIntGen E.val)).val.app (op W) z)
    (PresheafOfModules.sheafifyCounitIso_inv_apply (𝟙 X.ringCatSheaf.obj) E (op W) m)) ?_
  exact (PresheafOfModules.symPowIntGradedAlgebra E.val).sheafifyGen_unit
    (𝟙 X.ringCatSheaf.obj) (PresheafOfModules.symPowIntGen E.val) (op W) m

omit [E.IsQuasicoherent] in
/-- **The chart identification of the twist datum carries the absolute degree-one section
attached to a section `a` of `Sym¹(ℰ)` over `W` to the value at `a` of the degree-one
tautological twist map `π^*Sym¹(ℰ) ⟶ 𝒪_{𝐏(ℰ)}(1)`.**

Two equations: `DCAG.AlgebraicGeometry.RelativeProjTwists.TwistData.ψ_chart` for the
canonical twist datum of `Sym(ℰ)`, and
`DCAG.AlgebraicGeometry.RelativeProjDegreeOne.app_homEquiv_symm`, which says the transpose of
`ψ₁` evaluated at a pulled-back section is the value of `ψ₁` — the transpose being
`DCAG.ProjectiveBundleSplitting.tautologicalTwistMap` by definition. -/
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
    (congrArg (fun z => ((projectiveBundleTwistData E hqc).chartData.chart_range W hW).symm ▸ z)
      (DCAG.AlgebraicGeometry.RelativeProjDegreeOne.app_homEquiv_symm
          (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase
          ((projectiveBundleTwistData E hqc).ψ 1) W a).symm)

omit [E.IsQuasicoherent] in
/-- **The chart of `𝐏(ℰ)` over `W` lies entirely over `W`**, as the inclusion of opens that
`AlgebraicGeometry.Scheme.Modules.pullbackSection` takes as its hypothesis. -/
theorem top_le_chart_preimage :
    (⊤ : (AlgebraicGeometry.Proj ((schemeSheafGradedAlgebra E hqc).grading W)).Opens) ≤
      (relativeProj (schemeSheafGradedAlgebra E hqc)).chart W hW ⁻¹ᵁ
        ((relativeProj (schemeSheafGradedAlgebra E hqc)).toBase ⁻¹ᵁ W) := by
  rw [← Scheme.Hom.comp_preimage,
    DCAG.AlgebraicGeometry.RelativeProjMapDomain.chart_comp_toBase,
    Scheme.Hom.comp_preimage, W.ι_preimage_self, Scheme.Hom.preimage_top]

/-- **The tautological map `π^*ℰ ⟶ 𝒪_{𝐏(ℰ)}(1)`, read on the chart over `W`, is the absolute
degree-one section attached to `m`.**

Together with `twistMap_degreeSection_chartPiece` — which says that the same absolute degree-one
section is `SymmetricAlgebra.toTwistSections Γ(X, W) Γ(E, W) m` once transported to
`Proj(Sym_A M)` along `chartProjMap` — this is the transport asked for by clause 3 of
[Stacks, Tag 0B3V]: on the chart over `W` the tautological map *is* the canonical degree-one
section map of `Sym_A(M)`, so a section `σ` of `π` whose pullback of `u` is an epimorphism onto
an invertible module feeds the hypothesis of
`DCAG.ProjectiveBundleConormal.preimage_basicOpen_eq_top`.

The extra step over `mapSection_degreeSection_tautologicalTwistMap` is the degree-one generator
`ℰ ⟶ Sym¹(ℰ)` that `DCAG.ProjectiveBundleSplitting.tautologicalMap` is precomposed with:
`AlgebraicGeometry.Scheme.Modules.unit_app_val_app_naturality` carries it across the unit of
`π^* ⊣ π_*` and `symmetricAlgebraGen_app` evaluates it at `m`. -/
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
    (congrArg (fun z => ((projectiveBundleTwistData E hqc).chartData.chart_range W hW).symm ▸ z)
      (congrArg
        (fun z : Γ((Scheme.Modules.pullback
              (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase).obj
            ((schemeSheafGradedAlgebra E hqc).piece ((1 : ℕ) : ℤ)),
            (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase ⁻¹ᵁ W) =>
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

/-! ### The twist comparison on sections -/

/-- **The degree-one twist on the chart over `W`, on sections**: the chart identification of the
canonical twist datum carries the pullback of the value at `m` of the tautological map to the
absolute degree-one section `chartDegreeOneSection`.

`DCAG.ProjectiveBundle.chartTwistIso` is the comparison of the restriction with the pullback
followed by the chart identification, so this is
`AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback_inv_pullbackSection` followed by
`mapSection_degreeSection_tautologicalMap` with the `mapSection` wrapper
(`DCAG.AlgebraicGeometry.ModuleLimits.restrictAppIso_hom_apply`) and the transport along
`ChartData.chart_range` (`RelativeProjDegreeOne.map_eqRec`) removed. -/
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
  have key : ∀ (U₁ U₂ : (relativeProj (schemeSheafGradedAlgebra E hqc)).scheme.Opens)
      (e : U₁ = U₂) (x : Γ(DCAG.ProjectiveBundleSplitting.tautologicalTwist E hqc, U₂)),
      (e ▸ x : Γ(DCAG.ProjectiveBundleSplitting.tautologicalTwist E hqc, U₁)) =
        (DCAG.ProjectiveBundleSplitting.tautologicalTwist E hqc).val.map
          (homOfLE e.le).op x := by
    rintro U₁ U₂ rfl x
    have hid : (homOfLE (le_refl U₁)).op = 𝟙 (op U₁) := Subsingleton.elim _ _
    rw [hid]
    simp
    rfl
  have happ : (DCAG.ProjectiveBundle.chartTwistIso E hqc hW).hom.val.app (op ⊤)
        (Scheme.Modules.pullbackSection
          ((relativeProj (schemeSheafGradedAlgebra E hqc)).chart W hW)
          (DCAG.ProjectiveBundleSplitting.tautologicalTwist E hqc)
          ((relativeProj (schemeSheafGradedAlgebra E hqc)).toBase ⁻¹ᵁ W) ⊤
          (top_le_chart_preimage E hqc hW)
          ((DCAG.ProjectiveBundleSplitting.tautologicalMap E hqc).val.app
            (op ((relativeProj (schemeSheafGradedAlgebra E hqc)).toBase ⁻¹ᵁ W))
            (DCAG.AlgebraicGeometry.RelativeProjDegreeOne.unitSection
              (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase E W m))) =
      ((projectiveBundleTwistData E hqc).chartData.chartIso W hW ((1 : ℕ) : ℤ)).hom.val.app
        (op ⊤)
        (((Scheme.Modules.restrictFunctorIsoPullback
            ((relativeProj (schemeSheafGradedAlgebra E hqc)).chart W hW)).inv.app
          (DCAG.ProjectiveBundleSplitting.tautologicalTwist E hqc)).val.app (op ⊤)
          (Scheme.Modules.pullbackSection
          ((relativeProj (schemeSheafGradedAlgebra E hqc)).chart W hW)
          (DCAG.ProjectiveBundleSplitting.tautologicalTwist E hqc)
          ((relativeProj (schemeSheafGradedAlgebra E hqc)).toBase ⁻¹ᵁ W) ⊤
          (top_le_chart_preimage E hqc hW)
          ((DCAG.ProjectiveBundleSplitting.tautologicalMap E hqc).val.app
            (op ((relativeProj (schemeSheafGradedAlgebra E hqc)).toBase ⁻¹ᵁ W))
            (DCAG.AlgebraicGeometry.RelativeProjDegreeOne.unitSection
              (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase E W m)))) := rfl
  rw [happ, Scheme.Modules.restrictFunctorIsoPullback_inv_pullbackSection
      ((relativeProj (schemeSheafGradedAlgebra E hqc)).chart W hW)
      (DCAG.ProjectiveBundleSplitting.tautologicalTwist E hqc)
      ((relativeProj (schemeSheafGradedAlgebra E hqc)).toBase ⁻¹ᵁ W) ⊤
      (top_le_chart_preimage E hqc hW) hrange.le]
  refine Eq.trans (congrArg
    (fun z => ((projectiveBundleTwistData E hqc).chartData.chartIso W hW
        ((1 : ℕ) : ℤ)).hom.val.app (op ⊤) z)
    (((hstrip.symm.trans (mapSection_degreeSection_tautologicalMap E hqc hW m)).trans
      (key _ _ hrange _)).symm)) ?_
  exact DCAG.AlgebraicGeometry.RelativeProjDegreeOne.iso_inv_hom_app
    ((projectiveBundleTwistData E hqc).chartData.chartIso W hW ((1 : ℕ) : ℤ)).symm (op ⊤) _

/-! ### The chart comparison under a further pullback -/

/-- **`chartDegreeOneSection` is the degree-one section of the image of `m` under the degree-one
generator of `Sym ℰ`.** The chart of `𝐏(ℰ)` over `W` enters `chartDegreeOneSection` only through
`chartPiece`, and `symmetricAlgebraGen_app` says `chartPiece` is the value over `W` of the
generator `ℰ ⟶ Sym¹(ℰ)`. So the section is written in a vocabulary with no `W`-affineness and no
graded comparison in it — which is the spelling
`DCAG.RelativeProj.localDegreeOne` is defined by, and hence the one the pinning match of
`library/SchemeTheory/Divisors/ProjectiveBundle/LocalChartPinning.lean` is stated on. -/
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
