/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/LocalChartPinning.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.LocalSectionMap
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.TautologicalDatumExists
public import SchemeTheory.Divisors.ProjTwistPinnedChart.Pinning
public import SchemeTheory.Divisors.ProjectiveBundle.TrivializedQuotient
public import SchemeTheory.Divisors.ProjectiveBundleConormal.ChartTransport
public import SchemeTheory.Divisors.SymmetricDehomogenize.Basic

/-!
# The pullback of the twisting sheaf along a local section of a projective bundle

Let `F` be a quasi-coherent module on `X`, `q : F ⟶ L` a morphism, `V` an open of `X` and `e` a
trivialization of `L` over `V`. If `q` is surjective on the sections over `V`, it gives a morphism
`V ⟶ Proj Γ(V, Sym F)`. Let `m₀` be a section of `F` over `V` with `e (q m₀) = 1`. Then the section
of the pullback of `𝒪(1)` given by a section `m` of `F` is `e (q m)` times the one given by `m₀`.

For `V` affine, the pullback of the twisting sheaf of `𝐏(F)` along a morphism that factors through
the chart over `V` is identified with the pullback of the twisting sheaf of `Proj Γ(V, Sym F)`.

## Main definitions

* `DCAG.RelativeProj.localDegreeOne`: the element of degree one of `Γ(V, Sym F)` given by a section
  of `F`.
* `DCAG.RelativeProj.chartFactorisationTwistIso`,
  `DCAG.RelativeProj.chartFactorisationPullbackTwistIso`: the identifications of the twisting
  sheaves.

## Main results

* `DCAG.RelativeProj.localDehomogenize_localDegreeOne`: the value of the dehomogenization in degree
  one.
* `DCAG.RelativeProj.resT_pullbackDegreeSection_localChartMap`: the formula for the section given by
  `m`.
* `DCAG.RelativeProj.preimage_basicOpen_localDegreeOne_eq_top`: the morphism maps into the basic
  open of `m₀`.
* `DCAG.RelativeProj.pullbackCongr_hom_pullbackSection_chartDegreeOneSection`: the identification of
  the twisting sheaves maps the section of the chart given by `m` to the one of `Proj`.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01NA](https://stacks.math.columbia.edu/tag/01NA)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.ProjChartAlphaInstance
open DCAG.AlgebraicGeometry.ProjF1Dehomogenization
open DCAG.AlgebraicGeometry.ProjTwistPinnedChart
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.ProjGlobalSectionsAppTop (resTop)
open DCAG.ProjectiveFromSections (resT)
open DCAG.SymGraded

universe u

namespace DCAG.RelativeProj

variable {X : Scheme.{u}} {F L : X.Modules} [F.IsQuasicoherent] (V : X.Opens) (q : F ⟶ L)
  (e : L.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V))

/-- The element of degree one of `Γ(V, Sym F)` given by a section of `F` over `V`. -/
public def localDegreeOne (m : Γ(F, V)) :
    (schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V 1 :=
  ⟨DirectSum.of ((schemeSheafGradedAlgebra F
      (isQuasicoherentPieces_of_isQuasicoherent F)).sectionPieces V) 1
      ((symmetricAlgebraGen X F).val.app (op V) m),
    SheafGradedAlgebra.of_mem_grading _ V _⟩

/-- The dehomogenization of the element of degree one given by `m` is `e (q m)`. -/
public theorem localDehomogenize_localDegreeOne (m : Γ(F, V)) :
    localDehomogenize V q e (localDegreeOne V m).1 =
      preimageSelfTopRingHom V
        (ofPushforwardUnit V.ι ((trivializedQuotientHom V q e).val.app (op V) m)) :=
  DCAG.SymmetricDehomogenize.dehomogenize_of_one V.ι F (trivializedQuotientHom V q e) V
    (preimageSelfTopRingHom V) (isQuasicoherentPieces_of_isQuasicoherent F) m

/-- If `e (q m₀) = 1`, then the dehomogenization of the element of degree one given by `m₀` is `1`.
-/
public theorem localDehomogenize_localDegreeOne_eq_one {m₀ : Γ(F, V)}
    (hm₀ : ofPushforwardUnit V.ι ((trivializedQuotientHom V q e).val.app (op V) m₀) = 1) :
    localDehomogenize V q e (localDegreeOne V m₀).1 = 1 :=
  (localDehomogenize_localDegreeOne V q e m₀).trans
    ((congrArg (preimageSelfTopRingHom V) hm₀).trans (map_one (preimageSelfTopRingHom V)))

/-- Let `e (q m₀) = 1`. On every open `W` of `V`, the pullback to `V` of the section of `𝒪(1)` given
by `m` is `e (q m)` times the one given by `m₀`. -/
public theorem resT_pullbackDegreeSection_localChartMap
    (hq : Function.Surjective (q.val.app (op V))) {m₀ : Γ(F, V)}
    (hm₀ : ofPushforwardUnit V.ι ((trivializedQuotientHom V q e).val.app (op V) m₀) = 1)
    (hg : localChartMap V q e hq ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
        ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
        (localDegreeOne V m₀).1 = ⊤)
    (m : Γ(F, V)) (W : V.toScheme.Opens) :
    resT W (pullbackDegreeSection _
        (chartFactor _ (localDegreeOne V m₀).2 (localChartMap V q e hq) hg)
        (localDegreeOne V m))
      = resTop W (preimageSelfTopRingHom V
            (ofPushforwardUnit V.ι ((trivializedQuotientHom V q e).val.app (op V) m)))
        • resT W (pullbackDegreeSection _
            (chartFactor _ (localDegreeOne V m₀).2 (localChartMap V q e hq) hg)
            (localDegreeOne V m₀)) := by
  refine Eq.trans
    (resT_pullbackDegreeSection_eq_app_smul _ (localDehomogenize V q e)
      (map_irrelevant_localDehomogenize_eq_top V q e hq) Nat.one_pos (localDegreeOne V m₀)
      (localDegreeOne V m) (localDehomogenize_localDegreeOne_eq_one V q e hm₀) rfl hg W) ?_
  exact congrArg (fun z ↦ z • _) (congrArg (resTop W) (localDehomogenize_localDegreeOne V q e m))

/-- If `e (q m₀) = 1`, then the morphism `V ⟶ Proj Γ(V, Sym F)` maps into the basic open of the
element given by `m₀`. -/
public theorem preimage_basicOpen_localDegreeOne_eq_top
    (hq : Function.Surjective (q.val.app (op V))) {m₀ : Γ(F, V)}
    (hm₀ : ofPushforwardUnit V.ι ((trivializedQuotientHom V q e).val.app (op V) m₀) = 1) :
    localChartMap V q e hq ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
        ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
        (localDegreeOne V m₀).1 = ⊤ := by
  refine (AlgebraicGeometry.Proj.fromOfGlobalSections_preimage_basicOpen _
    (localDehomogenize V q e) (map_irrelevant_localDehomogenize_eq_top V q e hq) Nat.one_pos
    (localDegreeOne V m₀).2).trans ?_
  rw [localDehomogenize_localDegreeOne_eq_one V q e hm₀]
  exact V.toScheme.basicOpen_of_isUnit isUnit_one

/-! ### The twist comparison at the local chart -/

/-- The local section of `𝐏(F)` over `V` is the morphism to the chart followed by the chart. -/
public theorem localSection_comp_bundlePresentationIso_inv (hV : IsAffineOpen V)
    (hq : Function.Surjective (q.val.app (op V))) :
    localSection V q e hV hq ≫ (bundlePresentationIso F).inv =
      localChartMap V q e hq ≫ (symGradedBundle F).chart V hV := by
  rw [localSection, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Let `g : Y ⟶ 𝐏(F)` factor through the chart over an affine open `V` as `h : Y ⟶ Proj Γ(V, Sym
F)`. The pullback of the twisting sheaf of `𝐏(F)` along `g` is that of `𝒪(1)` along `h`. -/
public def chartFactorisationTwistIso {Y : Scheme.{u}} (hV : IsAffineOpen V)
    (g : Y ⟶ projectiveBundle X F)
    (h : Y ⟶ AlgebraicGeometry.Proj
      ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V))
    (hgh : g ≫ (bundlePresentationIso F).inv = h ≫ (symGradedBundle F).chart V hV) :
    (Scheme.Modules.pullback g).obj (tautologicalDatumTwist F) ≅
      (Scheme.Modules.pullback h).obj
        (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
          ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
          1) :=
  (Scheme.Modules.pullbackComp g (bundlePresentationIso F).inv).app _ ≪≫
    (Scheme.Modules.pullbackCongr hgh).app _ ≪≫
    ((Scheme.Modules.pullbackComp h ((symGradedBundle F).chart V hV)).app _).symm ≪≫
    (Scheme.Modules.pullback h).mapIso
      (DCAG.ProjectiveBundle.chartTwistIso F
        (isQuasicoherentPieces_of_isQuasicoherent F) hV)

/-- The isomorphism `chartFactorisationTwistIso` with values in the pullback along the factorization
of `h` through the basic open of `m₀`. -/
public def chartFactorisationPullbackTwistIso {Y : Scheme.{u}} (hV : IsAffineOpen V)
    (g : Y ⟶ projectiveBundle X F)
    (h : Y ⟶ AlgebraicGeometry.Proj
      ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V))
    (hgh : g ≫ (bundlePresentationIso F).inv = h ≫ (symGradedBundle F).chart V hV)
    {m₀ : Γ(F, V)}
    (hg : h ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
        ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
        (localDegreeOne V m₀).1 = ⊤) :
    (Scheme.Modules.pullback g).obj (tautologicalDatumTwist F) ≅
      pullbackTwist _ (chartFactor _ (localDegreeOne V m₀).2 h hg) 1 :=
  chartFactorisationTwistIso V hV g h hgh ≪≫
    (Scheme.Modules.pullbackCongr
      (toProj_chartFactor _ (localDegreeOne V m₀).2 h hg).symm).app _

/-! ### The sections of degree one on the chart -/

/-- The section of `𝒪(1)` on the chart given by `m` is the one of the element `localDegreeOne V m`.
-/
public theorem chartDegreeOneSection_eq_degreeSection_localDegreeOne (hV : IsAffineOpen V)
    (m : Γ(F, V)) :
    DCAG.ProjectiveBundleConormal.chartDegreeOneSection F
          (isQuasicoherentPieces_of_isQuasicoherent F) hV m =
      AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection
        ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V) 1
        (localDegreeOne V m) :=
  DCAG.ProjectiveBundleConormal.chartDegreeOneSection_eq_degreeSection F
    (isQuasicoherentPieces_of_isQuasicoherent F) hV m

/-- The isomorphism between the pullbacks of `𝒪(1)` along `h` and along its factorization through
the basic open of `m₀` maps the pullback of the section given by `m` to the pullback of the section
of `localDegreeOne V m`. -/
public theorem pullbackCongr_hom_pullbackSection_chartDegreeOneSection {Y : Scheme.{u}}
    (hV : IsAffineOpen V)
    (h : Y ⟶ AlgebraicGeometry.Proj
      ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V))
    {m₀ : Γ(F, V)}
    (hg : h ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
        ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
        (localDegreeOne V m₀).1 = ⊤)
    (m : Γ(F, V)) (W : Y.Opens) (hW : W ≤ h ⁻¹ᵁ ⊤)
    (hW' : W ≤ toProj _ (chartFactor _ (localDegreeOne V m₀).2 h hg) ⁻¹ᵁ ⊤) :
    ((Scheme.Modules.pullbackCongr
            (toProj_chartFactor _ (localDegreeOne V m₀).2 h hg).symm).hom.app
          (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
            ((schemeSheafGradedAlgebra F
              (isQuasicoherentPieces_of_isQuasicoherent F)).grading V) 1)).val.app (op W)
        (Scheme.Modules.pullbackSection h _ ⊤ W hW
          (DCAG.ProjectiveBundleConormal.chartDegreeOneSection F
            (isQuasicoherentPieces_of_isQuasicoherent F) hV m))
      = Scheme.Modules.pullbackSection
          (toProj _ (chartFactor _ (localDegreeOne V m₀).2 h hg))
          (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
            ((schemeSheafGradedAlgebra F
              (isQuasicoherentPieces_of_isQuasicoherent F)).grading V) 1) ⊤ W hW'
          (AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection
            ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
            1 (localDegreeOne V m)) :=
  (congrArg
      (fun z ↦ ((Scheme.Modules.pullbackCongr
            (toProj_chartFactor _ (localDegreeOne V m₀).2 h hg).symm).hom.app _).val.app (op W)
        (Scheme.Modules.pullbackSection h _ ⊤ W hW z))
      (chartDegreeOneSection_eq_degreeSection_localDegreeOne V hV m)).trans
    (Scheme.Modules.pullbackSection_congr
      (toProj_chartFactor _ (localDegreeOne V m₀).2 h hg).symm _ ⊤ W hW hW' _)

end DCAG.RelativeProj

end
