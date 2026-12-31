/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeVeryAmpleTwist/DegreeOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Chart
public import SchemeTheory.ConstructionsOfSchemes.NestedCocycleTail.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.TwistSectionOn
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCocycle.Pointwise
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistPowers.Clause
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.GluedTwistOne
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.Basic

/-!
# Relatively very ample modules

Let `ℰ` be a quasi-coherent module on a scheme `S` and `p : 𝐏(ℰ) ⟶ S` its projective bundle.

## Main definitions

* `DCAG.VeryAmpleTwist.twistOne`: the twist `𝒪(1)` on `𝐏(ℰ)`.
* `DCAG.VeryAmpleTwist.IsRelativelyVeryAmple`: an invertible module `ℒ` on `X` is very ample
  relative to `X ⟶ S` if `ℒ ≅ i^* 𝒪(1)` for an immersion `i : X ⟶ 𝐏(ℰ)` over `S`.

## Main results

* `DCAG.VeryAmpleTwist.isInvertibleModule_twistOne`: `𝒪(1)` is invertible.
* `DCAG.VeryAmpleTwist.isBasisNonvanishing_twistOne`: over an affine open of `S`, the opens where a
  global section of a positive power of `𝒪(1)` generates form a basis of the topology.

## References

* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
* [Stacks Project, Tag 01VM](https://stacks.math.columbia.edu/tag/01VM)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open RingedSpaceModuleAdjunction
open DCAG.Ample
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists
open DCAG.AlgebraicGeometry
open DCAG.AlgebraicGeometry.ChartTransRelativeProj
open DCAG.RelativeVeryAmpleTwist

universe u

namespace DCAG.VeryAmpleTwist

variable {S : Scheme.{u}}

/-! ### Glued twists -/

/-- Over an affine open `U` of `S` the glued twist of degree `n` restricts to the twist `𝒪(n)` of
`Proj Γ(U, 𝒜)`. -/
def gluedChartIso (A : SheafGradedAlgebra S) (n : ℤ) (U : S.Opens) (hU : IsAffineOpen U) :
    Scheme.Modules.restrict (gluedTwist A n) ((relativeProj A).chart U hU) ≅
      twistingSheaf (A.grading U) n :=
  ChartTransRelativeProj.chartIso A n ⟨U, hU⟩
    (hchart := RelativeProjTwistGlue.isOpenImmersion_chart (relativeProj A) U hU)

/-- Let `𝒜` be a graded algebra that is generated in degree one over affine opens. A module on
`Proj_S(𝒜)` that restricts to `𝒪(n)` on `Proj Γ(U, 𝒜)` for every affine open `U` is invertible. -/
theorem isInvertibleModule_of_chartIso {A : SheafGradedAlgebra S}
    (M : (relativeProj A).scheme.Modules) (n : ℤ)
    (e : ∀ (U : S.Opens) (hU : IsAffineOpen U),
      Scheme.Modules.restrict M ((relativeProj A).chart U hU) ≅ twistingSheaf (A.grading U) n)
    (hgen : ∀ U : S.Opens, IsAffineOpen U →
      Algebra.adjoin (A.grading U 0) ((A.grading U 1 : Set (A.sectionRing U))) = ⊤) :
    IsInvertibleModule (relativeProj A).scheme M := by
  refine TwistMapsInvertible.isInvertibleModule_of_forall_exists_isoUnit_openImmersion M
    fun x ↦ ?_
  obtain ⟨U, hxU⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((RelativeProjTwistGlue.iSup_toBase_preimage_eq_top (relativeProj A)).ge
      (TopologicalSpace.Opens.mem_top x))
  have hoi : IsOpenImmersion ((relativeProj A).chart U.1 U.2) :=
    RelativeProjTwistGlue.isOpenImmersion_chart (relativeProj A) U.1 U.2
  have hrange : x ∈ ((relativeProj A).chart U.1 U.2).opensRange := by
    rw [← Scheme.Hom.image_top_eq_opensRange,
      RelativeProjTwistGlue.chart_image_top (relativeProj A) U.1 U.2]
    exact hxU
  obtain ⟨y, hy⟩ := hrange
  obtain ⟨V, hyV, ⟨eV⟩⟩ := TwistMapsInvertible.exists_mem_restrict_isoUnit_twistingSheaf_of_adjoin
    (A.grading U.1) (hgen U.1 U.2) n y
  refine ⟨V.toScheme, V.ι ≫ (relativeProj A).chart U.1 U.2, inferInstance,
    ⟨⟨y, hyV⟩, hy⟩, ⟨?_⟩⟩
  exact (Scheme.Modules.restrictFunctorComp V.ι ((relativeProj A).chart U.1 U.2)).app M ≪≫
    (Scheme.Modules.restrictFunctor V.ι).mapIso (e U.1 U.2) ≪≫ eV

/-! ### The twist `𝒪(1)` on a projective bundle -/

/-- The twist `𝒪(1)` on the projective bundle `𝐏(ℰ)`. -/
abbrev twistOne (E : S.Modules) [E.IsQuasicoherent] :
    (relativeProj (symAlgebra E)).scheme.Modules :=
  DCAG.SymGraded.gluedTwistOne E
    (DCAG.SymGraded.isQuasicoherentPieces_of_isQuasicoherent E)

/-- Over an affine open `U` of `S` the module `𝒪(1)` on `𝐏(ℰ)` restricts to the twist `𝒪(1)` of
`Proj Γ(U, Sym(ℰ))`. -/
def twistOneChartIso (E : S.Modules) [E.IsQuasicoherent] (U : S.Opens) (hU : IsAffineOpen U) :
    Scheme.Modules.restrict (twistOne E) ((relativeProj (symAlgebra E)).chart U hU) ≅
      twistingSheaf ((symAlgebra E).grading U) 1 :=
  gluedChartIso (symAlgebra E) 1 U hU

/-- The module `𝒪(1)` on `𝐏(ℰ)` is invertible. -/
instance isInvertibleModule_twistOne (E : S.Modules) [E.IsQuasicoherent] :
    IsInvertibleModule (relativeProj (symAlgebra E)).scheme (twistOne E) :=
  isInvertibleModule_of_chartIso (twistOne E) 1 (twistOneChartIso E) (adjoin_symAlgebra_eq_top E)

/-! ### Relatively very ample modules -/

/-- An invertible `𝒪_X`-module `ℒ` is very ample relative to `f : X ⟶ S` if there are a
quasi-coherent `𝒪_S`-module `ℰ` and an immersion `i : X ⟶ 𝐏(ℰ)` over `S` with `ℒ ≅ i^* 𝒪(1)`
([Stacks, Tag 01VM]). -/
@[stacks 01VM, ega "II 4.4.2"]
def IsRelativelyVeryAmple {X : Scheme.{u}} (f : X ⟶ S) (L : X.Modules)
    [IsInvertibleModule X L] : Prop :=
  ∃ (E : S.Modules) (hE : E.IsQuasicoherent),
    have := hE
    ∃ i : X ⟶ (relativeProj (symAlgebra E)).scheme,
      IsImmersion i ∧ i ≫ (relativeProj (symAlgebra E)).toBase = f ∧
        Nonempty (L ≅ (Scheme.Modules.pullback i).obj (twistOne E))

/-- If `i : X ⟶ 𝐏(ℰ)` is an immersion over `S` and `ℒ ≅ i^* 𝒪(1)`, then `ℒ` is very ample relative
to `f`. -/
theorem isRelativelyVeryAmple_of_immersion {X : Scheme.{u}} (f : X ⟶ S) (L : X.Modules)
    [IsInvertibleModule X L] (E : S.Modules) [hE : E.IsQuasicoherent]
    (i : X ⟶ (relativeProj (symAlgebra E)).scheme) (him : IsImmersion i)
    (hover : i ≫ (relativeProj (symAlgebra E)).toBase = f)
    (e : L ≅ (Scheme.Modules.pullback i).obj (twistOne E)) :
    IsRelativelyVeryAmple f L :=
  ⟨E, hE, i, him, hover, ⟨e⟩⟩

/-- The glued twist of degree one on the preimage of an affine open `V` of `S` corresponds to `𝒪(1)`
on `Proj Γ(V, 𝒜)`. -/
def chartTwistOneIsoPreimage (A : SheafGradedAlgebra S) (V : S.Opens) (hV : IsAffineOpen V) :
    (Scheme.Modules.pullback (RelativeProjTwistQcoh.chartIsoPreimage (A := A) V hV).hom).obj
        (twistingSheaf (A.grading V) 1) ≅
      (Scheme.Modules.pullback ((relativeProj A).toBase ⁻¹ᵁ V).ι).obj (gluedTwist A 1) :=
  letI := RelativeProjTwistGlue.isOpenImmersion_chart (relativeProj A) V hV
  ((Scheme.Modules.restrictFunctorIsoPullback
        (RelativeProjTwistQcoh.chartIsoPreimage (A := A) V hV).hom).app
      (twistingSheaf (A.grading V) 1)).symm ≪≫
    (Scheme.Modules.restrictFunctor
        (RelativeProjTwistQcoh.chartIsoPreimage (A := A) V hV).hom).mapIso
      (gluedChartIso A 1 V hV).symm ≪≫
    AlgebraicGeometry.ProjectiveSpectrum.Proj.restrictIsoOfIsoOver (gluedTwist A 1)
      ((relativeProj A).chart V hV) ((relativeProj A).toBase ⁻¹ᵁ V)
      (RelativeProjTwistQcoh.chartIsoPreimage (A := A) V hV)
      (RelativeProjTwistQcoh.chartIsoPreimage_hom_comp V hV) ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback ((relativeProj A).toBase ⁻¹ᵁ V).ι).app
      (gluedTwist A 1)

/-- Let `𝒜` be a graded algebra on `S` and `V` an affine open of `S` such that `Γ(V, 𝒜)` is
generated in degree one. If an invertible module `ℳ` on `Proj_S(𝒜)` corresponds to `𝒪(1)` on
`Proj Γ(V, 𝒜)`, then the opens `X_s` of `ℳ` on the preimage of `V` form a basis of the topology. -/
theorem isBasisNonvanishing_preimage_of_iso {A : SheafGradedAlgebra S}
    (M : (relativeProj A).scheme.Modules) [IsInvertibleModule (relativeProj A).scheme M]
    (V : S.Opens) (hV : IsAffineOpen V)
    (e : (Scheme.Modules.pullback (RelativeProjTwistQcoh.chartIsoPreimage (A := A) V hV).hom).obj
        (twistingSheaf (A.grading V) 1) ≅
      (Scheme.Modules.pullback ((relativeProj A).toBase ⁻¹ᵁ V).ι).obj M)
    (hgen : Algebra.adjoin (A.grading V 0) ((A.grading V 1 : Set (A.sectionRing V))) = ⊤) :
    letI : IsInvertibleModule ((relativeProj A).toBase ⁻¹ᵁ V).toScheme
        ((modulePullback ((relativeProj A).toBase ⁻¹ᵁ V).ι.toLRSHom.toShHom).obj M) :=
      DCAG.InvertiblePullback.isInvertibleModule_pullback ((relativeProj A).toBase ⁻¹ᵁ V).ι M
    DCAG.AmpleTheory.IsBasisNonvanishing ((relativeProj A).toBase ⁻¹ᵁ V).toScheme
      ((modulePullback ((relativeProj A).toBase ⁻¹ᵁ V).ι.toLRSHom.toShHom).obj M) := by
  have : IsInvertibleModule (AlgebraicGeometry.Proj (A.grading V))
      (twistingSheaf (A.grading V) 1) :=
    TwistMapsInvertible.isInvertibleModule_twistingSheaf_of_adjoin (A.grading V) hgen 1
  have : IsInvertibleModule ((relativeProj A).toBase ⁻¹ᵁ V).toScheme
      ((Scheme.Modules.pullback (RelativeProjTwistQcoh.chartIsoPreimage (A := A) V hV).hom).obj
        (twistingSheaf (A.grading V) 1)) :=
    DCAG.InvertiblePullback.isInvertibleModule_pullback
      (RelativeProjTwistQcoh.chartIsoPreimage (A := A) V hV).hom (twistingSheaf (A.grading V) 1)
  exact ProjectiveChartBasis.isBasisNonvanishing_of_iso e
    (ProjectiveChartBasis.isBasisNonvanishing_pullback_iso
      (RelativeProjTwistQcoh.chartIsoPreimage (A := A) V hV) _
      (ProjTwistPowers.isBasisNonvanishing_twistingSheaf_one (A.grading V) hgen))

/-- For an affine open `V` of `S`, the opens of `p⁻¹V` where a global section of a positive power of
`𝒪(1)` generates form a basis of the topology. -/
theorem isBasisNonvanishing_twistOne (E : S.Modules) [E.IsQuasicoherent] (V : S.Opens)
    (hV : IsAffineOpen V) :
    letI : IsInvertibleModule ((relativeProj (symAlgebra E)).toBase ⁻¹ᵁ V).toScheme
        ((modulePullback ((relativeProj (symAlgebra E)).toBase ⁻¹ᵁ V).ι.toLRSHom.toShHom).obj
          (twistOne E)) :=
      DCAG.InvertiblePullback.isInvertibleModule_pullback _ (twistOne E)
    DCAG.AmpleTheory.IsBasisNonvanishing ((relativeProj (symAlgebra E)).toBase ⁻¹ᵁ V).toScheme
      ((modulePullback ((relativeProj (symAlgebra E)).toBase ⁻¹ᵁ V).ι.toLRSHom.toShHom).obj
        (twistOne E)) :=
  isBasisNonvanishing_preimage_of_iso (twistOne E) V hV
    (chartTwistOneIsoPreimage (symAlgebra E) V hV)
    (adjoin_symAlgebra_eq_top E V hV)

/-! ### Invertibility of pullbacks -/

/-- The pullback of an invertible module along a morphism of schemes is invertible. -/
scoped instance isInvertibleModule_modulesPullback {X Y : Scheme.{u}} (h : X ⟶ Y)
    (M : Y.Modules) [IsInvertibleModule Y M] :
    IsInvertibleModule X ((Scheme.Modules.pullback h).obj M) :=
  DCAG.InvertiblePullback.isInvertibleModule_pullback h M

end DCAG.VeryAmpleTwist
