/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjDegreeOne/Epi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjDegreeOneTriv.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjDegreeOne.Chart
public import Preliminaries.ModulesOnSites.Sheaf.StalkEpiMono

/-!
# The twist of degree one on a relative `Proj` is generated in degree one

Let `S` be a scheme, `𝒜` a quasi-coherent graded `𝒪_S`-algebra and `π` the projection of its
relative `Proj` to `S`. The algebra of twists carries maps `ψ_n : 𝒜_n ⟶ π_*𝒪(n)`, with adjoints
`π^*𝒜_n ⟶ 𝒪(n)`. If `𝒜` is generated in degree one, `π^*𝒜₁ ⟶ 𝒪(1)` is an epimorphism: on the
standard open of a section `a₁` of `𝒜₁` in a chart, `𝒪(1)` is free on the section `ψ₁(a₁)`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjDegreeOne.psiTranspose`: the map `π^*𝒜_n ⟶ 𝒪(n)`.
* `DCAG.AlgebraicGeometry.RelativeProjDegreeOne.unitSection`: the pullback of a section along a
  morphism of schemes.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjDegreeOne.epi_psiTranspose`: the map `π^*𝒜₁ ⟶ 𝒪(1)` is an
  epimorphism.
* `DCAG.AlgebraicGeometry.RelativeProjDegreeOne.exists_local_lift`: every section of `𝒪(1)` lifts
  locally.

## References

* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists
open DCAG.AlgebraicGeometry.ProjTwistSections

namespace DCAG.AlgebraicGeometry.RelativeProjDegreeOne

universe u

/-- The restriction of a section transported along an equality of opens is the restriction of the
section. -/
theorem map_eqRec {X : Scheme.{u}} {M : X.Modules} {W₁ W₂ : X.Opens} (e : W₁ = W₂)
    (x : Γ(M, W₂)) {V : X.Opens} (h₁ : V ≤ W₁) (h₂ : V ≤ W₂) :
    M.val.map (homOfLE h₁).op (e ▸ x : Γ(M, W₁)) = M.val.map (homOfLE h₂).op x := by
  subst e
  rfl

/-- The pullback of a section `x` of `M` over `U` along `f : X ⟶ Y`, a section of `f^*M` over
`f⁻¹U`. -/
def unitSection {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) (U : Y.Opens)
    (x : Γ(M, U)) : Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ U) :=
  (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U)) x

/-- Let `ψ : M ⟶ f_*N` be a morphism. Its adjoint `f^*M ⟶ N` sends the pullback of a section `x` of
`M` to `ψ x`. -/
theorem app_homEquiv_symm {X Y : Scheme.{u}} (f : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (ψ : M ⟶ (Scheme.Modules.pushforward f).obj N) (U : Y.Opens) (x : Γ(M, U)) :
    ((((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N).symm ψ).val.app
        (op (f ⁻¹ᵁ U)))
        (unitSection f M U x) =
      (ψ.val.app (op U)) x :=
  congrArg (fun θ : M ⟶ (Scheme.Modules.pushforward f).obj N ↦ (θ.val.app (op U)) x)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N).apply_symm_apply ψ)

variable {S : Scheme.{u}} {A : SheafGradedAlgebra.{u} S}

/-- The map `π^*𝒜_n ⟶ 𝒪(n)` adjoint to `ψ_n : 𝒜_n ⟶ π_*𝒪(n)`. -/
def psiTranspose (D : TwistData A) (n : ℕ) :
    (Scheme.Modules.pullback (relativeProj A).toBase).obj (A.piece (n : ℤ)) ⟶
      D.algebra.piece (n : ℤ) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (relativeProj A).toBase).homEquiv _ _).symm
    (D.ψ n)

/-- Let `V` be an open of the chart over `U` contained in the standard open of a section `a₁` of
`𝒜₁` over `U`. The section of `𝒪(1)` over `V` given by `a₁` corresponds to the restriction of
`ψ₁(a₁)`. -/
theorem mapSection_degreeOneSection (D : TwistData A) (U : S.Opens) (hU : IsAffineOpen U)
    [IsOpenImmersion ((relativeProj A).chart U hU)]
    (a₁ : A.sectionPieces U 1) (V : (AlgebraicGeometry.Proj (A.grading U)).Opens)
    (hV : V ≤ AlgebraicGeometry.Proj.basicOpen (A.grading U)
      (DirectSum.of (A.sectionPieces U) 1 a₁ : A.sectionRing U))
    (h₂ : (relativeProj A).chart U hU ''ᵁ V ≤ (relativeProj A).toBase ⁻¹ᵁ U) :
    D.chartData.mapSection U hU ((1 : ℕ) : ℤ) V
        (DCAG.AlgebraicGeometry.ProjDegreeOneTriv.degreeOneSection (A.grading U)
          (A.of_mem_grading U a₁) hV) =
      (D.algebra.piece ((1 : ℕ) : ℤ)).val.map (homOfLE h₂).op
        ((D.ψ 1).val.app (op U) a₁) := by
  refine Eq.trans ?_ (map_eqRec (D.chartData.chart_range U hU)
    ((D.ψ 1).val.app (op U) a₁)
    (Scheme.Hom.image_mono ((relativeProj A).chart U hU) (le_top : V ≤ ⊤)) h₂)
  refine Eq.trans ?_ (congrArg
    (fun w ↦ (D.algebra.piece ((1 : ℕ) : ℤ)).val.map
      (homOfLE (Scheme.Hom.image_mono ((relativeProj A).chart U hU) (le_top : V ≤ ⊤))).op w)
    (D.ψ_chart U hU 1 a₁))
  exact (mapSection_res D.chartData U hU ((1 : ℕ) : ℤ) (le_top : V ≤ ⊤)
    (degreeSection (A.grading U) 1
      ⟨DirectSum.of (A.sectionPieces U) 1 a₁, A.of_mem_grading U a₁⟩)).symm

/-- A morphism of sheaves of modules commutes with restriction to a smaller open followed by
multiplication by a function on it. -/
theorem app_smul_map {X : Scheme.{u}} {P M : X.Modules} (φ : P ⟶ M)
    {V₁ V₂ : X.Opens} (h : V₂ ≤ V₁) (u : Γ(P, V₁)) (ρ : Γ(X, V₂)) :
    (φ.val.app (op V₂)) ((P.smul ρ).asHom.hom ((P.val.map (homOfLE h).op) u)) =
      (M.smul ρ).asHom.hom ((M.val.map (homOfLE h).op) ((φ.val.app (op V₁)) u)) :=
  ((φ.val.app (op V₂)).hom.map_smul ρ _).trans
    (congrArg (fun w ↦ (M.smul ρ).asHom.hom w)
      (PresheafOfModules.naturality_apply φ.val (homOfLE h).op u))

/-- Let `V` be an open of the chart over `U` contained in the standard open of a section `a₁` of
`𝒜₁` over `U`. Every section of `𝒪(1)` over the image of `V` lifts to `π^*𝒜₁`. -/
private theorem exists_psiTranspose_app_eq (D : TwistData A) (U : S.Opens) (hU : IsAffineOpen U)
    [IsOpenImmersion ((relativeProj A).chart U hU)] (a₁ : A.sectionPieces U 1)
    {V : (AlgebraicGeometry.Proj (A.grading U)).Opens}
    (hV : V ≤ AlgebraicGeometry.Proj.basicOpen (A.grading U)
      (DirectSum.of (A.sectionPieces U) 1 a₁ : A.sectionRing U))
    (t : Γ(D.algebra.piece ((1 : ℕ) : ℤ), (relativeProj A).chart U hU ''ᵁ V)) :
    ∃ s : Γ((Scheme.Modules.pullback (relativeProj A).toBase).obj (A.piece ((1 : ℕ) : ℤ)),
        (relativeProj A).chart U hU ''ᵁ V),
      (psiTranspose D 1).val.app (op ((relativeProj A).chart U hU ''ᵁ V)) s = t := by
  have h₂ : (relativeProj A).chart U hU ''ᵁ V ≤ (relativeProj A).toBase ⁻¹ᵁ U := by
    rw [← D.chartData.chart_range U hU]
    exact Scheme.Hom.image_mono _ le_top
  obtain ⟨b, hb⟩ := mapSection_surjective D.chartData U hU ((1 : ℕ) : ℤ) V t
  obtain ⟨r, hr⟩ := (DCAG.AlgebraicGeometry.ProjDegreeOneTriv.bijective_smul_degreeOneSection
    (A.grading U) (A.of_mem_grading U a₁) (W := V) hV).2 b
  have key := mapSection_degreeOneSection D U hU a₁ V hV h₂
  refine ⟨_, ((app_smul_map (psiTranspose D 1) h₂
    (unitSection (relativeProj A).toBase (A.piece ((1 : ℕ) : ℤ)) U a₁)
    ((((relativeProj A).chart U hU).appIso V).inv r)).trans ?_).trans hb⟩
  refine Eq.trans ?_ (congrArg (D.chartData.mapSection U hU ((1 : ℕ) : ℤ) V) hr)
  refine Eq.trans ?_ (mapSection_smul D.chartData U hU ((1 : ℕ) : ℤ) V r
    (DCAG.AlgebraicGeometry.ProjDegreeOneTriv.degreeOneSection (A.grading U)
      (A.of_mem_grading U a₁) (W := V) hV)).symm
  exact congrArg (fun w ↦ ((show (relativeProj A).scheme.Modules from
        D.algebra.piece ((1 : ℕ) : ℤ)).smul
      ((((relativeProj A).chart U hU).appIso V).inv r)).asHom.hom w)
    ((congrArg (fun w ↦ (D.algebra.piece ((1 : ℕ) : ℤ)).val.map (homOfLE h₂).op w)
      (app_homEquiv_symm (relativeProj A).toBase (D.ψ 1) U a₁)).trans key.symm)

/-- If `𝒜` is generated in degree one, every section of `𝒪(1)` lifts to `π^*𝒜₁` in a neighbourhood
of every point. -/
theorem exists_local_lift (D : TwistData A)
    (hgen : DCAG.AlgebraicGeometry.ProjRepresentsF1.IsGeneratedInDegreeOne A)
    (W : (relativeProj A).scheme.Opens) (t : Γ(D.algebra.piece ((1 : ℕ) : ℤ), W))
    (y : (relativeProj A).scheme) (hy : y ∈ W) :
    ∃ (V : (relativeProj A).scheme.Opens) (hVW : V ≤ W) (_ : y ∈ V)
      (s : Γ((Scheme.Modules.pullback (relativeProj A).toBase).obj (A.piece ((1 : ℕ) : ℤ)), V)),
      (psiTranspose D 1).val.app (op V) s =
        (D.algebra.piece ((1 : ℕ) : ℤ)).val.map (homOfLE hVW).op t := by
  obtain ⟨U, hU, hpU, -⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset
      (X := S) (x := (relativeProj A).toBase.base y) (U := ⊤) trivial
  let := D.chartData.chart_isOpenImmersion U hU
  have hyU : y ∈ (relativeProj A).toBase ⁻¹ᵁ U := hpU
  rw [← D.chartData.chart_range U hU] at hyU
  obtain ⟨z, -, hz⟩ := hyU
  obtain ⟨g, hgz⟩ := DCAG.AlgebraicGeometry.ProjDegreeOneTriv.exists_mem_basicOpen_degreeOne
    (A.grading U) (hgen U hU) z
  obtain ⟨a₁, ha₁⟩ := (A.mem_grading_iff U (g : A.sectionRing U)).mp g.2
  have hgeq : g = ⟨DirectSum.of (A.sectionPieces U) 1 a₁, A.of_mem_grading U a₁⟩ :=
    Subtype.ext ha₁.symm
  subst hgeq
  have hle : (relativeProj A).chart U hU ''ᵁ (((relativeProj A).chart U hU ⁻¹ᵁ W) ⊓
      AlgebraicGeometry.Proj.basicOpen (A.grading U)
        (DirectSum.of (A.sectionPieces U) 1 a₁ : A.sectionRing U)) ≤ W := by
    rintro _ ⟨w, hw, rfl⟩
    exact hw.1
  exact ⟨_, hle, ⟨z, ⟨show ((relativeProj A).chart U hU).base z ∈ W from hz ▸ hy, hgz⟩, hz⟩,
    exists_psiTranspose_app_eq D U hU a₁ inf_le_right _⟩

/-- If `𝒜` is generated in degree one, the map `π^*𝒜₁ ⟶ 𝒪(1)` is an epimorphism. -/
theorem epi_psiTranspose (D : TwistData A)
    (hgen : DCAG.AlgebraicGeometry.ProjRepresentsF1.IsGeneratedInDegreeOne A) :
    Epi (psiTranspose D 1) :=
  DCAG.SheafOfModules.StalkEpiMono.epi_of_exists_sections (psiTranspose D 1)
    (exists_local_lift D hgen)

end DCAG.AlgebraicGeometry.RelativeProjDegreeOne

end
