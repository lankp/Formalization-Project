/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LocallyProjectiveHProjective/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import SchemeTheory.ConstructionsOfSchemes.ProjBundleProjectiveSpace.Descent
public import SchemeTheory.ConstructionsOfSchemes.ProjBundleSurjection.Chart
public import SchemeTheory.ConstructionsOfSchemes.ProjPolynomialSections.GradedIso
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.PolynomialSurjection
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.Open
public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Pointwise
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.HProjective

/-!
# Closed subschemes of a relative `Proj` are projective over affine opens of the base

Let `A` be a quasi-coherent graded algebra on `S` and `V ⊆ S` an affine open such that
`Γ(V, A)` is generated over `Γ(S, V)` by `n + 1` elements of degree one.  The part of `Proj_S(A)`
over `V` is `Proj Γ(V, A)`, and the generators give a closed immersion into `ℙⁿ_V` over `V`.  So a
closed subscheme of `Proj_S(A)` is H-projective over `V`.  This is the local part of (1) ⇒ (2) in
[Stacks, Tag 01WB].

## Main definitions

* `DCAG.LocallyProjectiveHProjective.chartToProjPoly`: the morphism
  `Proj Γ(V, A) ⟶ Proj Γ(S, V)[T₀, …, Tₙ]`.
* `DCAG.LocallyProjectiveHProjective.chartToProjectiveSpace`: the morphism `Proj Γ(V, A) ⟶ ℙⁿ_V`.

## Main results

* `DCAG.LocallyProjectiveHProjective.isClosedImmersion_chartToProjectiveSpace`: it is a closed
  immersion.
* `DCAG.LocallyProjectiveHProjective.chartToProjectiveSpace_over`: it is a morphism over `V`.
* `DCAG.LocallyProjectiveHProjective.isProjectiveMorphism_pullback_snd_of_degreeOne`: closed
  subschemes of `Proj_S(A)` are H-projective over `V`.

## References

* [Stacks Project, Tag 01N0](https://stacks.math.columbia.edu/tag/01N0)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01W8](https://stacks.math.columbia.edu/tag/01W8)
* [Stacks Project, Tag 01WB](https://stacks.math.columbia.edu/tag/01WB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.ProjShared
open DCAG.AlgebraicGeometry.ProjPolyChart
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjChain

universe u

namespace DCAG.LocallyProjectiveHProjective

attribute [local instance] MvPolynomial.gradedAlgebra

section Chart

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) {V : S.Opens} {n : ℕ}
  [Algebra ↥Γ(S, V) (A.sectionRing V)]

/-- In degree zero, the map `Γ(S, V)[T₀, …, Tₙ] → Γ(V, A)` is the structure map of `A`. -/
private theorem zeroHom_polyGradedHom_comp
    (halg : ∀ r : ↥Γ(S, V), algebraMap ↥Γ(S, V) (A.sectionRing V) r ∈ A.grading V 0)
    (x : Fin (n + 1) → A.sectionRing V) (hx : ∀ j, x j ∈ A.grading V 1)
    (hC : ∀ r : ↥Γ(S, V), algebraMap ↥Γ(S, V) (A.sectionRing V) r = A.strHom V r) :
    (zeroHom (polyGrading ↥Γ(S, V) n) (A.grading V)
          (polyGradedHom (A.grading V) halg x hx)).comp
        ((GradedRing.projZeroRingHom' (polyGrading ↥Γ(S, V) n)).comp
          (algebraMap ↥Γ(S, V) (MvPolynomial (Fin (n + 1)) ↥Γ(S, V)))) =
      (GradedRing.projZeroRingHom' (A.grading V)).comp (A.strHom V) := by
  refine RingHom.ext fun r ↦ Subtype.ext ?_
  have hCr : (algebraMap ↥Γ(S, V) (MvPolynomial (Fin (n + 1)) ↥Γ(S, V))) r =
      MvPolynomial.C r := by simp [MvPolynomial.algebraMap_eq]
  have hmem : (MvPolynomial.C r : MvPolynomial (Fin (n + 1)) ↥Γ(S, V)) ∈
      polyGrading ↥Γ(S, V) n 0 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_C _ _)
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, coe_zeroHom_apply, hCr,
    projZeroRingHom'_coe_of_mem _ hmem,
    projZeroRingHom'_coe_of_mem _ (A.strHom_mem V r)]
  change MvPolynomial.aeval x (MvPolynomial.C r) = _
  rw [MvPolynomial.aeval_C]
  exact hC r

variable (hV : IsAffineOpen V)
  (halg : ∀ r : ↥Γ(S, V), algebraMap ↥Γ(S, V) (A.sectionRing V) r ∈ A.grading V 0)
  (x : Fin (n + 1) → A.sectionRing V) (hx : ∀ j, x j ∈ A.grading V 1)
  (hgen : Algebra.adjoin ↥Γ(S, V) (Set.range x) = ⊤)

include hgen in
/-- The morphism of `Proj` induced by `Γ(S, V)[T₀, …, Tₙ] → Γ(V, A)` is defined on all of
`Proj Γ(V, A)`. -/
theorem mapDomain_polyGradedHom_eq_top :
    mapDomain (polyGrading ↥Γ(S, V) n) (A.grading V)
      (polyGradedHom (A.grading V) halg x hx) = ⊤ :=
  mapDomain_eq_top_of_eventually_surjective _ _ _
    (eventually_surjective_polyGradedHom (A.grading V) halg x hx hgen)

include hgen in
/-- The morphism `Proj Γ(V, A) ⟶ Proj Γ(S, V)[T₀, …, Tₙ]` given by the generators `xⱼ`. -/
def chartToProjPoly :
    AlgebraicGeometry.Proj (A.grading V) ⟶
      AlgebraicGeometry.Proj (polyGrading ↥Γ(S, V) n) :=
  mapHomOfTop (polyGrading ↥Γ(S, V) n) (A.grading V)
    (polyGradedHom (A.grading V) halg x hx)
    (mapDomain_polyGradedHom_eq_top A halg x hx hgen)

include hgen in
/-- The morphism `chartToProjPoly` is a closed immersion. -/
instance isClosedImmersion_chartToProjPoly :
    IsClosedImmersion (chartToProjPoly A halg x hx hgen) :=
  DCAG.AlgebraicGeometry.SegreClosedImmersion.isClosedImmersion_mapHomOfTop
    (polyGrading ↥Γ(S, V) n) (A.grading V) (polyGradedHom (A.grading V) halg x hx)
    (mapDomain_polyGradedHom_eq_top A halg x hx hgen)
    (eventually_surjective_polyGradedHom (A.grading V) halg x hx hgen)

include hgen in
/-- The morphism `chartToProjPoly` is a morphism over `Spec Γ(S, V)`. -/
@[reassoc]
theorem chartToProjPoly_projToSpecCoeff (hV : IsAffineOpen V)
    (hC : ∀ r : ↥Γ(S, V), algebraMap ↥Γ(S, V) (A.sectionRing V) r = A.strHom V r) :
    chartToProjPoly A halg x hx hgen ≫ projToSpecCoeff ↥Γ(S, V) n =
      Proj.toSpecZero (A.grading V) ≫
        Spec.map (A.toGradedAlgebra.strZero (⟨V, hV⟩ : S.AffineZariskiSite)) := by
  rw [projToSpecCoeff, chartToProjPoly, ← Category.assoc, mapHomOfTop_toSpecZero,
    Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    zeroHom_polyGradedHom_comp A halg x hx hC]
  rfl

include hV hgen in
/-- The morphism `Proj Γ(V, A) ⟶ ℙⁿ_V` given by the generators `xⱼ`. -/
def chartToProjectiveSpace :
    AlgebraicGeometry.Proj (A.grading V) ⟶ projectiveSpaceOver n V.toScheme :=
  chartToProjPoly A halg x hx hgen ≫ projCompare ↥Γ(S, V) n ≫
    (projectiveSpaceOverCongr n hV.isoSpec.symm).hom

include hgen in
/-- The morphism `Proj Γ(V, A) ⟶ ℙⁿ_V` is a closed immersion. -/
instance isClosedImmersion_chartToProjectiveSpace (hV : IsAffineOpen V) :
    IsClosedImmersion (chartToProjectiveSpace A hV halg x hx hgen) := by
  have h := isClosedImmersion_chartToProjPoly A halg x hx hgen
  rw [chartToProjectiveSpace]
  infer_instance

include hgen in
/-- The morphism `Proj Γ(V, A) ⟶ ℙⁿ_V` is a morphism over `V`. -/
theorem chartToProjectiveSpace_over (hV : IsAffineOpen V)
    (hC : ∀ r : ↥Γ(S, V), algebraMap ↥Γ(S, V) (A.sectionRing V) r = A.strHom V r) :
    chartToProjectiveSpace A hV halg x hx hgen ≫
        (projectiveSpaceOver n V.toScheme ↘ V.toScheme) =
      projInclusionToOpen A V hV := by
  have h : chartToProjPoly A halg x hx hgen ≫ projCompare ↥Γ(S, V) n ≫
      (projectiveSpaceOver n (Spec Γ(S, V)) ↘ Spec Γ(S, V)) =
        Proj.toSpecZero (A.grading V) ≫
          Spec.map (A.toGradedAlgebra.strZero (⟨V, hV⟩ : S.AffineZariskiSite)) :=
    (congrArg (chartToProjPoly A halg x hx hgen ≫ ·) (projCompare_fst _ n)).trans
      (chartToProjPoly_projToSpecCoeff A halg x hx hgen hV hC)
  rw [chartToProjectiveSpace]
  simp only [Category.assoc, projectiveSpaceOverCongr_hom_over, Iso.symm_hom]
  exact (reassoc_of% h) _

section Generation

variable {S : Scheme.{u}} {A : SheafGradedAlgebra S} {V : S.Opens} {n : ℕ}

/-- If `Γ(V, A)` is generated by its degree-one part over its degree-zero part, the latter is the
image of `Γ(S, V)`, and the degree-one part lies in the subalgebra generated by the `xⱼ`, then the
`xⱼ` generate `Γ(V, A)` over `Γ(S, V)`. -/
theorem adjoin_eq_top_of_grading_one [Algebra ↥Γ(S, V) (A.sectionRing V)]
    (hgen0 : Algebra.adjoin ↥(A.grading V 0) (A.grading V 1 : Set (A.sectionRing V)) = ⊤)
    (hzero : ∀ z ∈ A.grading V 0, ∃ r : ↥Γ(S, V), algebraMap ↥Γ(S, V) (A.sectionRing V) r = z)
    (x : Fin (n + 1) → A.sectionRing V)
    (hone : ∀ z ∈ A.grading V 1, z ∈ Algebra.adjoin ↥Γ(S, V) (Set.range x)) :
    Algebra.adjoin ↥Γ(S, V) (Set.range x) = ⊤ := by
  set B := Algebra.adjoin ↥Γ(S, V) (Set.range x) with hB
  have h0 : ∀ z ∈ A.grading V 0, z ∈ B := by
    intro z hz
    obtain ⟨r, hr⟩ := hzero z hz
    exact hr ▸ B.algebraMap_mem r
  let B' : Subalgebra ↥(A.grading V 0) (A.sectionRing V) :=
    { B.toSubsemiring with algebraMap_mem' := fun r ↦ h0 r.1 r.2 }
  have hle : Algebra.adjoin ↥(A.grading V 0) (A.grading V 1 : Set (A.sectionRing V)) ≤ B' :=
    Algebra.adjoin_le fun z hz ↦ hone z hz
  rw [hgen0] at hle
  refine top_unique fun z _ ↦ ?_
  exact hle (Algebra.mem_top (R := ↥(A.grading V 0)) (x := z))

end Generation

variable {Y : Scheme.{u}} {f : Y ⟶ S}

include halg hx hgen in
/-- Let `i : Y ⟶ Proj_S(A)` be a closed immersion over `S`.  If `n + 1` elements of degree one
generate `Γ(V, A)` over `Γ(S, V)`, then `Y ×[S] V ⟶ V` is H-projective. -/
theorem isProjectiveMorphism_pullback_snd (P : RelativeProjData A) (i : Y ⟶ P.scheme)
    (hi : IsClosedImmersion i) (hif : i ≫ P.toBase = f) (hV : IsAffineOpen V)
    (hC : ∀ r : ↥Γ(S, V), algebraMap ↥Γ(S, V) (A.sectionRing V) r = A.strHom V r) :
    IsProjectiveMorphism (pullback.snd f V.ι) := by
  have hch := P.chart_isPullback V hV
  have hw : (pullback.fst f V.ι ≫ i) ≫ P.toBase = pullback.snd f V.ι ≫ V.ι := by
    rw [Category.assoc, hif]
    exact pullback.condition
  obtain ⟨l, h1, h2⟩ : ∃ l, l ≫ P.chart V hV = pullback.fst f V.ι ≫ i ∧
      l ≫ projInclusionToOpen A V hV = pullback.snd f V.ι :=
    ⟨hch.lift _ _ hw, hch.lift_fst _ _ _, hch.lift_snd _ _ _⟩
  have hs : IsPullback (l ≫ projInclusionToOpen A V hV) (pullback.fst f V.ι) V.ι
      (i ≫ P.toBase) := by
    rw [h2, hif]
    exact (IsPullback.of_hasPullback f V.ι).flip
  have hci : IsClosedImmersion l :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (IsPullback.of_right hs h1 hch.flip).flip hi
  have hcc := isClosedImmersion_chartToProjectiveSpace A halg x hx hgen hV
  refine ⟨n, l ≫ chartToProjectiveSpace A hV halg x hx hgen, inferInstance, ?_⟩
  rw [Category.assoc, chartToProjectiveSpace_over A halg x hx hgen hV hC, h2]

end Chart

section Bundled

variable {S : Scheme.{u}}

/-- Let `i : Y ⟶ Proj_S(A)` be a closed immersion over `S`.  If `Γ(V, A)` is generated by its
degree-one part over its degree-zero part, the latter is the image of `Γ(S, V)`, and `n + 1`
elements span the degree-one part over `Γ(S, V)`, then `Y ×[S] V ⟶ V` is H-projective. -/
theorem isProjectiveMorphism_pullback_snd_of_degreeOne (A : SheafGradedAlgebra S)
    (P : RelativeProjData A) {Y : Scheme.{u}} {f : Y ⟶ S} (i : Y ⟶ P.scheme)
    (hi : IsClosedImmersion i) (hif : i ≫ P.toBase = f) {V : S.Opens} (hV : IsAffineOpen V)
    (hgen0 : Algebra.adjoin ↥(A.grading V 0) (A.grading V 1 : Set (A.sectionRing V)) = ⊤)
    (hzero : ∀ z ∈ A.grading V 0, ∃ r : ↥Γ(S, V), A.strHom V r = z)
    {n : ℕ} (y : Fin (n + 1) → A.sectionRing V) (hy : ∀ j, y j ∈ A.grading V 1)
    (hspan : ∀ z ∈ A.grading V 1,
      ∃ c : Fin (n + 1) → ↥Γ(S, V), z = ∑ j, A.strHom V (c j) * y j) :
    IsProjectiveMorphism (pullback.snd f V.ι) := by
  let : Algebra ↥Γ(S, V) (A.sectionRing V) := (A.strHom V).toAlgebra
  have hC : ∀ r : ↥Γ(S, V), algebraMap ↥Γ(S, V) (A.sectionRing V) r = A.strHom V r := fun r ↦ by
    rw [RingHom.algebraMap_toAlgebra]
  have halg : ∀ r : ↥Γ(S, V), algebraMap ↥Γ(S, V) (A.sectionRing V) r ∈ A.grading V 0 := fun r ↦
    (hC r) ▸ A.strHom_mem V r
  have hone : ∀ z ∈ A.grading V 1, z ∈ Algebra.adjoin ↥Γ(S, V) (Set.range y) := by
    intro z hz
    obtain ⟨c, rfl⟩ := hspan z hz
    refine sum_mem fun j _ ↦ ?_
    exact mul_mem ((hC (c j)) ▸ Subalgebra.algebraMap_mem _ (c j))
      (Algebra.subset_adjoin ⟨j, rfl⟩)
  have hgen : Algebra.adjoin ↥Γ(S, V) (Set.range y) = ⊤ :=
    adjoin_eq_top_of_grading_one hgen0
      (fun z hz ↦ ((hzero z hz).imp fun r hr ↦ (hC r).trans hr)) y hone
  exact isProjectiveMorphism_pullback_snd A halg y hy hgen P i hi hif hV hC

end Bundled

end DCAG.LocallyProjectiveHProjective
