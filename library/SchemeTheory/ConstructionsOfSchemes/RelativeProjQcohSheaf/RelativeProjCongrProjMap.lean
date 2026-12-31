/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/RelativeProjCongrProjMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.RelativeProjCongrChart
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.RelativeProjRepresentsBaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.EventualBijective
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Glue
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveDeformation.ProjBaseChange
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.CanonicalSymHom

/-!
# The isomorphism of relative `Proj` given by an isomorphism of algebras

Let `Φ : 𝒜₁ ⟶ 𝒜₂` be a unital isomorphism of quasi-coherent graded algebras on a scheme `Y`. The
isomorphism of the relative `Proj` of `𝒜₁` with that of `𝒜₂` given by the functors that they
represent is the morphism `r_ψ` for `ψ = Φ⁻¹`. In particular it is a morphism over `Y`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.congrInvHom`: the homomorphism `Φ⁻¹`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.chart_comp_projMapOfEventuallyIso_congrInvHom`: the
  morphism `r_ψ` on the charts.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.classifyingMorphism_algebraTransport`: the morphism
  `r_ψ` on points.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.relativeProjCongr_hom_eq`: the equality of the two
  morphisms.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.relativeProjCongr_hom_comp_toBase`: the isomorphism
  is one over `Y`.

## References

* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NZ](https://stacks.math.columbia.edu/tag/01NZ)
* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 07ZJ](https://stacks.math.columbia.edu/tag/07ZJ)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry DCAG.RingedSpace RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.CoherentMulSections (powCompare)
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.MorphismToProjUniversal
open DCAG.AlgebraicGeometry.ProjChartFromRatios
open DCAG.AlgebraicGeometry.ProjTripleClassifying
open DCAG.AlgebraicGeometry.ProjShared
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjMapDomain
open DCAG.NonvanishingOpen (nonvanishingOpen)

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

section Congr

variable {Y : Scheme.{u}} {A₁ A₂ : SheafGradedAlgebra Y}
  (Φ : SheafOfModules.GradedAlgebra.UnitalHom (situationAlgebra A₁) (situationAlgebra A₂))
  (hΦ : ∀ n : ℤ, IsIso (Φ.app n))

/-- The homomorphism `𝒜₂ ⟶ 𝒜₁` of graded algebras given by `Φ⁻¹`. -/
abbrev congrInvHom : SheafGradedAlgebraHom A₂ A₁ :=
  SheafGradedAlgebraHom.ofUnitalHom (unitalHomInverse Φ hΦ)

/-- The components of this homomorphism are isomorphisms. -/
theorem isIso_congrInvHom_app (n : ℤ) : IsIso ((congrInvHom Φ hΦ).app n) :=
  isIso_unitalHomInverse_app Φ hΦ n

/-- The components of this homomorphism in large degrees are isomorphisms. -/
theorem eventually_isIso_congrInvHom :
    ∀ᶠ d : ℕ in Filter.atTop, IsIso ((congrInvHom Φ hΦ).app (d : ℤ)) :=
  Filter.Eventually.of_forall fun d ↦ isIso_congrInvHom_app Φ hΦ d

/-- On the chart of an affine open `U`, the morphism `r_ψ` for `ψ = Φ⁻¹` is `Proj` of the
homomorphism `𝒜₂(U) ⟶ 𝒜₁(U)` given by `Φ⁻¹`. -/
theorem chart_comp_projMapOfEventuallyIso_congrInvHom (U : Y.Opens) (hU : IsAffineOpen U) :
    (relativeProj A₁).chart U hU ≫
        ProjectiveDeformation.projMapOfEventuallyIso (congrInvHom Φ hΦ)
          (eventually_isIso_congrInvHom Φ hΦ) =
      AlgebraicGeometry.Proj.map ((congrInvHom Φ hΦ).sectionHom U)
          (irrelevant_le_map_congrSectionHom Φ hΦ U) ≫
        (relativeProj A₂).chart U hU := by
  have hirr : HomogeneousIdeal.irrelevant (A₁.grading U) ≤
      (HomogeneousIdeal.irrelevant (A₂.grading U)).map ((congrInvHom Φ hΦ).sectionHom U) :=
    irrelevant_le_map_congrSectionHom Φ hΦ U
  have hdomU : mapDomain (A₂.grading U) (A₁.grading U) ((congrInvHom Φ hΦ).sectionHom U) = ⊤ :=
    mapDomain_eq_top_of_irrelevant_le_map _ _ _ hirr
  rw [ProjectiveDeformation.chart_comp_projMapOfEventuallyIso _ _ U hU
      ((Scheme.topIso _).inv ≫ ((AlgebraicGeometry.Proj (A₁.grading U)).isoOfEq hdomU.symm).hom)
      (by rw [Category.assoc]; exact topIso_inv_isoOfEq_hom_ι _ _ _ hdomU),
    ← mapHomOfTop_eq_map _ _ _ hirr hdomU, mapHomOfTop]
  simp only [Category.assoc]

/-- Let `V` be an affine open and let a quadruple for `𝒜₁` be given over a morphism `T ⟶ V ⟶ Y`. The
morphism to the relative `Proj` of `𝒜₂` given by its transport along `Φ⁻¹` is the composite of the
morphism to that of `𝒜₁` with `r_ψ`. -/
theorem Fd.chartHom_comp_projMapOfEventuallyIso (V : Y.Opens) (hV : IsAffineOpen V) {k : ℕ}
    (hk : 0 < k) {T : Scheme.{u}} (gV : T ⟶ V.toScheme)
    (P : Quadruple (gV ≫ V.ι) (situationAlgebra A₁) (k : ℤ)) :
    Fd.chartHom A₁ V (relativeProj A₁) hV hk T (Fd.chartClass A₁ V gV (Quotient.mk _ P))
        ≫ ProjectiveDeformation.projMapOfEventuallyIso (congrInvHom Φ hΦ)
          (eventually_isIso_congrInvHom Φ hΦ)
      = Fd.chartHom A₂ V (relativeProj A₂) hV hk T (Fd.chartClass A₂ V gV (Quotient.mk _
          (P.algebraTransport (unitalHomInverse Φ hΦ) (isIso_unitalHomInverse_app Φ hΦ)))) := by
  rw [Fd.chartHom_eq_toProj_comp_chart A₁ V _ hV hk T,
    Fd.chartHom_eq_toProj_comp_chart A₂ V _ hV hk T, Category.assoc,
    chart_comp_projMapOfEventuallyIso_congrInvHom Φ hΦ V hV, ← Category.assoc]
  exact congrArg (· ≫ (relativeProj A₂).chart V hV)
    (Fd.toProj_chartEquiv_chartClass_comp_projMap_algebraTransport Φ hΦ ⟨V, hV⟩ hk gV P)

/-- The morphism to the relative `Proj` of `𝒜₂` given by the transport of an element of `F_d(W)`
along `Φ⁻¹` is the composite of the morphism to that of `𝒜₁` given by the element with `r_ψ`. -/
theorem Fd.homDegreeOpen_congr {k : ℕ} (hk : 0 < k) {W : Scheme.{u}}
    (ξ : Fd (situationAlgebra A₁) (k : ℤ) W) :
    Fd.homDegreeOpen A₂ (relativeProj A₂) hk
          (Fd.algebraTransport (unitalHomInverse Φ hΦ) (isIso_unitalHomInverse_app Φ hΦ)
            (k : ℤ) ξ)
        ≫ ((relativeProj A₂).degreeOpen k).ι
      = Fd.homDegreeOpen A₁ (relativeProj A₁) hk ξ ≫ ((relativeProj A₁).degreeOpen k).ι
          ≫ ProjectiveDeformation.projMapOfEventuallyIso (congrInvHom Φ hΦ)
          (eventually_isIso_congrInvHom Φ hΦ) := by
  refine Scheme.hom_ext_of_forall _ _ fun x ↦ ?_
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := ξ.1.base x) trivial
  refine ⟨ξ.1 ⁻¹ᵁ U, hxU, ?_⟩
  obtain ⟨η, hη⟩ := Fd.exists_chartClassInv_eq A₁ U (Fd.pullback (ξ.1 ⁻¹ᵁ U).ι ξ) (ξ.1 ∣_ U)
    (by rw [Fd.pullback_fst]; exact morphismRestrict_ι _ U)
  obtain ⟨gU, q⟩ := η
  obtain ⟨P, hη'⟩ := Fd.exists_eq_chartClass_mk A₁ U ⟨gU, q⟩
  have hinv : Fd.chartClassInv A₁ U
      (⟨gU, q⟩ : Fd (situationAlgebra (A₁.restrict (Scheme.Opens.ι U))) (k : ℤ) _)
      = Fd.mk (gU ≫ Scheme.Opens.ι U) P :=
    (congrArg (Fd.chartClassInv A₁ U) hη').trans (Fd.chartClassInv_chartClass A₁ U gU _)
  set P₂ := P.algebraTransport (unitalHomInverse Φ hΦ) (isIso_unitalHomInverse_app Φ hΦ)
  set η₂ := Fd.chartClass A₂ U gU (Quotient.mk _ P₂)
  have hη₂ : Fd.chartClassInv A₂ U η₂ = Fd.pullback (ξ.1 ⁻¹ᵁ U).ι
      (Fd.algebraTransport (unitalHomInverse Φ hΦ) (isIso_unitalHomInverse_app Φ hΦ)
        (k : ℤ) ξ) := by
    rw [Fd.chartClassInv_chartClass, ← Fd.algebraTransport_pullback, ← hη]
    exact (congrArg (Fd.algebraTransport (unitalHomInverse Φ hΦ)
      (isIso_unitalHomInverse_app Φ hΦ) (k : ℤ)) hinv).symm
  have hL := Fd.ι_homDegreeOpen A₁ (relativeProj A₁) hk ξ U hU _ hη
  have hR := Fd.ι_homDegreeOpen A₂ (relativeProj A₂) hk
    (Fd.algebraTransport (unitalHomInverse Φ hΦ) (isIso_unitalHomInverse_app Φ hΦ)
      (k : ℤ) ξ) U hU η₂ hη₂
  have hC := Fd.chartHom_comp_projMapOfEventuallyIso Φ hΦ U hU hk gU P
  rw [← hη'] at hC
  refine hR.trans (hC.symm.trans ?_)
  rw [← hL, Category.assoc, Category.assoc]

open DCAG.AlgebraicGeometry.RelativeProjInvertibleMorphism in
/-- The morphism to the relative `Proj` of `𝒜₂` given by the transport of an element of `F(W)` along
`Φ⁻¹` is the composite of the morphism to that of `𝒜₁` given by the element with `r_ψ`. -/
theorem classifyingMorphism_algebraTransport {W : Scheme.{u}}
    (ζ : F (situationAlgebra A₁) W) :
    F.classifyingMorphism A₂
        (F.algebraTransport (unitalHomInverse Φ hΦ) (isIso_unitalHomInverse_app Φ hΦ) ζ) =
      F.classifyingMorphism A₁ ζ ≫ ProjectiveDeformation.projMapOfEventuallyIso (congrInvHom Φ hΦ)
          (eventually_isIso_congrInvHom Φ hΦ) := by
  obtain ⟨d, hd, Q, hQ⟩ := F.exists_quadruple ζ
  rw [← hQ]
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hd.le
  have hk : 0 < k := by exact_mod_cast hd
  have e1 := F.classifyingMorphism_mk A₂ hk
    (Q.algebraTransport (unitalHomInverse Φ hΦ) (isIso_unitalHomInverse_app Φ hΦ))
  have e2 := F.classifyingMorphism_mk A₁ hk Q
  rw [canonicalIso_relativeProj, Iso.refl_inv] at e1 e2
  refine e1.trans ?_
  rw [e2]
  simp only [Category.comp_id, Category.assoc]
  exact Fd.homDegreeOpen_congr Φ hΦ hk (Fd.mk ζ.1 Q)

open DCAG.AlgebraicGeometry.RelativeProjInvertibleMorphism in
/-- The isomorphism of relative `Proj` given by `Φ` is the morphism `r_ψ` for `ψ = Φ⁻¹`. -/
theorem relativeProjCongr_hom_eq :
    (relativeProjCongr Φ hΦ).hom =
      ProjectiveDeformation.projMapOfEventuallyIso (congrInvHom Φ hΦ)
        (eventually_isIso_congrInvHom Φ hΦ) := by
  have key : ∀ {W : Scheme.{u}} (hW : CompactSpace W) (w : W ⟶ (relativeProj A₁).scheme),
      w ≫ (relativeProjCongr Φ hΦ).hom =
        w ≫ ProjectiveDeformation.projMapOfEventuallyIso (congrInvHom Φ hΦ)
          (eventually_isIso_congrInvHom Φ hΦ) := by
    intro W hW w
    obtain ⟨ζ, rfl⟩ : ∃ ζ, F.classifyingMorphism A₁ ζ = w :=
      ⟨_, classifyingMorphism_homEquiv_val A₁ hW w⟩
    rw [← classifyingMorphism_algebraTransport]
    apply (relativeProjRepresentableByFunctor A₂).homEquiv.injective
    rw [homEquiv_classifyingMorphism]
    refine Scheme.QcExtension.ext (funext fun W₀ ↦ funext fun hW₀ ↦ funext fun w₀ ↦ ?_)
    rw [homEquiv_comp_relativeProjCongr_val, homEquiv_classifyingMorphism]
    exact F.algebraTransport_pullback _ _ w₀ ζ
  refine Scheme.hom_ext_of_forall _ _ fun x ↦ ?_
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  have : IsAffine (Scheme.Opens.toScheme (X := (relativeProj A₁).scheme) U) := hU
  exact ⟨U, hxU, key inferInstance (Scheme.Opens.ι (X := (relativeProj A₁).scheme) U)⟩

/-- The isomorphism of relative `Proj` given by `Φ` is a morphism over `Y`. -/
theorem relativeProjCongr_hom_comp_toBase :
    (relativeProjCongr Φ hΦ).hom ≫ (relativeProj A₂).toBase = (relativeProj A₁).toBase := by
  rw [relativeProjCongr_hom_eq]
  exact ProjectiveDeformation.projMapOfEventuallyIso_comp_toBase _ _

end Congr

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
