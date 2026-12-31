/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/RelativeProjCongrChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.RelativeProjRepresentsBaseChange
public import SchemeTheory.ConstructionsOfSchemes.Morphism.BaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistChartBridge.ClassifyingOverBase

/-!
# The isomorphism of relative `Proj` given by an isomorphism of algebras, on the charts

Let `Φ : 𝒜₁ ⟶ 𝒜₂` be a unital isomorphism of quasi-coherent graded algebras on a scheme `S`. It
gives an isomorphism of the relative `Proj` of `𝒜₁` with that of `𝒜₂`. On the chart of an affine
open `U` of `S` it is `Proj` of the isomorphism `𝒜₂(U) ⟶ 𝒜₁(U)` given by `Φ⁻¹`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.congrSectionHom`: the homomorphism `𝒜₂(U) ⟶ 𝒜₁(U)`
  given by `Φ⁻¹`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.`
  `Fd.toProj_chartEquiv_chartClass_comp_projMap_algebraTransport`:
  the comparison of the morphisms to `Proj 𝒜₁(V)` and `Proj 𝒜₂(V)`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.chart_comp_relativeProjCongr_hom`: the isomorphism
  on the charts.

## References

* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NZ](https://stacks.math.columbia.edu/tag/01NZ)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry DCAG.RingedSpace RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.CoherentMulSections (powCompare)
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.MorphismToProjUniversal
open DCAG.AlgebraicGeometry.ProjChartFromRatios
open DCAG.AlgebraicGeometry.ProjTripleClassifying
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjMapDomain
open DCAG.NonvanishingOpen (nonvanishingOpen)
open DCAG.AlgebraicGeometry.RelativeProjInvertibleMorphism

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S : Scheme.{u}} {A₁ A₂ : SheafGradedAlgebra S}
  (Φ : SheafOfModules.GradedAlgebra.UnitalHom (situationAlgebra A₁) (situationAlgebra A₂))
  (hΦ : ∀ n : ℤ, IsIso (Φ.app n))

/-- The homomorphism of graded rings `𝒜₂(U) ⟶ 𝒜₁(U)` given by `Φ⁻¹`. -/
abbrev congrSectionHom (U : S.Opens) : A₂.grading U →+*ᵍ A₁.grading U :=
  (SheafGradedAlgebraHom.ofSituationHom (unitalHomInverse Φ hΦ)).sectionHom U

/-- On a section of degree `m` this homomorphism is the component of degree `m` of `Φ⁻¹`. -/
theorem congrSectionHom_apply_of_mem (U : S.Opens) {m : ℕ} (y : A₂.sectionRing U)
    (hy : y ∈ A₂.grading U m) :
    (congrSectionHom Φ hΦ U y : A₁.sectionRing U) m =
      ((unitalHomInverse Φ hΦ).app (m : ℤ)).val.app (op U) (y m) := by
  obtain ⟨a, rfl⟩ := hy
  exact (congrArg (fun z : A₁.sectionRing U ↦ z m)
    (SheafGradedAlgebraHom.sectionHom_of _ _ _)).trans
    ((DirectSum.of_eq_same _ _).trans (congrArg _ (DirectSum.of_eq_same _ _).symm))

/-- The homomorphism given by `Φ⁻¹` is a left inverse of the one given by `Φ`. -/
theorem congrSectionHom_sectionHom (U : S.Opens) (x : A₁.sectionRing U) :
    congrSectionHom Φ hΦ U ((SheafGradedAlgebraHom.ofSituationHom Φ).sectionHom U x) = x := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of n a =>
    rw [SheafGradedAlgebraHom.sectionHom_of, SheafGradedAlgebraHom.sectionHom_of]
    congr 1
    have := hΦ n
    exact val_app_roundtrip (Φ.app (n : ℤ)) (inv (Φ.app (n : ℤ))) (IsIso.hom_inv_id _) (op U) a
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The image of the irrelevant ideal of `𝒜₂(U)` generates that of `𝒜₁(U)`. -/
theorem irrelevant_le_map_congrSectionHom (U : S.Opens) :
    HomogeneousIdeal.irrelevant (A₁.grading U) ≤
      (HomogeneousIdeal.irrelevant (A₂.grading U)).map (congrSectionHom Φ hΦ U) := by
  refine (HomogeneousIdeal.irrelevant_le _).2 fun i hi x hx ↦ ?_
  have hy' : (SheafGradedAlgebraHom.ofSituationHom Φ).sectionHom U x ∈ A₂.grading U i :=
    GradedRingHom.map_mem _ hx
  exact congrSectionHom_sectionHom Φ hΦ U x ▸
    Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ hi hy')

/-! ### The triple of a transported map -/

section Veronese

variable {U : S.Opens} {k : ℕ} {T : Scheme.{u}} (gU : T ⟶ U.toScheme) {L : T.Modules}
  [DCAG.Ample.IsInvertibleModule T L]

/-- Let `χ` be a map for `𝒜₁` over `T ⟶ U ⟶ S`. The triple of its transport along `Φ⁻¹` at a global
section `a` of `𝒜₂|_U` is the triple of `χ` at the image of `a` under `Φ⁻¹`. -/
theorem veroneseSections_chartTwisting_toFun_algebraTransport_restrict
    (χ : Twisting (gU ≫ U.ι) (situationAlgebra A₁) (k : ℤ) L) (n : ℕ)
    (a : (A₂.restrict U.ι).grading (⊤ : U.toScheme.Opens) (n * k))
    (b : (A₁.restrict U.ι).grading (⊤ : U.toScheme.Opens) (n * k))
    (hab : (b : (A₁.restrict U.ι).sectionRing (⊤ : U.toScheme.Opens)) (n * k)
      = ((unitalHomInverse Φ hΦ).app ((n * k : ℕ) : ℤ)).val.app
          (op (U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier)))
          ((a : (A₂.restrict U.ι).sectionRing (⊤ : U.toScheme.Opens)) (n * k))) :
    (veroneseSections (chartTwisting A₂ U gU
        (Twisting.algebraTransport (unitalHomInverse Φ hΦ) χ))).toFun n a
      = (veroneseSections (chartTwisting A₁ U gU χ)).toFun n b := by
  set e := (homOfLE (top_le_preimage_image_top (V := U) (gV := gU))).op with he
  refine (veroneseSections_chartTwisting' A₂ U gU _ n a e).trans
    (Eq.trans ?_ (veroneseSections_chartTwisting' A₁ U gU χ n b e).symm)
  refine congrArg (fun z ↦ (powCompare L n).inv.app ⊤
    (((laurent L).piece (n : ℤ)).val.restrictₛₗ e z)) ?_
  exact (Twisting.algebraTransport_sectionHom _ χ (n : ℤ) _ _).trans (congrArg _ hab.symm)

/-- Let `χ` be a map for `𝒜₁` over `T ⟶ U ⟶ S`. The triple of its transport along `Φ⁻¹` at a section
`y` of `𝒜₂` over the image of `U` is the triple of `χ` at the image of `y`. -/
theorem veroneseSections_chartTwisting_toFun_algebraTransport
    (χ : Twisting (gU ≫ U.ι) (situationAlgebra A₁) (k : ℤ) L) (n : ℕ)
    (y : A₂.grading (U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier)) (n * k)) :
    (veroneseSections (chartTwisting A₂ U gU
        (Twisting.algebraTransport (unitalHomInverse Φ hΦ) χ))).toFun n y
      = (veroneseSections (chartTwisting A₁ U gU χ)).toFun n
          ⟨congrSectionHom Φ hΦ _ (y : A₂.sectionRing
              (U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier))),
            GradedRingHom.map_mem _ y.2⟩ :=
  veroneseSections_chartTwisting_toFun_algebraTransport_restrict Φ hΦ gU χ n y _
    (congrSectionHom_apply_of_mem Φ hΦ _ _ y.2)

/-- The triple of the transport of a map for `𝒜₁` along `Φ⁻¹` is the composite of `𝒜₂(V) ⟶ 𝒜₁(V)`
with the triple of the map, on each element. -/
theorem chartVeronese_algebraTransport_toFun {V : S.Opens}
    (hV : U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier) = V)
    (χ : Twisting (gU ≫ U.ι) (situationAlgebra A₁) (k : ℤ) L)
    (ψ₁ : VeroneseSections (A₁.grading V) k L) (ψ₂ : VeroneseSections (A₂.grading V) k L)
    (hψ₁ : HEq (veroneseSections (chartTwisting A₁ U gU χ)) ψ₁)
    (hψ₂ : HEq (veroneseSections (chartTwisting A₂ U gU
      (Twisting.algebraTransport (unitalHomInverse Φ hΦ) χ))) ψ₂)
    (n : ℕ) (y : A₂.grading V (n * k)) :
    ψ₂.toFun n y =
      (ProjChartGradedClassifying.comapVeronese (congrSectionHom Φ hΦ V) ψ₁).toFun n y := by
  subst hV
  exact ((veroneseSections_restrict_toFun_image A₂ U L _ ψ₂ hψ₂ n y).symm.trans
    (veroneseSections_chartTwisting_toFun_algebraTransport Φ hΦ gU χ n y)).trans
      (veroneseSections_restrict_toFun_image A₁ U L _ ψ₁ hψ₁ n _)

end Veronese

/-! ### The morphisms to the relative `Proj` -/

/-- Let `V` be an affine open and let a quadruple for `𝒜₁` be given over a morphism `T ⟶ V ⟶ S`. The
morphism to `Proj 𝒜₂(V)` given by its transport along `Φ⁻¹` is the composite of the morphism to
`Proj 𝒜₁(V)` with `Proj` of `𝒜₂(V) ⟶ 𝒜₁(V)`. -/
theorem Fd.toProj_chartEquiv_chartClass_comp_projMap_algebraTransport (V : S.AffineZariskiSite)
    {k : ℕ} (hk : 0 < k) {T : Scheme.{u}} (gV : T ⟶ V.toOpens.toScheme)
    (P : Quadruple (gV ≫ V.toOpens.ι) (situationAlgebra A₁) (k : ℤ)) :
    toProj (A₁.grading V.toOpens)
          (Fd.chartEquiv A₁ V.toOpens V.2 hk T
            (Fd.chartClass A₁ V.toOpens gV (Quotient.mk _ P)))
        ≫ AlgebraicGeometry.Proj.map (congrSectionHom Φ hΦ V.toOpens)
          (irrelevant_le_map_congrSectionHom Φ hΦ V.toOpens)
      = toProj (A₂.grading V.toOpens)
          (Fd.chartEquiv A₂ V.toOpens V.2 hk T
            (Fd.chartClass A₂ V.toOpens gV (Quotient.mk _
              (P.algebraTransport (unitalHomInverse Φ hΦ)
                (isIso_unitalHomInverse_app Φ hΦ))))) := by
  obtain ⟨ψ₁, hψ₁⟩ := exists_veroneseSections_restrict A₁ V.toOpens (L := P.L)
    V.toOpens.ι_image_top (veroneseSections (chartTwisting A₁ V.toOpens gV P.twisting))
  obtain ⟨ψ₂, hψ₂⟩ := exists_veroneseSections_restrict A₂ V.toOpens (L := P.L)
    V.toOpens.ι_image_top (veroneseSections (chartTwisting A₂ V.toOpens gV
      (Twisting.algebraTransport (unitalHomInverse Φ hΦ) P.twisting)))
  exact Fd.toProj_chartEquiv_chartClass_comp_projMap A₂ V.toOpens A₁ V.toOpens V.2 V.2 hk gV gV
    P (P.algebraTransport _ _) rfl rfl _ _ ψ₁ hψ₁
    (hψ₂.trans (heq_of_eq (veroneseSections_ext fun n y ↦
      chartVeronese_algebraTransport_toFun Φ hΦ gV V.toOpens.ι_image_top P.twisting ψ₁ ψ₂ hψ₁ hψ₂
        n y)))

/-- The transport of a quadruple along a homomorphism is compatible with the passage to an equal
morphism. -/
theorem Quadruple.congrBaseStrict_algebraTransport {T : Scheme.{u}}
    {B₁ B₂ : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)}
    (Ψ : SheafOfModules.GradedAlgebra.UnitalHom B₁ B₂) (hΨ : ∀ n : ℤ, IsIso (Ψ.app n)) {d : ℤ}
    {g g' : T ⟶ S} (h : g = g') (Q : Quadruple g B₂ d) :
    Quadruple.congrBaseStrict h (Q.algebraTransport Ψ hΨ) =
      (Quadruple.congrBaseStrict h Q).algebraTransport Ψ hΨ := by
  subst h
  rfl

/-- Let the morphism to `S` of a quadruple factor through an affine open `U`. The morphism to the
relative `Proj` given by its class is the composite of the morphism to `Proj 𝒜(U)` with the
chart. -/
theorem F.classifyingMorphism_mk_eq_toProj_comp_chart (A : SheafGradedAlgebra S) (U : S.Opens)
    (hU : IsAffineOpen U) {k : ℕ} (hk : 0 < k) {W : Scheme.{u}} (gU : W ⟶ U.toScheme)
    (g : W ⟶ S) (hg : g = gU ≫ U.ι) (Q : Quadruple g (situationAlgebra A) (k : ℤ)) :
    F.classifyingMorphism A (F.mk g (by exact_mod_cast hk) Q) =
      toProj (A.grading U) (Fd.chartEquiv A U hU hk W
          (Fd.chartClass A U gU (Quotient.mk _ (Quadruple.congrBaseStrict hg Q)))) ≫
        (relativeProj A).chart U hU := by
  subst hg
  have hQ : Quadruple.congrBaseStrict (rfl : gU ≫ U.ι = gU ≫ U.ι) Q = Q := rfl
  rw [hQ, F.classifyingMorphism_mk A hk, canonicalIso_relativeProj, Iso.refl_inv,
    Category.comp_id]
  set η0 := Fd.chartClass A U gU (Quotient.mk (Quadruple.setoid (gU ≫ U.ι) (situationAlgebra A)
    (k : ℤ)) Q)
  set ξ : Fd (situationAlgebra A) (k : ℤ) W := Fd.mk (gU ≫ U.ι) Q
  have hη : Fd.chartClassInv A U (Fd.pullback (ξ.1 ⁻¹ᵁ U).ι η0) =
      Fd.pullback (ξ.1 ⁻¹ᵁ U).ι ξ := by
    rw [Fd.chartClassInv_pullback]
    exact congrArg (Fd.pullback _) (Fd.chartClassInv_chartClass A U gU _)
  have h1 := Fd.ι_homDegreeOpen A (relativeProj A) hk ξ U hU _ hη
  rw [Fd.chartHom_pullback] at h1
  have hepi : ∀ o : W.Opens, o = ⊤ → Epi o.ι := fun o h ↦ by
    subst h
    exact (Scheme.topIso W).isIso_hom.epi_of_iso
  have := hepi (ξ.1 ⁻¹ᵁ U) (top_unique fun y _ ↦ (gU.base y).2)
  rw [← Fd.chartHom_eq_toProj_comp_chart A U (relativeProj A) hU hk W]
  exact (cancel_epi (ξ.1 ⁻¹ᵁ U).ι).1 h1

/-- Let `W` be quasi-compact and `U` an affine open. The isomorphism of relative `Proj` after a
morphism from `W` to the chart `Proj 𝒜₁(U)`. -/
private theorem comp_chart_comp_relativeProjCongr_hom (U : S.Opens) (hU : IsAffineOpen U)
    {W : Scheme.{u}} (hW : CompactSpace W) (w : W ⟶ AlgebraicGeometry.Proj (A₁.grading U)) :
    w ≫ (relativeProj A₁).chart U hU ≫ (relativeProjCongr Φ hΦ).hom =
      w ≫ AlgebraicGeometry.Proj.map (congrSectionHom Φ hΦ U)
          (irrelevant_le_map_congrSectionHom Φ hΦ U) ≫ (relativeProj A₂).chart U hU := by
  set m := w ≫ (relativeProj A₁).chart U hU with hm
  set ζ₁ := ((relativeProjRepresentableByFunctor A₁).homEquiv m).val _ hW (𝟙 _)
    with hζ₁
  have hcl₁ : F.classifyingMorphism A₁ ζ₁ = m := classifyingMorphism_homEquiv_val A₁ hW m
  have hL : w ≫ (relativeProj A₁).chart U hU ≫ (relativeProjCongr Φ hΦ).hom =
      F.classifyingMorphism A₂ (F.algebraTransport (unitalHomInverse Φ hΦ)
        (isIso_unitalHomInverse_app Φ hΦ) ζ₁) := by
    rw [← homEquiv_comp_relativeProjCongr_val Φ hΦ m _ hW (𝟙 _), ← Category.assoc,
      classifyingMorphism_homEquiv_val]
  obtain ⟨d, hd, Q, hQ⟩ := F.exists_quadruple ζ₁
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hd.le
  have hk : 0 < k := by exact_mod_cast hd
  have hg : ζ₁.1 = (w ≫ projInclusionToOpen A₁ U hU) ≫ U.ι := by
    rw [← F.classifyingMorphism_comp_toBase A₁ ζ₁, hcl₁, hm, Category.assoc,
      chart_comp_toBase, Category.assoc]
  have hmk : F.mk ζ₁.1 (by exact_mod_cast hk) Q = ζ₁ := hQ
  have h₁ := F.classifyingMorphism_mk_eq_toProj_comp_chart A₁ U hU hk _ ζ₁.1 hg Q
  rw [hmk, hcl₁, hm] at h₁
  have hO' : w = toProj (A₁.grading U) (Fd.chartEquiv A₁ U hU hk W
      (Fd.chartClass A₁ U (w ≫ projInclusionToOpen A₁ U hU)
        (Quotient.mk _ (Quadruple.congrBaseStrict hg Q)))) :=
    (cancel_mono ((relativeProj A₁).chart U hU)).1 h₁
  rw [hL, ← hmk, F.algebraTransport_mk,
    F.classifyingMorphism_mk_eq_toProj_comp_chart A₂ U hU hk _ ζ₁.1 hg]
  conv_rhs => rw [hO', ← Category.assoc,
    Fd.toProj_chartEquiv_chartClass_comp_projMap_algebraTransport Φ hΦ ⟨U, hU⟩ hk]
  rw [Quadruple.congrBaseStrict_algebraTransport]

/-- On the chart of an affine open `U`, the isomorphism of the relative `Proj` of `𝒜₁` with that of
`𝒜₂` is `Proj` of the homomorphism `𝒜₂(U) ⟶ 𝒜₁(U)` given by `Φ⁻¹`. -/
theorem chart_comp_relativeProjCongr_hom (U : S.Opens) (hU : IsAffineOpen U) :
    (relativeProj A₁).chart U hU ≫ (relativeProjCongr Φ hΦ).hom =
      AlgebraicGeometry.Proj.map (congrSectionHom Φ hΦ U)
          (irrelevant_le_map_congrSectionHom Φ hΦ U) ≫ (relativeProj A₂).chart U hU := by
  refine Scheme.hom_ext_of_forall _ _ fun x ↦ ?_
  obtain ⟨_, ⟨O, hO, rfl⟩, hxO, -⟩ :=
    (AlgebraicGeometry.Proj (A₁.grading U)).isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
  have : IsAffine (Scheme.Opens.toScheme O) := hO
  exact ⟨O, hxO, comp_chart_comp_relativeProjCongr_hom Φ hΦ U hU inferInstance (Scheme.Opens.ι O)⟩

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
