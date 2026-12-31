/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/ChartClassifyingTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartGradedClassifying
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartFdRepresentation

/-!
# The morphism given by a quadruple on a chart

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S` and `U` an affine open of `S`. A
quadruple for the restriction `𝒜|_U` gives a morphism to `Proj` of the graded ring of global
sections of `𝒜|_U`. This ring is equal to `𝒜(U)`, though not by definition. The morphism is taken
over along the equality. For affine opens `Z ⊆ U` the morphisms to `Proj 𝒜(Z)` and `Proj 𝒜(U)` are
compared.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartClass`: the class for `𝒜|_V` given by a
  quadruple for `𝒜` over a morphism with image in `V`.

## Main results

* `AlgebraicGeometry.Proj.congr_of_grading`: equal graded rings have equal `Proj`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.toProj_classifyingHom_congr`: the morphism to `Proj`
  given by a triple, for equal graded rings.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.toProj_chartEquiv_mk`: the morphism to
  `Proj 𝒜(U)` given by a quadruple for `𝒜|_U` is the one given by its triple for `𝒜(U)`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.toProj_chartEquiv_comp_projInclusionMap`: the
  compatibility for affine opens `Z ⊆ U`.

## References

* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Proj (degreeOpen)
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.MorphismToProjUniversal
open DCAG.AlgebraicGeometry.ProjChartFromRatios
open DCAG.AlgebraicGeometry.ProjTripleClassifying
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.NonvanishingOpen (nonvanishingOpen)

universe u v w

namespace AlgebraicGeometry.Proj

/-- Equal graded rings have equal `Proj`. The equalities of the rings, of the types of the graded
pieces, of the structures and of the gradings are separate hypotheses. -/
theorem congr_of_grading {σ₁ σ₂ : Type v} {R₁ R₂ : Type u}
    [cr₁ : CommRing R₁] [cr₂ : CommRing R₂] [sl₁ : SetLike σ₁ R₁] [sl₂ : SetLike σ₂ R₂]
    [asc₁ : AddSubgroupClass σ₁ R₁] [asc₂ : AddSubgroupClass σ₂ R₂]
    (𝒜 : ℕ → σ₁) (ℬ : ℕ → σ₂) (i : GradedRing 𝒜) (j : GradedRing ℬ)
    (hR : R₁ = R₂) (hσ : σ₁ = σ₂) (hcr : HEq cr₁ cr₂) (hsl : HEq sl₁ sl₂) (h𝒜 : HEq 𝒜 ℬ) :
    (@AlgebraicGeometry.Proj R₁ σ₁ cr₁ sl₁ asc₁ 𝒜 i)
      = (@AlgebraicGeometry.Proj R₂ σ₂ cr₂ sl₂ asc₂ ℬ j) := by
  subst hR
  subst hσ
  obtain rfl := eq_of_heq hcr
  obtain rfl := eq_of_heq hsl
  obtain rfl := eq_of_heq h𝒜
  obtain rfl := gradedRing_eq i j
  rfl

/-- In a family of graded rings, equal indices give equal `Proj`. -/
theorem congr_index {ι : Type*} {σ : ι → Type v} {R : ι → Type u}
    [∀ a, CommRing (R a)] [∀ a, SetLike (σ a) (R a)] [∀ a, AddSubgroupClass (σ a) (R a)]
    (𝒜 : ∀ a, ℕ → σ a) [∀ a, GradedRing (𝒜 a)] {a b : ι} (h : a = b) :
    AlgebraicGeometry.Proj (𝒜 a) = AlgebraicGeometry.Proj (𝒜 b) := by
  subst h; rfl

/-- Equal graded rings have equal opens `U_d` of `Proj`. -/
theorem degreeOpen_heq_congr {σ₁ σ₂ : Type v} {R₁ R₂ : Type u}
    [cr₁ : CommRing R₁] [cr₂ : CommRing R₂] [sl₁ : SetLike σ₁ R₁] [sl₂ : SetLike σ₂ R₂]
    [asc₁ : AddSubgroupClass σ₁ R₁] [asc₂ : AddSubgroupClass σ₂ R₂]
    (𝒜 : ℕ → σ₁) (ℬ : ℕ → σ₂) (i : GradedRing 𝒜) (j : GradedRing ℬ)
    (hR : R₁ = R₂) (hσ : σ₁ = σ₂) (hcr : HEq cr₁ cr₂) (hsl : HEq sl₁ sl₂) (h𝒜 : HEq 𝒜 ℬ)
    (d : ℕ) :
    HEq (@AlgebraicGeometry.Proj.degreeOpen σ₁ R₁ cr₁ sl₁ asc₁ 𝒜 i d)
      (@AlgebraicGeometry.Proj.degreeOpen σ₂ R₂ cr₂ sl₂ asc₂ ℬ j d) := by
  subst hR
  subst hσ
  obtain rfl := eq_of_heq hcr
  obtain rfl := eq_of_heq hsl
  obtain rfl := eq_of_heq h𝒜
  obtain rfl := gradedRing_eq i j
  rfl

/-- In a family of graded rings, equal indices give equal opens `U_d` of `Proj`. -/
theorem degreeOpen_heq_congr_index {ι : Type*} {σ : ι → Type v} {R : ι → Type u}
    [∀ a, CommRing (R a)] [∀ a, SetLike (σ a) (R a)] [∀ a, AddSubgroupClass (σ a) (R a)]
    (𝒜 : ∀ a, ℕ → σ a) [∀ a, GradedRing (𝒜 a)] {a b : ι} (h : a = b) (d : ℕ) :
    HEq (AlgebraicGeometry.Proj.degreeOpen (𝒜 a) d)
      (AlgebraicGeometry.Proj.degreeOpen (𝒜 b) d) := by
  subst h; rfl

end AlgebraicGeometry.Proj

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

/-! ### Inclusions of opens -/

/-- Let `X = X'` be schemes and `V`, `V'` opens that correspond. Then the inclusions of `V` and `V'`
correspond. -/
theorem eqToHom_comp_ι {X X' : Scheme.{u}} (hX : X = X') {V : X.Opens} {V' : X'.Opens}
    (hV : HEq V V') (hVs : V.toScheme = V'.toScheme) :
    eqToHom hVs ≫ V'.ι = V.ι ≫ eqToHom hX := by
  subst hX
  obtain rfl := eq_of_heq hV
  simp

/-! ### The morphism to `Proj` for equal graded rings -/

/-- For equal graded rings, triples that correspond give morphisms to `Proj` that correspond. -/
theorem toProj_classifyingHom_congr {σ₁ σ₂ : Type w} {R₁ R₂ : Type u}
    [cr₁ : CommRing R₁] [cr₂ : CommRing R₂] [sl₁ : SetLike σ₁ R₁] [sl₂ : SetLike σ₂ R₂]
    [asc₁ : AddSubgroupClass σ₁ R₁] [asc₂ : AddSubgroupClass σ₂ R₂]
    (𝒜 : ℕ → σ₁) (ℬ : ℕ → σ₂) (i : GradedRing 𝒜) (j : GradedRing ℬ)
    (hR : R₁ = R₂) (hσ : σ₁ = σ₂) (hcr : HEq cr₁ cr₂) (hsl : HEq sl₁ sl₂) (h𝒜 : HEq 𝒜 ℬ)
    {d : ℕ} (hd : 0 < d) {Y : Scheme.{u}} {L : Y.Modules}
    [DCAG.Ample.IsInvertibleModule Y L]
    (ψ : @VeroneseSections σ₁ R₁ cr₁ sl₁ asc₁ 𝒜 i d Y L)
    (ψ' : @VeroneseSections σ₂ R₂ cr₂ sl₂ asc₂ ℬ j d Y L) (hψ : HEq ψ ψ')
    (hgen : ⨆ g : 𝒜 d, nonvanishingOpen Y L (@psiSection σ₁ R₁ cr₁ sl₁ asc₁ 𝒜 i d Y L ψ g) = ⊤)
    (hgen' : ⨆ g : ℬ d, nonvanishingOpen Y L (@psiSection σ₂ R₂ cr₂ sl₂ asc₂ ℬ j d Y L ψ' g) = ⊤)
    (hProj : (@AlgebraicGeometry.Proj R₁ σ₁ cr₁ sl₁ asc₁ 𝒜 i)
      = (@AlgebraicGeometry.Proj R₂ σ₂ cr₂ sl₂ asc₂ ℬ j)) :
    (@toProj σ₁ R₁ cr₁ sl₁ asc₁ 𝒜 i Y d
        (@classifyingHom σ₁ R₁ cr₁ sl₁ asc₁ 𝒜 i Y d L _ hd ψ hgen)) ≫ eqToHom hProj
      = @toProj σ₂ R₂ cr₂ sl₂ asc₂ ℬ j Y d
        (@classifyingHom σ₂ R₂ cr₂ sl₂ asc₂ ℬ j Y d L _ hd ψ' hgen') := by
  subst hR
  subst hσ
  obtain rfl := eq_of_heq hcr
  obtain rfl := eq_of_heq hsl
  obtain rfl := eq_of_heq h𝒜
  obtain rfl := AlgebraicGeometry.Proj.gradedRing_eq i j
  obtain rfl := eq_of_heq hψ
  simp

/-! ### The graded ring of global sections of a restriction -/

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (U : S.Opens)

/-- The `Proj` of the graded ring of global sections of `𝒜|_U` is that of the graded ring of
sections of `𝒜` over the image of the open `⊤` of `U`. -/
theorem restrict_ι_proj_image :
    AlgebraicGeometry.Proj ((A.restrict U.ι).grading (⊤ : U.toScheme.Opens))
      = AlgebraicGeometry.Proj (A.grading (U.ι ''ᵁ (⊤ : U.toScheme.Opens))) :=
  AlgebraicGeometry.Proj.congr_of_grading _ _ _ _
    (SheafGradedAlgebra.restrict_ι_sectionRing_image A U)
    (SheafGradedAlgebra.restrict_ι_addSubgroup_eq A U)
    (SheafGradedAlgebra.restrict_ι_commRing_heq A U)
    (SheafGradedAlgebra.restrict_ι_setLike_heq A U)
    (SheafGradedAlgebra.restrict_ι_grading_heq A U)

/-- The `Proj` of the graded ring of global sections of `𝒜|_U` is `Proj 𝒜(U)`. -/
theorem restrict_ι_proj :
    AlgebraicGeometry.Proj ((A.restrict U.ι).grading (⊤ : U.toScheme.Opens))
      = AlgebraicGeometry.Proj (A.grading U) :=
  (restrict_ι_proj_image A U).trans
    (AlgebraicGeometry.Proj.congr_index (fun W : S.Opens ↦ A.grading W) U.ι_image_top)

/-- The open `U_d` of `Proj Γ(U, 𝒜|_U)` is that of the `Proj` of the graded ring of sections of `𝒜`
over the image of the open `⊤` of `U`. -/
theorem restrict_ι_degreeOpen_heq_image (d : ℕ) :
    HEq (degreeOpen ((A.restrict U.ι).grading (⊤ : U.toScheme.Opens)) d)
      (degreeOpen (A.grading (U.ι ''ᵁ (⊤ : U.toScheme.Opens))) d) :=
  AlgebraicGeometry.Proj.degreeOpen_heq_congr _ _ _ _
    (SheafGradedAlgebra.restrict_ι_sectionRing_image A U)
    (SheafGradedAlgebra.restrict_ι_addSubgroup_eq A U)
    (SheafGradedAlgebra.restrict_ι_commRing_heq A U)
    (SheafGradedAlgebra.restrict_ι_setLike_heq A U)
    (SheafGradedAlgebra.restrict_ι_grading_heq A U) d

/-- The open `U_d` of `Proj Γ(U, 𝒜|_U)` is that of `Proj 𝒜(U)`. -/
theorem restrict_ι_degreeOpen_heq (d : ℕ) :
    HEq (degreeOpen ((A.restrict U.ι).grading (⊤ : U.toScheme.Opens)) d)
      (degreeOpen (A.grading U) d) :=
  (restrict_ι_degreeOpen_heq_image A U d).trans
    (AlgebraicGeometry.Proj.degreeOpen_heq_congr_index (fun W : S.Opens ↦ A.grading W)
      U.ι_image_top d)

/-! ### The structures of the two graded rings -/

/-- The types of additive subgroups of `Γ(U, 𝒜|_U)` and of `𝒜(U)` are equal. -/
theorem restrict_ι_addSubgroup_eq_top :
    (AddSubgroup ((A.restrict U.ι).sectionRing (⊤ : U.toScheme.Opens)) : Type u)
      = AddSubgroup (A.sectionRing U) :=
  congrArg (fun W : S.Opens ↦ (AddSubgroup (A.sectionRing W) : Type u)) U.ι_image_top

/-- The ring structures of `Γ(U, 𝒜|_U)` and of `𝒜(U)` are equal. -/
theorem restrict_ι_commRing_heq_top :
    HEq (inferInstance : CommRing ((A.restrict U.ι).sectionRing (⊤ : U.toScheme.Opens)))
      (inferInstance : CommRing (A.sectionRing U)) := by
  exact (SheafGradedAlgebra.restrict_ι_commRing_heq A U).trans
    (congr_arg_heq (fun W : S.Opens ↦ (inferInstance : CommRing (A.sectionRing W)))
      U.ι_image_top)

/-- The membership relations of the additive subgroups of `Γ(U, 𝒜|_U)` and of `𝒜(U)` are equal. -/
theorem restrict_ι_setLike_heq_top :
    HEq (inferInstance :
        SetLike (AddSubgroup ((A.restrict U.ι).sectionRing (⊤ : U.toScheme.Opens)))
          ((A.restrict U.ι).sectionRing (⊤ : U.toScheme.Opens)))
      (inferInstance : SetLike (AddSubgroup (A.sectionRing U)) (A.sectionRing U)) := by
  exact (SheafGradedAlgebra.restrict_ι_setLike_heq A U).trans
    (congr_arg_heq (fun W : S.Opens ↦
      (inferInstance : SetLike (AddSubgroup (A.sectionRing W)) (A.sectionRing W)))
      U.ι_image_top)

/-! ### The morphism to the chart given by a quadruple -/

/-- The morphism to `Proj 𝒜(U)` given by a quadruple for `𝒜|_U` is the one given by its triple,
taken as a triple for the graded ring `𝒜(U)`. -/
theorem Fd.toProj_chartEquiv_mk (hU : IsAffineOpen U) {k : ℕ} (hk : 0 < k) {T : Scheme.{u}}
    (f : T ⟶ U.toScheme) (P : Quadruple f (situationAlgebra (A.restrict U.ι)) (k : ℤ))
    {L : T.Modules} [DCAG.Ample.IsInvertibleModule T L] (hL : P.L = L)
    (ψ : VeroneseSections (A.grading U) k L)
    (hψ : HEq (veroneseSections P.twisting) ψ)
    (hgen : ⨆ g : A.grading U k,
      nonvanishingOpen T L (psiSection (A.grading U) ψ g) = ⊤) :
    toProj (A.grading U) (Fd.chartEquiv A U hU hk T (Fd.mk f P))
      = toProj (A.grading U) (classifyingHom (A.grading U) hk ψ hgen) := by
  subst hL
  have : IsAffine U.toScheme := hU
  have hqc : ∀ n : ℤ, ((situationAlgebra (A.restrict U.ι)).piece n).IsQuasicoherent :=
    fun n ↦ (A.restrict U.ι).isQuasicoherent n
  change (classifyingHom ((A.restrict U.ι).grading (⊤ : U.toScheme.Opens)) hk
          (veroneseSections P.twisting)
          (Quadruple.iSup_nonvanishingOpen_psiSection_eq_top hqc P)
        ≫ eqToHom (SheafGradedAlgebra.restrict_ι_degreeOpen_toScheme A U k))
      ≫ (degreeOpen (A.grading U) k).ι = _
  rw [Category.assoc, eqToHom_comp_ι (restrict_ι_proj A U)
    (restrict_ι_degreeOpen_heq A U k)
    (SheafGradedAlgebra.restrict_ι_degreeOpen_toScheme A U k), ← Category.assoc]
  exact toProj_classifyingHom_congr _ _ _ _
    (SheafGradedAlgebra.restrict_ι_sectionRing_top A U)
    (restrict_ι_addSubgroup_eq_top A U) (restrict_ι_commRing_heq_top A U)
    (restrict_ι_setLike_heq_top A U) (SheafGradedAlgebra.restrict_ι_grading_top A U)
    hk _ ψ hψ _ hgen (restrict_ι_proj A U)


/-! ### The comparison for two charts -/

/-- Let `Z ⊆ U` be affine opens and let quadruples for `𝒜|_Z` and `𝒜|_U` have the same invertible
sheaf. If the triple for `𝒜(U)` is the composite of the triple for `𝒜(Z)` with the restriction
`𝒜(U) ⟶ 𝒜(Z)`, then the morphism to `Proj 𝒜(Z)` followed by `Proj 𝒜(Z) ⟶ Proj 𝒜(U)` is the morphism
to `Proj 𝒜(U)`. -/
theorem Fd.toProj_chartEquiv_comp_projInclusionMap {Z : S.Opens} (hZU : Z ≤ U)
    (hZ : IsAffineOpen Z) (hU : IsAffineOpen U) {k : ℕ} (hk : 0 < k) {T : Scheme.{u}}
    {L : T.Modules} [DCAG.Ample.IsInvertibleModule T L]
    (fZ : T ⟶ Z.toScheme) (PZ : Quadruple fZ (situationAlgebra (A.restrict Z.ι)) (k : ℤ))
    (fU : T ⟶ U.toScheme) (PU : Quadruple fU (situationAlgebra (A.restrict U.ι)) (k : ℤ))
    (hLZ : PZ.L = L) (hLU : PU.L = L)
    (ψ : VeroneseSections (A.grading Z) k L)
    (hψZ : HEq (veroneseSections PZ.twisting) ψ)
    (hψU : HEq (veroneseSections PU.twisting)
      (ProjChartGradedClassifying.comapVeronese (A.res hZU) ψ))
    (hgen : ⨆ g : A.grading U k, nonvanishingOpen T L
      (psiSection (A.grading U) (ProjChartGradedClassifying.comapVeronese (A.res hZU) ψ) g) = ⊤) :
    toProj (A.grading Z) (Fd.chartEquiv A Z hZ hk T (Fd.mk fZ PZ))
        ≫ RelativeProj.projInclusionMap A Z U hZU hZ hU
      = toProj (A.grading U) (Fd.chartEquiv A U hU hk T (Fd.mk fU PU)) := by
  rw [Fd.toProj_chartEquiv_mk A Z hZ hk fZ PZ hLZ ψ hψZ
      (ProjChartGradedClassifying.iSup_nonvanishingOpen_psiSection_comapVeronese
        (A.res hZU) ψ hgen),
    Fd.toProj_chartEquiv_mk A U hU hk fU PU hLU _ hψU hgen]
  exact ProjChartGradedClassifying.toProj_classifyingHom_comp_projInclusionMap A hZU hZ hU ψ hk
    hgen


/-! ### The class for the restriction to an open of the base -/

/-- Let `V` be an open of `S` and `g : T ⟶ V`. A class of quadruples for `𝒜` over the composite
`T ⟶ V ⟶ S` gives an element of `F_d(T)` for the restriction `𝒜|_V`. -/
def Fd.chartClass (V : S.Opens) {k : ℤ} {T : Scheme.{u}} (gV : T ⟶ V.toScheme)
    (q : Quotient (Quadruple.setoid (gV ≫ V.ι) (situationAlgebra A) k)) :
    Fd (situationAlgebra (A.restrict V.ι)) k T :=
  Fd.pullbackRestrictEquiv A V.ι k T (Fd.baseChangeDownQ V.ι (situationAlgebra A) k gV q)

/-- The morphism to `V` of this element is `g`. -/
@[simp] theorem Fd.chartClass_fst (V : S.Opens) {k : ℤ} {T : Scheme.{u}} (gV : T ⟶ V.toScheme)
    (q : Quotient (Quadruple.setoid (gV ≫ V.ι) (situationAlgebra A) k)) :
    (Fd.chartClass A V gV q).1 = gV := rfl

/-- The element given by the class of a quadruple is the class of the quadruple for the inverse
image of `𝒜` on `V`, transported along the isomorphism of the inverse image with the restriction
`𝒜|_V`. -/
theorem Fd.chartClass_mk (V : S.Opens) {k : ℤ} {T : Scheme.{u}} (gV : T ⟶ V.toScheme)
    (P : Quadruple (gV ≫ V.ι) (situationAlgebra A) k) :
    Fd.chartClass A V gV (Quotient.mk _ P)
      = Fd.mk gV ((P.baseChangeDown V.ι gV (situationAlgebra A) k).algebraTransport
          (unitalHomInverse (restrictPullbackUnitalHom A V.ι)
            (isIso_restrictPullbackUnitalHom_app_forall A V.ι))
          (isIso_unitalHomInverse_app (restrictPullbackUnitalHom A V.ι)
            (isIso_restrictPullbackUnitalHom_app_forall A V.ι))) := rfl

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
