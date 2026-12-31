/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/ChartClassComap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartClassVeronese

/-!
# The triples of a quadruple on two opens of the base

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S` and `Z ⊆ U` opens of `S`. A quadruple for
`𝒜` over a morphism `T ⟶ S` with image in `Z` gives triples for the graded rings `𝒜(Z)` and `𝒜(U)`.
The second is the composite of the first with the restriction `𝒜(U) ⟶ 𝒜(Z)`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.chartTwisting`: the map of the quadruple for the
  restriction `𝒜|_V`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.veroneseSections_toFun_heq`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.exists_veroneseSections_heq`: triples for equal
  graded rings correspond.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.chartVeronese_eq_comap`: the comparison of the
  triples for `𝒜(Z)` and `𝒜(U)`.

## References

* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01NT](https://stacks.math.columbia.edu/tag/01NT)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry DCAG.RingedSpace RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.CoherentMulSections (powCompare)
open DCAG.AlgebraicGeometry.ProjChartFromRatios
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u v

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

/-! ### Restriction along an identity -/

/-- The restriction of a section along an identity is the section. -/
theorem restrictₛₗ_id_apply {C : Type*} [Category C] {R : Cᵒᵖ ⥤ RingCat.{v}}
    (M : PresheafOfModules.{u} R) {X : Cᵒᵖ} (x : M.obj X) : M.restrictₛₗ (𝟙 X) x = x := by
  simp

/-! ### Extensionality of triples -/

/-- A family of maps of a triple is determined by its components. -/
theorem veroneseSections_ext {σ : Type v} {R : Type u} [CommRing R] [SetLike σ R]
    [AddSubgroupClass σ R] {𝒜 : ℕ → σ} [GradedRing 𝒜] {d : ℕ} {Y : Scheme.{u}}
    {L : Y.Modules} {ψ ψ' : VeroneseSections 𝒜 d L}
    (h : ∀ (n : ℕ) (x : 𝒜 (n * d)), ψ.toFun n x = ψ'.toFun n x) : ψ = ψ' := by
  suffices hs : ∀ χ χ' : VeroneseSections 𝒜 d L, χ.toFun = χ'.toFun → χ = χ' from
    hs ψ ψ' (funext fun n ↦ AddMonoidHom.ext (h n))
  rintro ⟨t, hm⟩ ⟨t', hm'⟩ ht
  obtain rfl : t = t' := ht
  rfl

/-! ### Triples for equal graded rings -/

/-- For equal graded rings, triples that correspond have components that correspond. The equalities
of the rings, of the types of the graded pieces, of the structures and of the gradings are separate
hypotheses. -/
theorem veroneseSections_toFun_heq {σ₁ σ₂ : Type v} {R₁ R₂ : Type u}
    [cr₁ : CommRing R₁] [cr₂ : CommRing R₂] [sl₁ : SetLike σ₁ R₁] [sl₂ : SetLike σ₂ R₂]
    [asc₁ : AddSubgroupClass σ₁ R₁] [asc₂ : AddSubgroupClass σ₂ R₂]
    (𝒜 : ℕ → σ₁) (ℬ : ℕ → σ₂) (i : GradedRing 𝒜) (j : GradedRing ℬ)
    (hR : R₁ = R₂) (hσ : σ₁ = σ₂) (hcr : HEq cr₁ cr₂) (hsl : HEq sl₁ sl₂) (h𝒜 : HEq 𝒜 ℬ)
    {d : ℕ} {Y : Scheme.{u}} {L : Y.Modules}
    (ψ : @VeroneseSections σ₁ R₁ cr₁ sl₁ asc₁ 𝒜 i d Y L)
    (ψ' : @VeroneseSections σ₂ R₂ cr₂ sl₂ asc₂ ℬ j d Y L) (hψ : HEq ψ ψ')
    (n : ℕ) (x : 𝒜 (n * d)) (y : ℬ (n * d)) (hxy : HEq x y) :
    ψ.toFun n x = ψ'.toFun n y := by
  subst hR
  subst hσ
  obtain rfl := eq_of_heq hcr
  obtain rfl := eq_of_heq hsl
  obtain rfl := eq_of_heq h𝒜
  obtain rfl := AlgebraicGeometry.Proj.gradedRing_eq i j
  obtain rfl := eq_of_heq hψ
  obtain rfl := eq_of_heq hxy
  rfl

/-- For equal graded rings, a triple for one gives a corresponding triple for the other. -/
theorem exists_veroneseSections_heq {σ₁ σ₂ : Type v} {R₁ R₂ : Type u}
    [cr₁ : CommRing R₁] [cr₂ : CommRing R₂] [sl₁ : SetLike σ₁ R₁] [sl₂ : SetLike σ₂ R₂]
    [asc₁ : AddSubgroupClass σ₁ R₁] [asc₂ : AddSubgroupClass σ₂ R₂]
    (𝒜 : ℕ → σ₁) (ℬ : ℕ → σ₂) (i : GradedRing 𝒜) (j : GradedRing ℬ)
    (hR : R₁ = R₂) (hσ : σ₁ = σ₂) (hcr : HEq cr₁ cr₂) (hsl : HEq sl₁ sl₂) (h𝒜 : HEq 𝒜 ℬ)
    {d : ℕ} {Y : Scheme.{u}} {L : Y.Modules}
    (ψ : @VeroneseSections σ₁ R₁ cr₁ sl₁ asc₁ 𝒜 i d Y L) :
    ∃ ψ' : @VeroneseSections σ₂ R₂ cr₂ sl₂ asc₂ ℬ j d Y L, HEq ψ ψ' := by
  subst hR
  subst hσ
  obtain rfl := eq_of_heq hcr
  obtain rfl := eq_of_heq hsl
  obtain rfl := eq_of_heq h𝒜
  obtain rfl := AlgebraicGeometry.Proj.gradedRing_eq i j
  exact ⟨ψ, HEq.rfl⟩

/-! ### Triples for the global sections of a restriction -/

section Restrict

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (U : S.Opens) {U' : S.Opens} {k : ℕ}
  {T : Scheme.{u}} (L : T.Modules)

/-- Let `U'` be the image of `U` in `S`. Corresponding triples for the graded ring of global
sections of `𝒜|_U` and for `𝒜(U')` have components that correspond. -/
theorem veroneseSections_restrict_toFun_heq
    (hU' : U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier) = U')
    (ψ : VeroneseSections ((A.restrict U.ι).grading (⊤ : U.toScheme.Opens)) k L)
    (ψ' : VeroneseSections (A.grading U') k L) (hψ : HEq ψ ψ') (n : ℕ)
    (x : (A.restrict U.ι).grading (⊤ : U.toScheme.Opens) (n * k))
    (y : A.grading U' (n * k)) (hxy : HEq x y) :
    ψ.toFun n x = ψ'.toFun n y := by
  subst hU'
  exact veroneseSections_toFun_heq _ _ _ _
    (SheafGradedAlgebra.restrict_ι_sectionRing_image A U)
    (SheafGradedAlgebra.restrict_ι_addSubgroup_eq A U)
    (SheafGradedAlgebra.restrict_ι_commRing_heq A U)
    (SheafGradedAlgebra.restrict_ι_setLike_heq A U)
    (SheafGradedAlgebra.restrict_ι_grading_heq A U) ψ ψ' hψ n x y hxy

/-- Let `U'` be the image of `U` in `S`. A triple for the graded ring of global sections of `𝒜|_U`
gives a corresponding triple for `𝒜(U')`. -/
theorem exists_veroneseSections_restrict
    (hU' : U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier) = U')
    (ψ : VeroneseSections ((A.restrict U.ι).grading (⊤ : U.toScheme.Opens)) k L) :
    ∃ ψ' : VeroneseSections (A.grading U') k L, HEq ψ ψ' := by
  subst hU'
  exact exists_veroneseSections_heq _ _ _ _
    (SheafGradedAlgebra.restrict_ι_sectionRing_image A U)
    (SheafGradedAlgebra.restrict_ι_addSubgroup_eq A U)
    (SheafGradedAlgebra.restrict_ι_commRing_heq A U)
    (SheafGradedAlgebra.restrict_ι_setLike_heq A U)
    (SheafGradedAlgebra.restrict_ι_grading_heq A U) ψ

/-- Corresponding triples for the graded ring of global sections of `𝒜|_U` and for the sections of
`𝒜` over the image of `U` have the same values. -/
theorem veroneseSections_restrict_toFun_image
    (ψ : VeroneseSections ((A.restrict U.ι).grading (⊤ : U.toScheme.Opens)) k L)
    (ψ' : VeroneseSections
      (A.grading (U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier))) k L)
    (hψ : HEq ψ ψ') (n : ℕ)
    (y : A.grading (U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier)) (n * k)) :
    ψ.toFun n y = ψ'.toFun n y :=
  veroneseSections_restrict_toFun_heq A U L rfl ψ ψ' hψ n y y HEq.rfl

end Restrict

/-! ### Maps over equal morphisms -/

namespace Twisting

variable {T S : Scheme.{u}}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- Let `g = g'` be morphisms `T ⟶ S`. Corresponding maps `ψ` over `g` and `g'` have the same values
on sections. -/
theorem sectionHom_heq {g g' : T ⟶ S} (hg : g = g') (χ : Twisting g A d L)
    (χ' : Twisting g' A d L) (hχ : HEq χ χ') (i : ℤ)
    (W : (Opens S.toRingedSpace.carrier)ᵒᵖ) (x : (A.piece (i * d)).val.obj W)
    (e : ((opensMap (ringedSpaceHom g)).op.obj W) ⟶ ((opensMap (ringedSpaceHom g')).op.obj W)) :
    χ'.sectionHom i W x
      = ((laurent L).piece i).val.restrictₛₗ e (χ.sectionHom i W x) := by
  subst hg
  obtain rfl := eq_of_heq hχ
  refine Eq.trans ?_ (congrArg
    (fun r ↦ ((laurent L).piece i).val.restrictₛₗ r (χ.sectionHom i W x))
    (Subsingleton.elim (𝟙 ((opensMap (ringedSpaceHom g)).op.obj W)) e))
  exact (restrictₛₗ_id_apply ((laurent L).piece i).val (χ.sectionHom i W x)).symm

end Twisting

/-! ### The map for the restriction to an open -/

section Chart

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (V : S.Opens) {k : ℕ} {T : Scheme.{u}}
  (gV : T ⟶ V.toScheme) {L : T.Modules} [DCAG.Ample.IsInvertibleModule T L]

/-- Let `χ` be a map for `𝒜` over `T ⟶ V ⟶ S`. This is the map for the restriction `𝒜|_V`. -/
def chartTwisting (χ : Twisting (gV ≫ V.ι) (situationAlgebra A) (k : ℤ) L) :
    Twisting gV (situationAlgebra (A.restrict V.ι)) (k : ℤ) L :=
  Twisting.algebraTransport
    (unitalHomInverse (restrictPullbackUnitalHom A V.ι)
      (isIso_restrictPullbackUnitalHom_app_forall A V.ι))
    (χ.baseChangeDown V.ι gV (situationAlgebra A) (k : ℤ))

/-- The triple of the map for the restriction `𝒜|_V` sends an element `a` of degree `n d` to the
image of `a` under `χ`, under the isomorphism of the two descriptions of `L^{⊗n}`. -/
theorem veroneseSections_chartTwisting'
    (χ : Twisting (gV ≫ V.ι) (situationAlgebra A) (k : ℤ) L) (n : ℕ)
    (a : (A.restrict V.ι).grading (⊤ : V.toScheme.Opens) (n * k))
    (e : (op ((opensMap (ringedSpaceHom (gV ≫ V.ι))).obj
            (V.ι ''ᵁ (⊤ : Opens V.toScheme.toRingedSpace.carrier)))
          : (Opens T.toRingedSpace.carrier)ᵒᵖ) ⟶ op (⊤ : Opens T.toRingedSpace.carrier)) :
    (veroneseSections (chartTwisting A V gV χ)).toFun n a
      = (powCompare L n).inv.app ⊤
          (((laurent L).piece (n : ℤ)).val.restrictₛₗ e
            (χ.sectionHom (n : ℤ)
              (op (V.ι ''ᵁ (⊤ : Opens V.toScheme.toRingedSpace.carrier)))
              ((a : (A.restrict V.ι).sectionRing (⊤ : V.toScheme.Opens)) (n * k)))) :=
  veroneseSections_chartTwisting A V gV χ n a e

end Chart

/-! ### The comparison for two opens -/

section Comap

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) {Z U : S.Opens} {k : ℕ} {T : Scheme.{u}}
  (gZ : T ⟶ Z.toScheme) (gU : T ⟶ U.toScheme) {L : T.Modules}
  [DCAG.Ample.IsInvertibleModule T L]

/-- Let `g = g'` be morphisms `T ⟶ S` and let `χ`, `χ'` be corresponding maps over them. The value
of `χ'` on the restriction of a section `a` is the restriction of the value of `χ` on `a`. -/
private theorem sectionHom_resPiece_of_heq {g g' : T ⟶ S} (hg : g = g')
    (χ : Twisting g (situationAlgebra A) (k : ℤ) L)
    (χ' : Twisting g' (situationAlgebra A) (k : ℤ) L) (hχ : HEq χ χ') (n : ℕ)
    {W W' : S.Opens} (h : W' ≤ W) (a : A.sectionPieces W (n * k)) :
    χ'.sectionHom (n : ℤ) (op W') (A.resPiece h (n * k) a)
      = ((laurent L).piece (n : ℤ)).val.restrictₛₗ
          (eqToHom (congrArg (fun w : T ⟶ S ↦ ((opensMap (ringedSpaceHom w)).op.obj (op W')
            : (Opens T.toRingedSpace.carrier)ᵒᵖ)) hg))
          (((laurent L).piece (n : ℤ)).val.restrictₛₗ
            ((opensMap (ringedSpaceHom g)).op.map (homOfLE h).op)
            (χ.sectionHom (n : ℤ) (op W) a)) :=
  (Twisting.sectionHom_heq hg χ χ' hχ (n : ℤ) (op W') (A.resPiece h (n * k) a) _).trans
    (congrArg (fun z ↦ ((laurent L).piece (n : ℤ)).val.restrictₛₗ _ z)
      (sectionHom_resPiece A χ n h a))

/-- Let the image of `Z` in `S` be contained in that of `U` and let a map for `𝒜` be given over a
morphism `T ⟶ S` that factors through `Z` and `U`. If a homogeneous element `b` for `Z` is the
restriction of an element `a` for `U`, then the triple for `𝒜|_Z` has on `b` the value of the triple
for `𝒜|_U` on `a`. -/
theorem veroneseSections_chartTwisting_toFun_res
    (hZU : Z.ι ''ᵁ (⊤ : Opens Z.toScheme.toRingedSpace.carrier)
      ≤ U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier))
    (hbase : gU ≫ U.ι = gZ ≫ Z.ι)
    (χU : Twisting (gU ≫ U.ι) (situationAlgebra A) (k : ℤ) L)
    (χZ : Twisting (gZ ≫ Z.ι) (situationAlgebra A) (k : ℤ) L) (hχ : HEq χU χZ) (n : ℕ)
    (a : (A.restrict U.ι).grading (⊤ : U.toScheme.Opens) (n * k))
    (b : (A.restrict Z.ι).grading (⊤ : Z.toScheme.Opens) (n * k))
    (hab : (b : (A.restrict Z.ι).sectionRing (⊤ : Z.toScheme.Opens)) (n * k)
      = A.resPiece hZU (n * k)
          ((a : (A.restrict U.ι).sectionRing (⊤ : U.toScheme.Opens)) (n * k))) :
    (veroneseSections (chartTwisting A Z gZ χZ)).toFun n b
      = (veroneseSections (chartTwisting A U gU χU)).toFun n a := by
  set eZ := (homOfLE (top_le_preimage_image_top (V := Z) (gV := gZ))).op
  set eU := (homOfLE (top_le_preimage_image_top (V := U) (gV := gU))).op
  let mU := (opensMap (ringedSpaceHom (gU ≫ U.ι))).op.map (homOfLE hZU).op
  let e₁ := eqToHom (congrArg (fun w : T ⟶ S ↦ ((opensMap (ringedSpaceHom w)).op.obj
    (op (Z.ι ''ᵁ (⊤ : Opens Z.toScheme.toRingedSpace.carrier)))
      : (Opens T.toRingedSpace.carrier)ᵒᵖ)) hbase)
  refine Eq.trans (veroneseSections_chartTwisting' A Z gZ χZ n b eZ) ?_
  refine Eq.trans ?_ (veroneseSections_chartTwisting' A U gU χU n a eU).symm
  refine congrArg (fun z ↦ (powCompare L n).inv.app ⊤ z) ?_
  refine Eq.trans (congrArg
    (fun y ↦ ((laurent L).piece (n : ℤ)).val.restrictₛₗ eZ
      (χZ.sectionHom (n : ℤ)
        (op (Z.ι ''ᵁ (⊤ : Opens Z.toScheme.toRingedSpace.carrier))) y)) hab) ?_
  refine Eq.trans (congrArg
    (fun z ↦ ((laurent L).piece (n : ℤ)).val.restrictₛₗ eZ z)
    (sectionHom_resPiece_of_heq A hbase χU χZ hχ n hZU _)) ?_
  refine Eq.trans
    (PresheafOfModules.map_comp_apply ((laurent L).piece (n : ℤ)).val e₁ eZ _).symm ?_
  refine Eq.trans
    (PresheafOfModules.map_comp_apply ((laurent L).piece (n : ℤ)).val mU (e₁ ≫ eZ) _).symm ?_
  exact congrArg (fun r ↦ ((laurent L).piece (n : ℤ)).val.restrictₛₗ r _)
    (Subsingleton.elim _ eU)

/-- Under the same hypotheses, the triple for `𝒜|_Z` has on the restriction of an element `y` the
value of the triple for `𝒜|_U` on `y`. -/
theorem veroneseSections_chartTwisting_toFun_comap
    (hZU : Z.ι ''ᵁ (⊤ : Opens Z.toScheme.toRingedSpace.carrier)
      ≤ U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier))
    (hbase : gU ≫ U.ι = gZ ≫ Z.ι)
    (χU : Twisting (gU ≫ U.ι) (situationAlgebra A) (k : ℤ) L)
    (χZ : Twisting (gZ ≫ Z.ι) (situationAlgebra A) (k : ℤ) L) (hχ : HEq χU χZ) (n : ℕ)
    (y : A.grading (U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier)) (n * k)) :
    (veroneseSections (chartTwisting A Z gZ χZ)).toFun n
        ⟨A.res hZU (y : A.sectionRing (U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier))),
          GradedRingHom.map_mem (A.res hZU) y.2⟩
      = (veroneseSections (chartTwisting A U gU χU)).toFun n y :=
  veroneseSections_chartTwisting_toFun_res A gZ gU hZU hbase χU χZ hχ n y _
    (A.resRingHom_apply hZU
      (y : A.sectionRing (U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier))) (n * k))

/-- Under the same hypotheses, the components of the triple for the sections of `𝒜` over the image
of `U` are the composites of those for the image of `Z` with the restriction. -/
theorem chartVeronese_image_toFun_eq_comap_toFun
    (hZU : Z.ι ''ᵁ (⊤ : Opens Z.toScheme.toRingedSpace.carrier)
      ≤ U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier))
    (hbase : gU ≫ U.ι = gZ ≫ Z.ι)
    (χU : Twisting (gU ≫ U.ι) (situationAlgebra A) (k : ℤ) L)
    (χZ : Twisting (gZ ≫ Z.ι) (situationAlgebra A) (k : ℤ) L) (hχ : HEq χU χZ)
    (ψZ : VeroneseSections
      (A.grading (Z.ι ''ᵁ (⊤ : Opens Z.toScheme.toRingedSpace.carrier))) k L)
    (ψU : VeroneseSections
      (A.grading (U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier))) k L)
    (hψZ : HEq (veroneseSections (chartTwisting A Z gZ χZ)) ψZ)
    (hψU : HEq (veroneseSections (chartTwisting A U gU χU)) ψU)
    (n : ℕ)
    (y : A.grading (U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier)) (n * k)) :
    ψU.toFun n y = (ProjChartGradedClassifying.comapVeronese (A.res hZU) ψZ).toFun n y :=
  ((veroneseSections_restrict_toFun_image A U L _ ψU hψU n y).symm.trans
      (veroneseSections_chartTwisting_toFun_comap A gZ gU hZU hbase χU χZ hχ n y).symm).trans
    (veroneseSections_restrict_toFun_image A Z L _ ψZ hψZ n _)

/-- Let `Z' ⊆ U'` be the images of `Z` and `U` in `S`. Under the same hypotheses, the components of
the triple for `𝒜(U')` are the composites of those for `𝒜(Z')` with the restriction. -/
theorem chartVeronese_toFun_eq_comap_toFun {Z' U' : S.Opens}
    (hZ' : Z.ι ''ᵁ (⊤ : Opens Z.toScheme.toRingedSpace.carrier) = Z')
    (hU' : U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier) = U') (hZU : Z' ≤ U')
    (hbase : gU ≫ U.ι = gZ ≫ Z.ι)
    (χU : Twisting (gU ≫ U.ι) (situationAlgebra A) (k : ℤ) L)
    (χZ : Twisting (gZ ≫ Z.ι) (situationAlgebra A) (k : ℤ) L) (hχ : HEq χU χZ)
    (ψZ : VeroneseSections (A.grading Z') k L) (ψU : VeroneseSections (A.grading U') k L)
    (hψZ : HEq (veroneseSections (chartTwisting A Z gZ χZ)) ψZ)
    (hψU : HEq (veroneseSections (chartTwisting A U gU χU)) ψU)
    (n : ℕ) (y : A.grading U' (n * k)) :
    ψU.toFun n y = (ProjChartGradedClassifying.comapVeronese (A.res hZU) ψZ).toFun n y := by
  subst hZ'
  subst hU'
  exact chartVeronese_image_toFun_eq_comap_toFun A gZ gU hZU hbase χU χZ hχ ψZ ψU hψZ hψU n y

/-- Let `Z' ⊆ U'` be the images of `Z` and `U` in `S` and let a map for `𝒜` be given over a morphism
`T ⟶ S` that factors through `Z` and `U`. The triple for `𝒜(U')` is the composite of the triple for
`𝒜(Z')` with the restriction `𝒜(U') ⟶ 𝒜(Z')`. -/
theorem chartVeronese_eq_comap {Z' U' : S.Opens}
    (hZ' : Z.ι ''ᵁ (⊤ : Opens Z.toScheme.toRingedSpace.carrier) = Z')
    (hU' : U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier) = U') (hZU : Z' ≤ U')
    (hbase : gU ≫ U.ι = gZ ≫ Z.ι)
    (χU : Twisting (gU ≫ U.ι) (situationAlgebra A) (k : ℤ) L)
    (χZ : Twisting (gZ ≫ Z.ι) (situationAlgebra A) (k : ℤ) L) (hχ : HEq χU χZ)
    (ψZ : VeroneseSections (A.grading Z') k L) (ψU : VeroneseSections (A.grading U') k L)
    (hψZ : HEq (veroneseSections (chartTwisting A Z gZ χZ)) ψZ)
    (hψU : HEq (veroneseSections (chartTwisting A U gU χU)) ψU) :
    ψU = ProjChartGradedClassifying.comapVeronese (A.res hZU) ψZ :=
  veroneseSections_ext fun n y ↦
    chartVeronese_toFun_eq_comap_toFun A gZ gU hZ' hU' hZU hbase χU χZ hχ ψZ ψU hψZ hψU n y

/-- Let `Z ⊆ U` be opens of `S` and let a map for `𝒜` be given over a morphism `T ⟶ S` that factors
through `Z` and `U`. The triple for `𝒜|_U` is the composite of the triple for `𝒜(Z)` with the
restriction `𝒜(U) ⟶ 𝒜(Z)`. -/
theorem heq_comapVeronese_chartTwisting (hZU : Z ≤ U) (hbase : gU ≫ U.ι = gZ ≫ Z.ι)
    (χU : Twisting (gU ≫ U.ι) (situationAlgebra A) (k : ℤ) L)
    (χZ : Twisting (gZ ≫ Z.ι) (situationAlgebra A) (k : ℤ) L) (hχ : HEq χU χZ)
    (ψZ : VeroneseSections (A.grading Z) k L)
    (hψZ : HEq (veroneseSections (chartTwisting A Z gZ χZ)) ψZ) :
    HEq (veroneseSections (chartTwisting A U gU χU))
      (ProjChartGradedClassifying.comapVeronese (A.res hZU) ψZ) := by
  obtain ⟨ψU, hψU⟩ := exists_veroneseSections_restrict A U L U.ι_image_top
    (veroneseSections (chartTwisting A U gU χU))
  exact hψU.trans (heq_of_eq (chartVeronese_eq_comap A gZ gU Z.ι_image_top U.ι_image_top hZU
    hbase χU χZ hχ ψZ ψU hψZ hψU))

end Comap

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
