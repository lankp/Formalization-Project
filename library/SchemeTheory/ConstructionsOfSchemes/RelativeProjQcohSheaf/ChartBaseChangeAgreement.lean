/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/ChartBaseChangeAgreement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBaseChangeTwist.SectionIso
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartAgreement
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.SituationRestrict

/-!
# Quadruples for an inverse image and morphisms to the relative `Proj`

Let `g : S' ⟶ S` be a morphism of schemes and `𝒜` a quasi-coherent graded algebra on `S`. A
quadruple for `g^*𝒜` gives a quadruple for `𝒜`. The morphism to the relative `Proj` of `𝒜` that it
gives is the composite of the morphism to the relative `Proj` of `g^*𝒜` with the base-change
morphism.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.veroneseSections_chartTwisting_toFun_baseChange`:
  the comparison of the triples.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.`
  `Fd.toProj_chartEquiv_chartClass_comp_projMap_baseChange`:
  the statement for affine opens `V'` and `V` and `Proj` of `𝒜(V) ⟶ (g^*𝒜)(V')`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartHom_comp_baseChangeHom`: the statement for
  the relative `Proj`.

## References

* [Stacks Project, Tag 01NT](https://stacks.math.columbia.edu/tag/01NT)
* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01O3](https://stacks.math.columbia.edu/tag/01O3)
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
open DCAG.NonvanishingOpen (nonvanishingOpen)

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

section BaseChange

variable {S S' : Scheme.{u}} (A : SheafGradedAlgebra S) (g : S' ⟶ S)
  {U : S.Opens} {U' : S'.Opens} {k : ℕ} {T : Scheme.{u}}
  (gU : T ⟶ U.toScheme) (gU' : T ⟶ U'.toScheme) {L : T.Modules}
  [DCAG.Ample.IsInvertibleModule T L]

/-- A map `χ'` for `g^*𝒜` sends the inverse image of a section of `𝒜` to the restriction of the
image of the section under the corresponding map for `𝒜`. -/
private theorem sectionHom_pullbackSection
    (χ' : Twisting (gU' ≫ U'.ι) (situationAlgebra (A.pullback g)) (k : ℤ) L) (n : ℕ)
    {W : S.Opens} {W' : S'.Opens} (hW : W' ≤ g ⁻¹ᵁ W)
    (a : (A.piece ((n * k : ℕ) : ℤ)).val.obj (op W)) :
    χ'.sectionHom (n : ℤ) (op W')
        (Scheme.Modules.pullbackSection g (A.piece ((n * k : ℕ) : ℤ)) W W' hW a) =
      ((laurent L).piece (n : ℤ)).val.restrictₛₗ
        ((opensMap (ringedSpaceHom (gU' ≫ U'.ι))).op.map (homOfLE hW).op)
        ((χ'.baseChangeUp g (gU' ≫ U'.ι) (situationAlgebra A) (k : ℤ)).sectionHom (n : ℤ)
          (op W) a) :=
  (Twisting.sectionHom_restrict χ' (n : ℤ) (homOfLE hW).op
      (Twisting.baseUnit g (situationAlgebra A) ((n : ℤ) * (k : ℤ)) (op W) a)).trans
    (congrArg (fun z ↦ ((laurent L).piece (n : ℤ)).val.restrictₛₗ
        ((opensMap (ringedSpaceHom (gU' ≫ U'.ι))).op.map (homOfLE hW).op) z)
      (Twisting.baseChangeUp_sectionHom g (gU' ≫ U'.ι) (situationAlgebra A) (k : ℤ) χ'
        (n : ℤ) (op W) a).symm)

/-- Let a map `χ'` for `g^*𝒜` be given over `T ⟶ U' ⟶ S'` and let `χ` be the corresponding map for
`𝒜` over `T ⟶ U ⟶ S`. The triple of `χ'` at the inverse image of a section `a` of degree `n d` is
the triple of `χ` at `a`. -/
theorem veroneseSections_chartTwisting_toFun_baseChange
    (hUU : U'.ι ''ᵁ (⊤ : Opens U'.toScheme.toRingedSpace.carrier) ≤
      g ⁻¹ᵁ (U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier)))
    (hbase : (gU' ≫ U'.ι) ≫ g = gU ≫ U.ι)
    (χU : Twisting (gU ≫ U.ι) (situationAlgebra A) (k : ℤ) L)
    (χ' : Twisting (gU' ≫ U'.ι) (situationAlgebra (A.pullback g)) (k : ℤ) L)
    (hχ : HEq (χ'.baseChangeUp g (gU' ≫ U'.ι) (situationAlgebra A) (k : ℤ)) χU) (n : ℕ)
    (a : (A.restrict U.ι).grading (⊤ : U.toScheme.Opens) (n * k))
    (b : ((A.pullback g).restrict U'.ι).grading (⊤ : U'.toScheme.Opens) (n * k))
    (hab : (b : ((A.pullback g).restrict U'.ι).sectionRing (⊤ : U'.toScheme.Opens)) (n * k)
      = Scheme.Modules.pullbackSection g (A.piece ((n * k : ℕ) : ℤ))
          (U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier))
          (U'.ι ''ᵁ (⊤ : Opens U'.toScheme.toRingedSpace.carrier)) hUU
          ((a : (A.restrict U.ι).sectionRing (⊤ : U.toScheme.Opens)) (n * k))) :
    (veroneseSections (chartTwisting (A.pullback g) U' gU' χ')).toFun n b
      = (veroneseSections (chartTwisting A U gU χU)).toFun n a := by
  set a' := (a : (A.restrict U.ι).sectionRing (⊤ : U.toScheme.Opens)) (n * k)
  set χb := χ'.baseChangeUp g (gU' ≫ U'.ι) (situationAlgebra A) (k : ℤ)
  set X := χb.sectionHom (n : ℤ) (op (U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier))) a'
  set eU' := (homOfLE (top_le_preimage_image_top (V := U') (gV := gU'))).op
  set eU := (homOfLE (top_le_preimage_image_top (V := U) (gV := gU))).op
  set mU := (opensMap (ringedSpaceHom (gU' ≫ U'.ι))).op.map (homOfLE hUU).op
  set e₁ := eqToHom (congrArg
    (fun w : T ⟶ S ↦ ((opensMap (ringedSpaceHom w)).op.obj
      (op (U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier)))
        : (Opens T.toRingedSpace.carrier)ᵒᵖ)) hbase)
  have hUcomp : χU.sectionHom (n : ℤ)
        (op (U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier))) a'
      = ((laurent L).piece (n : ℤ)).val.restrictₛₗ e₁ X :=
    Twisting.sectionHom_heq hbase χb χU hχ (n : ℤ)
      (op (U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier))) a' e₁
  refine ((veroneseSections_chartTwisting' (A.pullback g) U' gU' χ' n b eU').trans (congrArg
    (fun z ↦ (powCompare L n).inv.app ⊤ z) ?_)).trans
      (veroneseSections_chartTwisting' A U gU χU n a eU).symm
  refine Eq.trans (congrArg
    (fun y ↦ ((laurent L).piece (n : ℤ)).val.restrictₛₗ eU'
      (χ'.sectionHom (n : ℤ)
        (op (U'.ι ''ᵁ (⊤ : Opens U'.toScheme.toRingedSpace.carrier))) y)) hab) ?_
  refine Eq.trans (congrArg
    (fun z ↦ ((laurent L).piece (n : ℤ)).val.restrictₛₗ eU' z)
    (sectionHom_pullbackSection A g gU' χ' n hUU a')) ?_
  refine Eq.trans ?_ (congrArg
    (fun z ↦ ((laurent L).piece (n : ℤ)).val.restrictₛₗ eU z) hUcomp).symm
  exact (PresheafOfModules.map_comp_apply _ mU eU' X).symm.trans
    ((congrArg (fun r ↦ ((laurent L).piece (n : ℤ)).val.restrictₛₗ r X)
      (Subsingleton.elim _ _)).trans (PresheafOfModules.map_comp_apply _ e₁ eU X))

/-- The homomorphism `𝒜(U) ⟶ (g^*𝒜)(U')` sends a section of degree `m` to its inverse image. -/
theorem sectionBaseChange_apply_of_mem (UZ : S.AffineZariskiSite) (UZ' : S'.AffineZariskiSite)
    (h : UZ'.toOpens ≤ g ⁻¹ᵁ UZ.toOpens) {m : ℕ} (y : A.sectionRing UZ.toOpens)
    (hy : y ∈ A.grading UZ.toOpens m) :
    (RelativeProjBaseChangeTwist.sectionBaseChange A g UZ UZ' h y :
        (A.pullback g).sectionRing UZ'.toOpens) m =
      Scheme.Modules.pullbackSection g (A.piece (m : ℤ)) UZ.toOpens UZ'.toOpens h (y m) := by
  obtain ⟨a, rfl⟩ := hy
  rw [RelativeProjBaseChangeTwist.sectionBaseChange_of, DirectSum.of_eq_same]
  exact DirectSum.of_eq_same _ _

/-- The triple of a map for `g^*𝒜` at the image of a section `y` under the homomorphism
`𝒜(U) ⟶ (g^*𝒜)(U')` is the triple of the corresponding map for `𝒜` at `y`. -/
theorem veroneseSections_chartTwisting_toFun_sectionBaseChange
    (hUa : IsAffineOpen (U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier)))
    (hU'a : IsAffineOpen (U'.ι ''ᵁ (⊤ : Opens U'.toScheme.toRingedSpace.carrier)))
    (hUU : U'.ι ''ᵁ (⊤ : Opens U'.toScheme.toRingedSpace.carrier) ≤
      g ⁻¹ᵁ (U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier)))
    (hbase : (gU' ≫ U'.ι) ≫ g = gU ≫ U.ι)
    (χU : Twisting (gU ≫ U.ι) (situationAlgebra A) (k : ℤ) L)
    (χ' : Twisting (gU' ≫ U'.ι) (situationAlgebra (A.pullback g)) (k : ℤ) L)
    (hχ : HEq (χ'.baseChangeUp g (gU' ≫ U'.ι) (situationAlgebra A) (k : ℤ)) χU) (n : ℕ)
    (y : A.grading (U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier)) (n * k)) :
    (veroneseSections (chartTwisting (A.pullback g) U' gU' χ')).toFun n
        (⟨RelativeProjBaseChangeTwist.sectionBaseChange A g ⟨_, hUa⟩ ⟨_, hU'a⟩ hUU
          (y : A.sectionRing (U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier))),
          GradedRingHom.map_mem
            (RelativeProjBaseChangeTwist.sectionBaseChange A g ⟨_, hUa⟩ ⟨_, hU'a⟩ hUU) y.2⟩ :
          (A.pullback g).grading (U'.ι ''ᵁ (⊤ : Opens U'.toScheme.toRingedSpace.carrier))
            (n * k))
      = (veroneseSections (chartTwisting A U gU χU)).toFun n y :=
  veroneseSections_chartTwisting_toFun_baseChange A g gU gU' hUU hbase χU χ' hχ n y _
    (sectionBaseChange_apply_of_mem A g ⟨_, hUa⟩ ⟨_, hU'a⟩ hUU _ y.2)

/-- The triple of the map for `𝒜` that corresponds to a map for `g^*𝒜` is the composite of
`𝒜(V) ⟶ (g^*𝒜)(V')` with the triple of the map for `g^*𝒜`, on each element. -/
theorem chartVeronese_baseChange_toFun {V : S.AffineZariskiSite} {V' : S'.AffineZariskiSite}
    (hV : U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier) = V.toOpens)
    (hV' : U'.ι ''ᵁ (⊤ : Opens U'.toScheme.toRingedSpace.carrier) = V'.toOpens)
    (hVV : V'.toOpens ≤ g ⁻¹ᵁ V.toOpens)
    (hbase : (gU' ≫ U'.ι) ≫ g = gU ≫ U.ι)
    (χU : Twisting (gU ≫ U.ι) (situationAlgebra A) (k : ℤ) L)
    (χ' : Twisting (gU' ≫ U'.ι) (situationAlgebra (A.pullback g)) (k : ℤ) L)
    (hχ : HEq (χ'.baseChangeUp g (gU' ≫ U'.ι) (situationAlgebra A) (k : ℤ)) χU)
    (ψU : VeroneseSections (A.grading V.toOpens) k L)
    (ψ' : VeroneseSections ((A.pullback g).grading V'.toOpens) k L)
    (hψU : HEq (veroneseSections (chartTwisting A U gU χU)) ψU)
    (hψ' : HEq (veroneseSections (chartTwisting (A.pullback g) U' gU' χ')) ψ')
    (n : ℕ) (y : A.grading V.toOpens (n * k)) :
    ψU.toFun n y = (ProjChartGradedClassifying.comapVeronese
      (RelativeProjBaseChangeTwist.sectionBaseChange A g V V' hVV) ψ').toFun n y := by
  obtain ⟨V, hVa⟩ := V
  obtain ⟨V', hV'a⟩ := V'
  change U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier) = V at hV
  change U'.ι ''ᵁ (⊤ : Opens U'.toScheme.toRingedSpace.carrier) = V' at hV'
  subst hV
  subst hV'
  exact ((veroneseSections_restrict_toFun_image A U L _ ψU hψU n y).symm.trans
      (veroneseSections_chartTwisting_toFun_sectionBaseChange A g gU gU' hVa hV'a hVV hbase
        χU χ' hχ n y).symm).trans
    (veroneseSections_restrict_toFun_image (A.pullback g) U' L _ ψ' hψ' n _)

/-- The triple of the map for `𝒜` that corresponds to a map for `g^*𝒜` is the composite of
`𝒜(V) ⟶ (g^*𝒜)(V')` with the triple of the map for `g^*𝒜`. -/
theorem heq_comapVeronese_chartTwisting_baseChange (V : S.AffineZariskiSite)
    (V' : S'.AffineZariskiSite) (hVV : V'.toOpens ≤ g ⁻¹ᵁ V.toOpens)
    (gU : T ⟶ V.toOpens.toScheme) (gU' : T ⟶ V'.toOpens.toScheme)
    (hbase : (gU' ≫ V'.toOpens.ι) ≫ g = gU ≫ V.toOpens.ι)
    (χU : Twisting (gU ≫ V.toOpens.ι) (situationAlgebra A) (k : ℤ) L)
    (χ' : Twisting (gU' ≫ V'.toOpens.ι) (situationAlgebra (A.pullback g)) (k : ℤ) L)
    (hχ : HEq (χ'.baseChangeUp g (gU' ≫ V'.toOpens.ι) (situationAlgebra A) (k : ℤ)) χU)
    (ψ' : VeroneseSections ((A.pullback g).grading V'.toOpens) k L)
    (hψ' : HEq (veroneseSections (chartTwisting (A.pullback g) V'.toOpens gU' χ')) ψ') :
    HEq (veroneseSections (chartTwisting A V.toOpens gU χU))
      (ProjChartGradedClassifying.comapVeronese
        (RelativeProjBaseChangeTwist.sectionBaseChange A g V V' hVV) ψ') := by
  obtain ⟨ψU, hψU⟩ := exists_veroneseSections_restrict A V.toOpens L V.toOpens.ι_image_top
    (veroneseSections (chartTwisting A V.toOpens gU χU))
  exact hψU.trans (heq_of_eq (veroneseSections_ext fun n y ↦
    chartVeronese_baseChange_toFun A g gU gU' V.toOpens.ι_image_top V'.toOpens.ι_image_top hVV
      hbase χU χ' hχ ψU ψ' hψU hψ' n y))

end BaseChange

/-! ### The morphisms to the relative `Proj` -/

section Charts

variable {S S' : Scheme.{u}} (A : SheafGradedAlgebra S) (g : S' ⟶ S)

/-- Let `V` and `V' ⊆ g⁻¹(V)` be affine opens and let a quadruple for `g^*𝒜` be given over a
morphism `T ⟶ V' ⟶ S'`. The morphism to `Proj 𝒜(V)` given by the corresponding quadruple for `𝒜` is
the composite of the morphism to `Proj (g^*𝒜)(V')` with `Proj` of `𝒜(V) ⟶ (g^*𝒜)(V')`. -/
theorem Fd.toProj_chartEquiv_chartClass_comp_projMap_baseChange (V : S.AffineZariskiSite)
    (V' : S'.AffineZariskiSite) (hVV : V'.toOpens ≤ g ⁻¹ᵁ V.toOpens) {k : ℕ} (hk : 0 < k)
    {T : Scheme.{u}} (gV : T ⟶ V.toOpens.toScheme) (gV' : T ⟶ V'.toOpens.toScheme)
    (hbase : (gV' ≫ V'.toOpens.ι) ≫ g = gV ≫ V.toOpens.ι)
    (P' : Quadruple (gV' ≫ V'.toOpens.ι) (situationAlgebra (A.pullback g)) (k : ℤ)) :
    toProj ((A.pullback g).grading V'.toOpens)
          (Fd.chartEquiv (A.pullback g) V'.toOpens V'.2 hk T
            (Fd.chartClass (A.pullback g) V'.toOpens gV' (Quotient.mk _ P')))
        ≫ AlgebraicGeometry.Proj.map (RelativeProjBaseChangeTwist.sectionBaseChange A g V V' hVV)
          (RelativeProjBaseChangeTwist.irrelevant_le_map_sectionBaseChange A g V V' hVV)
      = toProj (A.grading V.toOpens)
          (Fd.chartEquiv A V.toOpens V.2 hk T
            (Fd.chartClass A V.toOpens gV (Quotient.mk _ (Quadruple.congrBaseStrict hbase
              (P'.baseChangeUp g (gV' ≫ V'.toOpens.ι) (situationAlgebra A) (k : ℤ)))))) := by
  obtain ⟨ψ, hψ⟩ := exists_veroneseSections_restrict (A.pullback g) V'.toOpens (L := P'.L)
    V'.toOpens.ι_image_top (veroneseSections (chartTwisting (A.pullback g) _ gV' P'.twisting))
  exact Fd.toProj_chartEquiv_chartClass_comp_projMap A V.toOpens (A.pullback g) V'.toOpens V'.2
    V.2 hk gV' gV P' (Quadruple.congrBaseStrict hbase _) rfl rfl _ _ ψ hψ
    (heq_comapVeronese_chartTwisting_baseChange A g V V' hVV gV gV' hbase
      (Twisting.congrBase hbase
        (P'.twisting.baseChangeUp g (gV' ≫ V'.toOpens.ι) (situationAlgebra A) (k : ℤ)))
      P'.twisting (Twisting.heq_congrBase hbase _).symm ψ hψ)

/-- An element of `F_d(T)` for `𝒜|_V` is the one given by the class of quadruples of its image for
`𝒜`. -/
private theorem eq_chartClass_of_snd_eq {S : Scheme.{u}} (B : SheafGradedAlgebra S) (V : S.Opens)
    {k : ℤ} {T : Scheme.{u}} (η : Fd (situationAlgebra (B.restrict V.ι)) k T)
    (q : Quotient (Quadruple.setoid (η.1 ≫ V.ι) (situationAlgebra B) k))
    (hq : (Fd.chartClassInv B V η).2 = q) : η = Fd.chartClass B V η.1 q := by
  subst hq
  exact (Fd.chartClass_chartClassInv B V η).symm

/-- Let `V` and `V' ⊆ g⁻¹(V)` be affine opens. If elements of `F_d(T)` for `(g^*𝒜)|_{V'}` and `𝒜|_V`
correspond, then the morphism to the relative `Proj` of `𝒜` is the composite of the morphism to that
of `g^*𝒜` with the base-change morphism. -/
theorem Fd.chartHom_comp_baseChangeHom (V : S.AffineZariskiSite) (V' : S'.AffineZariskiSite)
    (hVV : V'.toOpens ≤ g ⁻¹ᵁ V.toOpens) {k : ℕ} (hk : 0 < k) {T : Scheme.{u}}
    (η' : Fd (situationAlgebra ((A.pullback g).restrict V'.toOpens.ι)) (k : ℤ) T)
    (η : Fd (situationAlgebra (A.restrict V.toOpens.ι)) (k : ℤ) T)
    (h : Fd.baseChangeUp g (situationAlgebra A) (k : ℤ)
        (Fd.chartClassInv (A.pullback g) V'.toOpens η') = Fd.chartClassInv A V.toOpens η) :
    Fd.chartHom (A.pullback g) V'.toOpens (relativeProj (A.pullback g)) V'.2 hk T η'
        ≫ RelativeProjBaseChangeTwist.baseChangeHom A g
      = Fd.chartHom A V.toOpens (relativeProj A) V.2 hk T η := by
  obtain ⟨gV', q'⟩ := η'
  obtain ⟨gV, q⟩ := η
  have hbase : (gV' ≫ V'.toOpens.ι) ≫ g = gV ≫ V.toOpens.ι := congrArg Sigma.fst h
  obtain ⟨P', h'class⟩ := Fd.exists_eq_chartClass_mk (A.pullback g) V'.toOpens ⟨gV', q'⟩
  have hbc : Fd.baseChangeUp g (situationAlgebra A) (k : ℤ)
      (Fd.chartClassInv (A.pullback g) V'.toOpens
        (⟨gV', q'⟩ : Fd (situationAlgebra ((A.pullback g).restrict V'.toOpens.ι)) (k : ℤ) T))
      = Fd.mk ((gV' ≫ V'.toOpens.ι) ≫ g)
        (P'.baseChangeUp g (gV' ≫ V'.toOpens.ι) (situationAlgebra A) (k : ℤ)) :=
    congrArg (Fd.baseChangeUp g (situationAlgebra A) (k : ℤ))
      ((congrArg (Fd.chartClassInv (A.pullback g) V'.toOpens) h'class).trans
        (Fd.chartClassInv_chartClass (A.pullback g) V'.toOpens gV' _))
  have hq2 : (show Quotient (Quadruple.setoid (gV ≫ V.toOpens.ι) (situationAlgebra A) (k : ℤ))
        from (Fd.chartClassInv A V.toOpens
          (⟨gV, q⟩ : Fd (situationAlgebra (A.restrict V.toOpens.ι)) (k : ℤ) T)).2)
      = Quotient.mk _ (Quadruple.congrBaseStrict hbase
          (P'.baseChangeUp g (gV' ≫ V'.toOpens.ι) (situationAlgebra A) (k : ℤ))) :=
    Quadruple.eq_mk_congrBaseStrict_of_heq hbase _ _
      ((Fd.heq_snd h).symm.trans (Fd.heq_snd hbc))
  have hclass := eq_chartClass_of_snd_eq A V.toOpens ⟨gV, q⟩ _ hq2
  rw [h'class, hclass, Fd.chartHom_eq_toProj_comp_chart (A.pullback g) V'.toOpens _ V'.2 hk T,
    Fd.chartHom_eq_toProj_comp_chart A V.toOpens _ V.2 hk T]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun φ ↦ toProj ((A.pullback g).grading V'.toOpens) _ ≫ φ)
    (RelativeProjBaseChangeTwist.chart_baseChangeHom A g V V' hVV)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (fun φ ↦ φ ≫ (relativeProj A).chart V.toOpens V.2)
    (Fd.toProj_chartEquiv_chartClass_comp_projMap_baseChange A g V V' hVV hk gV gV' hbase P')

end Charts

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
