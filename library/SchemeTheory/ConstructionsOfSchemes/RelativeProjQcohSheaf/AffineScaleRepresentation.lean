/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AffineScaleRepresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleVeroneseMorphism
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineFdRepresentable
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineQuadrupleBijection
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.DegreeOpenCover
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.GluedRepresentsFunctor
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.PowerTransitionDescent
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# The transitions `F_d → F_{a d}` classify the same morphism over an affine base

Let `S` be an **affine** scheme, `𝒜` a graded `𝒪_S`-algebra with quasi-coherent homogeneous
pieces (Situation 01NN), `d ≥ 1`, `a ≥ 1`, and let `X` be a relative homogeneous spectrum of `𝒜`
— in particular `Proj_S(𝒜)` of Lemma 01NQ. The bijections
`...RelativeProjQcohSheaf.Quadruple.fdEquivDegreeOpen'` identify `F_d(T)` with `Mor(T, U_d)` for
the degree-`d` open `U_d` of `X`. This file proves that those bijections are compatible with
the transitions `...RelativeProjQcohSheaf.Fd.scale : F_d → F_{a d}` of Section 01NS, and deduces
that `X` represents the functor `F` of [Stacks, Tag 01NY] and [Stacks, Tag 01NZ] over an affine
base.

## Main results

* `DCAG.AlgebraicGeometry.ProjTripleClassifying.classifyingHom_eq_of_family`: two triples of
  Section 01N4 of the same weight whose degreewise values are matched by any family of
  isomorphisms of the iterated tensor powers classify the same morphism.
* `...RelativeProjQcohSheaf.Twisting.powPairIso_globalSectionHom`: the degreewise maps on global
  sections of the transition `ψ ↦ ψ^{(a)}` are those of `ψ`, read through the power-of-a-power
  comparison.
* `...RelativeProjQcohSheaf.scaleCompare_toFun`: the Veronese family of a scaled twisting is
  the Veronese family of the original, read through the comparison `scaleCompare` of the two
  presentations of a tensor power.

## Implementation notes

The two sides of `equiv_scale` reach the degree-`n` piece of a tensor power of `L^{⊗ a}` by two
routes: `...RelativeProjQcohSheaf.Twisting.scaleApp` through
`...RelativeProjQcohSheaf.powPowIso`, and
`DCAG.AlgebraicGeometry.ProjVeroneseRestrict.veroneseRestrict` through
`DCAG.AlgebraicGeometry.ProjVeroneseRestrict.powVeroneseIso`.  No coherence square between them
is needed: `classifyingHom_eq_of_family` accepts an arbitrary degreewise family of comparisons,
and the family `scaleCompare` is chosen so that the identification of the two Veronese families
holds by computation.

The module of a quadruple is replaced by a free `M : T.Modules` below the quadruple layer, since
`Quadruple.L` is a `SheafOfModules (structureRingSheaf T.toRingedSpace)` on which `rw` motives
are not type-correct and instance search for the invertibility of `natTensorPow P.L a` fails.

## References

* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NZ](https://stacks.math.columbia.edu/tag/01NZ)
* [Stacks Project, Tag 01NB](https://stacks.math.columbia.edu/tag/01NB)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Section 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Section 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open CategoryTheory.MonoidalCategory (tensorPow)
open AlgebraicGeometry
open DCAG.RingedSpace
open DCAG.AlgebraicGeometry.CoherentMulSections (powCompare powCompare_hom_app_inv_app)
open DCAG.AlgebraicGeometry.MorphismToProjUniversal (psiSection unitorPow)
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.NonvanishingOpen (nonvanishingOpen)

universe u w

namespace DCAG.AlgebraicGeometry.ProjTripleClassifying

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {Y : Scheme.{u}} {d : ℕ} {L L' : Y.Modules}
  [DCAG.Ample.IsInvertibleModule Y L] [DCAG.Ample.IsInvertibleModule Y L']

/-- Two triples of [Stacks, Tag 01N8] of one weight whose degreewise values are matched by any
family `c` of isomorphisms of the iterated tensor powers classify the same morphism; no
isomorphism `L ≅ L'` of the invertible modules is asked for. -/
theorem classifyingHom_eq_of_family (hd : 0 < d)
    {ψ : DCAG.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections 𝒜 d L}
    {ψ' : DCAG.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections 𝒜 d L'}
    (hgen : ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 ψ f) = ⊤)
    (hgen' : ⨆ f : 𝒜 d, nonvanishingOpen Y L' (psiSection 𝒜 ψ' f) = ⊤)
    (c : ∀ n : ℕ, tensorPow L n ≅ tensorPow L' n)
    (hc : ∀ (n : ℕ) (x : 𝒜 (n * d)), (c n).hom.app ⊤ (ψ.toFun n x) = ψ'.toFun n x) :
    classifyingHom 𝒜 hd ψ hgen = classifyingHom 𝒜 hd ψ' hgen' := by
  refine classifyingHom_eq_of_isoFamily 𝒜 hd hgen hgen'
    ((unitorPow L).symm ≪≫ c 1 ≪≫ unitorPow L') c (fun y => ?_) hc
  change (unitorPow L').hom.app ⊤ ((c 1).hom.app ⊤ y)
    = ((unitorPow L).inv ≫ (c 1).hom ≫ (unitorPow L').hom).app ⊤
        ((unitorPow L).hom.app ⊤ y)
  rw [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply,
    Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply,
    ProjVeroneseRestrict.inv_app_hom_app]

end DCAG.AlgebraicGeometry.ProjTripleClassifying

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

/-! ### The transition of `ψ` on sections -/

section Site

open MonoidalCategory
open DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower RingedSpaceModuleAdjunction

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory
attribute [local instance] isInvertible_piece

namespace Twisting

variable {T S : Scheme.{u}} {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The degree-`p` component of `ψ` followed by the power-of-a-power comparison is the
degree-`q` component of the transition of `ψ` to the degree `a d`, for `p = q a`, up to the
transport of the degree `p d = q (a d)`. -/
theorem app_comp_powPairIso (ψ : Twisting f A d L) {a p q : ℤ} (hp : p = q * a) :
    ψ.app p ≫ (powPairIso L a hp).hom =
      (pullbackFunctor (ringedSpaceHom f)).map
          (eqToHom (congrArg A.piece (show p * d = q * (a * d) by rw [hp]; ring))) ≫
        ψ.scaleApp a q := by
  have hr := ψ.app_reindex hp
  simp only [Twisting.scaleApp, powPairIso, Iso.trans_hom, CategoryTheory.eqToHom_map,
    eqToHom_trans_assoc]
  rw [← Category.assoc, hr, Category.assoc]
  simp only [CategoryTheory.eqToHom_map]

/-- `app_comp_powPairIso` on sections over an open `U ⊆ S`: the power-of-a-power comparison
carries the degree-`p` value of the transposed map of `ψ` to the degree-`q` value of the
transposed map of the transition `ψ^{(a)}`, on the same section read in the degree `q (a d)`. -/
theorem powPairIso_sectionHom (ψ : Twisting f A d L) {a p q : ℤ} (hp : p = q * a)
    (U : (Opens S.toRingedSpace.carrier)ᵒᵖ) (x : (A.piece (p * d)).val.obj U) :
    (powPairIso L a hp).hom.val.app ((opensMap (ringedSpaceHom f)).op.obj U)
        (ψ.sectionHom p U x)
      = (ψ.scale a).sectionHom q U
          ((eqToHom (congrArg A.piece
            (show p * d = q * (a * d) by rw [hp]; ring))).val.app U x) := by
  have h0 : (powPairIso L a hp).hom.val.app ((opensMap (ringedSpaceHom f)).op.obj U)
        (ψ.sectionHom p U x)
      = (ψ.app p ≫ (powPairIso L a hp).hom).val.app
          ((opensMap (ringedSpaceHom f)).op.obj U)
          (pullbackUnit (ringedSpaceHom f) (A.piece (p * d)) U x) :=
    (SheafOfModules.comp_val_app_apply (ψ.app p) (powPairIso L a hp).hom _ _).symm
  rw [h0, app_comp_powPairIso ψ hp, SheafOfModules.comp_val_app_apply,
    pullbackUnit_naturality]
  rfl

/-- `powPairIso_sectionHom` over `U = S`, i.e. on the global sections the degreewise maps
`A_{p d} → Γ(T, L^{⊗ p})` of Section 01N4 are built from. -/
theorem powPairIso_globalSectionHom (ψ : Twisting f A d L) {a p q : ℤ} (hp : p = q * a)
    (x : (A.piece (p * d)).val.obj (op (⊤ : Opens S.toRingedSpace.carrier))) :
    (powPairIso L a hp).hom.val.app (op (⊤ : Opens T.toRingedSpace.carrier))
        (ψ.globalSectionHom p x)
      = (ψ.scale a).globalSectionHom q
          ((eqToHom (congrArg A.piece
            (show p * d = q * (a * d) by rw [hp]; ring))).val.app
              (op (⊤ : Opens S.toRingedSpace.carrier)) x) := by
  rw [Twisting.globalSectionHom_eq_sectionHom, Twisting.globalSectionHom_eq_sectionHom]
  exact Twisting.powPairIso_sectionHom ψ hp (op (⊤ : Opens S.toRingedSpace.carrier)) x

end Twisting

end Site

/-! ### The two presentations of the `n`-th power of `L^{⊗ a}`, and the Veronese families -/

section Scale

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {T S : Scheme.{u}} {f : T ⟶ S} {B : SheafGradedAlgebra S} {d : ℕ}

/-- The integral tensor power `L^{⊗ a}` of [Stacks, Tag 01CU] is invertible, in the sense of
`DCAG.Ample.IsInvertibleModule`. -/
theorem isInvertibleModule_powModule (L : T.Modules) [DCAG.Ample.IsInvertibleModule T L]
    (a : ℤ) : DCAG.Ample.IsInvertibleModule T (powModule L a) := by
  have : AlgebraicGeometry.SheafOfModules.IsInvertible T.toRingedSpace.presheaf
      (isSheafStruct T) L := inferInstanceAs (DCAG.Ample.IsInvertibleModule T L)
  exact DCAG.SheafOfModules.Invertible.tensorPower_isInvertible
    T.toRingedSpace.presheaf (isSheafStruct T) L a

attribute [local instance] isInvertibleModule_powModule

variable {L : T.Modules} [DCAG.Ample.IsInvertibleModule T L]

/-- The degree bookkeeping of `scaleCompare`: the exponent `a n` of the iterated powers of `L`,
read as the index `n` of the Laurent algebra of `L^{⊗ a}` times `a`. -/
theorem scaleDeg (a n : ℕ) : ((a * n : ℕ) : ℤ) = (n : ℤ) * (a : ℤ) := by
  push_cast; ring

/-- The comparison `L ^⊗ (a n) ≅ (L^{⊗ a}) ^⊗ n` between the `a n`-th iterated tensor power of
`L` and the `n`-th iterated tensor power of the integral power `L^{⊗ a}`, assembled from
`...CoherentMulSections.powCompare` and `...RelativeProjQcohSheaf.powPairIso`. -/
def scaleCompare (L : T.Modules) [DCAG.Ample.IsInvertibleModule T L] (a n : ℕ) :
    tensorPow L (a * n) ≅ tensorPow (powModule L (a : ℤ)) n :=
  powCompare L (a * n) ≪≫ powPairIso L (a : ℤ) (scaleDeg a n) ≪≫
    (powCompare (powModule L (a : ℤ)) n).symm

/-- The Veronese family of the transition of `ψ` to the degree `a d` is the Veronese family of
`ψ`, read through `scaleCompare`: the degree-`n` value of the triple induced by `ψ^{(a)}` on a
section of degree `n (a d)` is the degree-`a n` value of the triple induced by `ψ`. -/
theorem scaleCompare_toFun (ψ : Twisting f (situationAlgebra B) ((d : ℕ) : ℤ) L) (a n : ℕ)
    (x : B.grading (⊤ : S.Opens) (n * (a * d))) (x' : B.grading (⊤ : S.Opens) (a * n * d))
    (hxx : (x' : B.sectionRing ⊤) = (x : B.sectionRing ⊤)) :
    (scaleCompare L a n).hom.app ⊤ ((veroneseSections ψ).toFun (a * n) x')
      = (veroneseSections (d := a * d) (ψ.scale (a : ℤ))).toFun n x := by
  have htr : (eqToHom (congrArg (situationAlgebra B).piece
        (show ((a * n : ℕ) : ℤ) * ((d : ℕ) : ℤ)
          = (n : ℤ) * ((a : ℤ) * ((d : ℕ) : ℤ)) by
            rw [scaleDeg a n]; ring))).val.app
        (op (⊤ : Opens S.toRingedSpace.carrier))
        ((x' : B.sectionRing ⊤) (a * n * d))
      = (x : B.sectionRing ⊤) (n * (a * d)) :=
    eqToHom_piece_app_eq (B := B) (by ring) _ _ _
      ((of_component x').trans (hxx.trans (of_component x).symm))
  refine Eq.trans ?_ (congrArg ((powCompare (powModule L (a : ℤ)) n).inv.app ⊤)
    (congrArg ((ψ.scale (a : ℤ)).globalSectionHom (n : ℤ)) htr))
  refine Eq.trans ?_ (congrArg ((powCompare (powModule L (a : ℤ)) n).inv.app ⊤)
    (Twisting.powPairIso_globalSectionHom ψ (scaleDeg a n)
      ((x' : B.sectionRing ⊤) (a * n * d))))
  exact congrArg ((powCompare (powModule L (a : ℤ)) n).inv.app ⊤)
    (congrArg ((powPairIso L (a : ℤ) (scaleDeg a n)).hom.val.app
      (op (⊤ : Opens T.toRingedSpace.carrier)))
      (powCompare_hom_app_inv_app L (a * n)
        (ψ.globalSectionHom ((a * n : ℕ) : ℤ) ((x' : B.sectionRing ⊤) (a * n * d)))))

/-! ### The transition classifies the same morphism into `Proj Γ(S, 𝒜)` -/

open DCAG.AlgebraicGeometry.MorphismsIntoProj (toProj)
open DCAG.AlgebraicGeometry.ProjTripleClassifying (classifyingHom Triple
  classifyingHom_eq_of_family)

/-- The transition of a twisting from the degree `d` to the degree `a d` classifies the same
morphism `T ⟶ Proj Γ(S, 𝒜)`. -/
theorem toProj_classifyingHom_twistingScale [IsAffine S] (hd : 0 < d) {a : ℕ} (ha : 0 < a)
    (ψ : Twisting f (situationAlgebra B) ((d : ℕ) : ℤ) L)
    (hgenP : (⨆ g : B.grading (⊤ : S.Opens) d, nonvanishingOpen T L
      (psiSection (B.grading (⊤ : S.Opens)) (veroneseSections ψ) g)) = ⊤)
    (hgenS : (⨆ g : B.grading (⊤ : S.Opens) (a * d),
      nonvanishingOpen T (powModule L (a : ℤ))
        (psiSection (B.grading (⊤ : S.Opens))
          (veroneseSections (d := a * d) (ψ.scale (a : ℤ))) g)) = ⊤) :
    toProj (B.grading (⊤ : S.Opens))
        (classifyingHom (B.grading (⊤ : S.Opens)) (Nat.mul_pos ha hd)
          (veroneseSections (d := a * d) (ψ.scale (a : ℤ))) hgenS)
      = toProj (B.grading (⊤ : S.Opens))
        (classifyingHom (B.grading (⊤ : S.Opens)) hd (veroneseSections ψ) hgenP) := by
  have key : classifyingHom (B.grading (⊤ : S.Opens)) (Nat.mul_pos ha hd)
        (ProjVeroneseRestrict.veroneseRestrict (B.grading (⊤ : S.Opens))
          (veroneseSections ψ) a)
        (ProjVeroneseRestrict.iSup_nonvanishingOpen_veroneseRestrict
          (B.grading (⊤ : S.Opens)) (veroneseSections ψ) a hgenP)
      = classifyingHom (B.grading (⊤ : S.Opens)) (Nat.mul_pos ha hd)
        (veroneseSections (d := a * d) (ψ.scale (a : ℤ))) hgenS := by
    refine classifyingHom_eq_of_family (B.grading (⊤ : S.Opens)) (Nat.mul_pos ha hd) _ _
      (fun n => ProjVeroneseRestrict.powVeroneseIso L a n ≪≫ scaleCompare L a n)
      (fun n x => ?_)
    have hx' : ((x : B.sectionRing ⊤)) ∈ B.grading (⊤ : S.Opens) (a * n * d) :=
      ProjVeroneseRestrict.mem_graded_of_eq (B.grading (⊤ : S.Opens)) (by ring) x.2
    exact (congrArg ((scaleCompare L a n).hom.app ⊤)
        (ProjTripleVeroneseMorphism.powVeroneseIso_hom_app_veroneseRestrict
          (B.grading (⊤ : S.Opens)) (veroneseSections ψ) a n x ⟨_, hx'⟩ rfl)).trans
      (scaleCompare_toFun ψ a n x ⟨_, hx'⟩ rfl)
  exact (congrArg (toProj (B.grading (⊤ : S.Opens))) key).symm.trans
    (ProjTripleVeroneseMorphism.classifyingMorphism_veroneseRestrict
      (B.grading (⊤ : S.Opens))
      (⟨d, hd, L, inferInstance, veroneseSections ψ, hgenP⟩ :
        Triple (B.grading (⊤ : S.Opens)) T)
      a ha)

/-- The transition of a quadruple of Section 01NS classifies the same morphism into
`Proj Γ(S, 𝒜)`, over an affine base. -/
theorem Quadruple.toProj_classifyingHom_scale [IsAffine S] (hd : 0 < d) {a : ℕ} (ha : 0 < a)
    (hqc : ∀ n : ℤ, ((situationAlgebra B).piece n).IsQuasicoherent)
    (Q : Quadruple f (situationAlgebra B) ((d : ℕ) : ℤ)) :
    toProj (B.grading (⊤ : S.Opens))
        (Quadruple.classifyingHom (k := a * d) (Nat.mul_pos ha hd) hqc
          (Q.scale (show (0 : ℤ) < (a : ℤ) by exact_mod_cast ha)))
      = toProj (B.grading (⊤ : S.Opens)) (Quadruple.classifyingHom hd hqc Q) :=
  toProj_classifyingHom_twistingScale hd ha Q.twisting
    (Quadruple.iSup_nonvanishingOpen_psiSection_eq_top hqc Q)
    (Quadruple.iSup_nonvanishingOpen_psiSection_eq_top (d := a * d) hqc
      (Q.scale (show (0 : ℤ) < (a : ℤ) by exact_mod_cast ha)))

/-- `Quadruple.toProj_classifyingHom_scale` on strict equivalence classes. -/
theorem Quadruple.toProj_classifyingHomOfClass_scale [IsAffine S] (hd : 0 < d) {a : ℕ}
    (ha : 0 < a) (hqc : ∀ n : ℤ, ((situationAlgebra B).piece n).IsQuasicoherent)
    (W : Scheme.{u}) (ξ : Fd (situationAlgebra B) ((d : ℕ) : ℤ) W) :
    toProj (B.grading (⊤ : S.Opens))
        (Quadruple.classifyingHomOfClass (k := a * d) (Nat.mul_pos ha hd) hqc
          (Fd.scale (show (0 : ℤ) < (a : ℤ) by exact_mod_cast ha) ξ).2)
      = toProj (B.grading (⊤ : S.Opens))
        (Quadruple.classifyingHomOfClass hd hqc ξ.2) := by
  obtain ⟨g, cls⟩ := ξ
  induction cls using Quotient.ind with
  | _ Q => exact Quadruple.toProj_classifyingHom_scale hd ha hqc Q

end Scale

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
