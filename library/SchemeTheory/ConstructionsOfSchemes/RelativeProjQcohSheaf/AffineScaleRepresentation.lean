/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AffineScaleRepresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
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
# The maps `F_d ⟶ F_{ad}` and the morphisms to `Proj`

Let `S` be an affine scheme, `𝒜` a quasi-coherent graded algebra on `S`, `A = Γ(S, 𝒜)` and `d ≥ 1`.
For `a ≥ 1` the map `F_d ⟶ F_{ad}` sends a quadruple `(d, f, L, ψ)` to `(ad, f, L^{⊗a}, ψ')`. Both
quadruples give the same morphism to `Proj A`.

## Main results

* `DCAG.AlgebraicGeometry.ProjTripleClassifying.classifyingHom_eq_of_family`: a criterion for two
  triples to give the same morphism.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.scaleCompare_toFun`: the comparison of the triples
  of the two quadruples.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.toProj_classifyingHomOfClass_scale`: a
  class in `F_d(T)` and its image in `F_{ad}(T)` give the same morphism to `Proj A`.

## References

* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NZ](https://stacks.math.columbia.edu/tag/01NZ)
* [Stacks Project, Tag 01NB](https://stacks.math.columbia.edu/tag/01NB)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Tag 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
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

/-- Let two triples for `L` and `L'` have components of degree `n` that correspond under
isomorphisms `L^{⊗n} ≅ L'^{⊗n}`, for all `n`. Then they give the same morphism. The isomorphisms
need not be powers of one isomorphism. -/
theorem classifyingHom_eq_of_family (hd : 0 < d)
    {ψ : DCAG.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections 𝒜 d L}
    {ψ' : DCAG.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections 𝒜 d L'}
    (hgen : ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 ψ f) = ⊤)
    (hgen' : ⨆ f : 𝒜 d, nonvanishingOpen Y L' (psiSection 𝒜 ψ' f) = ⊤)
    (c : ∀ n : ℕ, tensorPow L n ≅ tensorPow L' n)
    (hc : ∀ (n : ℕ) (x : 𝒜 (n * d)), (c n).hom.app ⊤ (ψ.toFun n x) = ψ'.toFun n x) :
    classifyingHom 𝒜 hd ψ hgen = classifyingHom 𝒜 hd ψ' hgen' := by
  refine classifyingHom_eq_of_isoFamily 𝒜 hd hgen hgen'
    ((unitorPow L).symm ≪≫ c 1 ≪≫ unitorPow L') c (fun y ↦ ?_) hc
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

/-- For `p = q a`, the component of degree `p` of `ψ` is the component of degree `q` of the map for
`a d`, under `L^{⊗p} ≅ (L^{⊗a})^{⊗q}`. -/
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

/-- For `p = q a`, the component of degree `p` of `ψ` on a section of `𝒜` over `U` is the component
of degree `q` of the map for `a d` on the same section, under `L^{⊗p} ≅ (L^{⊗a})^{⊗q}`. -/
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

/-- For `p = q a`, the component of degree `p` of `ψ` on a global section of `𝒜` is the component of
degree `q` of the map for `a d` on the same section, under `L^{⊗p} ≅ (L^{⊗a})^{⊗q}`. -/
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

/-- The tensor powers `L^{⊗a}`, for `a ∈ ℤ`, of an invertible sheaf are invertible. -/
theorem isInvertibleModule_powModule (L : T.Modules) [DCAG.Ample.IsInvertibleModule T L]
    (a : ℤ) : DCAG.Ample.IsInvertibleModule T (powModule L a) := by
  have : DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf
      (isSheafStruct T) L := inferInstanceAs (DCAG.Ample.IsInvertibleModule T L)
  exact DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower
    T.toRingedSpace.presheaf (isSheafStruct T) L a

attribute [local instance] isInvertibleModule_powModule

variable {L : T.Modules} [DCAG.Ample.IsInvertibleModule T L]

/-- The equation `a n = n a` in `ℤ`. -/
theorem scaleDeg (a n : ℕ) : ((a * n : ℕ) : ℤ) = (n : ℤ) * (a : ℤ) := by
  push_cast; ring

/-- The isomorphism `L^{⊗an} ≅ (L^{⊗a})^{⊗n}`. -/
def scaleCompare (L : T.Modules) [DCAG.Ample.IsInvertibleModule T L] (a n : ℕ) :
    tensorPow L (a * n) ≅ tensorPow (powModule L (a : ℤ)) n :=
  powCompare L (a * n) ≪≫ powPairIso L (a : ℤ) (scaleDeg a n) ≪≫
    (powCompare (powModule L (a : ℤ)) n).symm

/-- The component of degree `n` of the triple of the map for `a d`, on an element of degree `n a d`,
is the component of degree `a n` of the triple of `ψ`, under `L^{⊗an} ≅ (L^{⊗a})^{⊗n}`. -/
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

/-- The map `ψ` and the map for `a d` that it gives have the same morphism `T ⟶ Proj Γ(S, 𝒜)`. -/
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
      (fun n ↦ ProjVeroneseRestrict.powVeroneseIso L a n ≪≫ scaleCompare L a n)
      (fun n x ↦ ?_)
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

/-- Over an affine base, a quadruple for `d` and the quadruple for `a d` that it gives have the same
morphism `T ⟶ Proj Γ(S, 𝒜)`. -/
theorem Quadruple.toProj_classifyingHom_scale [IsAffine S] (hd : 0 < d) {a : ℕ} (ha : 0 < a)
    (Q : Quadruple f (situationAlgebra B) ((d : ℕ) : ℤ)) :
    toProj (B.grading (⊤ : S.Opens))
        (Quadruple.classifyingHom (k := a * d) (Nat.mul_pos ha hd) B.isQuasicoherent
          (Q.scale (show (0 : ℤ) < (a : ℤ) by exact_mod_cast ha)))
      = toProj (B.grading (⊤ : S.Opens)) (Quadruple.classifyingHom hd B.isQuasicoherent Q) :=
  toProj_classifyingHom_twistingScale hd ha Q.twisting
    (Quadruple.iSup_nonvanishingOpen_psiSection_eq_top B.isQuasicoherent Q)
    (Quadruple.iSup_nonvanishingOpen_psiSection_eq_top (d := a * d) B.isQuasicoherent
      (Q.scale (show (0 : ℤ) < (a : ℤ) by exact_mod_cast ha)))

/-- Over an affine base, a class in `F_d(T)` and its image in `F_{ad}(T)` have the same morphism
`T ⟶ Proj Γ(S, 𝒜)`. -/
theorem Quadruple.toProj_classifyingHomOfClass_scale [IsAffine S] (hd : 0 < d) {a : ℕ}
    (ha : 0 < a)
    (W : Scheme.{u}) (ξ : Fd (situationAlgebra B) ((d : ℕ) : ℤ) W) :
    toProj (B.grading (⊤ : S.Opens))
        (Quadruple.classifyingHomOfClass (k := a * d) (Nat.mul_pos ha hd) B.isQuasicoherent
          (Fd.scale (show (0 : ℤ) < (a : ℤ) by exact_mod_cast ha) ξ).2)
      = toProj (B.grading (⊤ : S.Opens))
        (Quadruple.classifyingHomOfClass hd B.isQuasicoherent ξ.2) := by
  obtain ⟨g, cls⟩ := ξ
  induction cls using Quotient.ind with
  | _ Q => exact Quadruple.toProj_classifyingHom_scale hd ha Q

end Scale

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
