/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjSituation/GradeZeroBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.DegreewiseBaseChange

/-!
# Base change of the degree-zero part of a graded algebra

Let `𝒜` and `𝒜'` be quasi-coherent graded algebras on `S` and `S'`, and let `Φ : g^* 𝒜 ⟶ 𝒜'` be a
homomorphism for a morphism `g : S' ⟶ S` which is an isomorphism in degree zero. For affine opens
`W` and `W' ≤ g⁻¹ W`, `𝒜'₀(W') = Γ(S', W') ⊗_{Γ(S, W)} 𝒜₀(W)`.

## Main results

* `gradedZeroRingHom_gradeZeroLinearEquiv_baseChange`: the degree-zero part of `𝒜(W) ⟶ 𝒜'(W')` is
  the map `𝒜₀(W) ⟶ 𝒜'₀(W')` on sections.
* `sectionRingBaseChange_baseMap`: the homomorphism `𝒜(W) ⟶ 𝒜'(W')` carries the image of a function
  on `W` to the image of its pullback to `W'`.
* `baseHom_gradedBaseChange`: the square of `Γ(S, W) ⟶ Γ(S', W')` and `𝒜₀(W) ⟶ 𝒜'₀(W')` commutes.
* `isPushout_gradeZero_baseChange`: for affine opens `W' ≤ g⁻¹W` and `Φ` an isomorphism in degree
  zero, `𝒜'₀(W') = Γ(S', W') ⊗_{Γ(S, W)} 𝒜₀(W)`.
* `isPullback_specMap_baseHom_baseChange`: for affine opens `W' ≤ g⁻¹W` and `Φ` an isomorphism in
  degree zero, `Spec 𝒜'₀(W')` is the pullback of `Spec 𝒜₀(W)` along `Spec Γ(S', W') ⟶ Spec Γ(S, W)`.

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite DirectSum
open HomogeneousIdeal

universe u

namespace DCAG.RelativeProj.Situation

variable {s s' : Situation.{u}} (g : s'.base ⟶ s.base)
  (Φ : SheafOfModules.GradedAlgebra.UnitalHom
    (DCAG.Conormal.gradedPullback g s.algebra) s'.algebra)

/-- The degree-zero part of `𝒜(W) ⟶ 𝒜'(W')` is the map `𝒜₀(W) ⟶ 𝒜'₀(W')` on sections. -/
theorem gradedZeroRingHom_gradeZeroLinearEquiv_baseChange (W : s.base.Opens)
    (W' : s'.base.Opens) (h : W' ≤ g ⁻¹ᵁ W) (b : ↥Γ(s.pieceNat 0, W)) :
    (gradedBaseChange g Φ W W' h).gradedZeroRingHom (s.gradeZeroLinearEquiv W b)
      = s'.gradeZeroLinearEquiv W' (pieceSectionHom g Φ 0 W W' h b) := by
  refine Subtype.ext ?_
  change gradedBaseChange g Φ W W' h
      ((s.gradeZeroLinearEquiv W b : ↥(s.sectionRingGrading W 0)) : s.sectionRing W) = _
  rw [coe_gradeZeroLinearEquiv, gradedBaseChange_apply]
  exact (sectionRingBaseChange_of g Φ W W' h 0 b).trans
    (coe_gradeZeroLinearEquiv s' W' (pieceSectionHom g Φ 0 W W' h b)).symm

/-- The homomorphism `𝒜(W) ⟶ 𝒜'(W')` carries the image of a function on `W` to the image of its
pullback to `W'`. -/
theorem sectionRingBaseChange_baseMap (W : s.base.Opens) (W' : s'.base.Opens)
    (h : W' ≤ g ⁻¹ᵁ W) (r : Γ(s.base, W)) :
    sectionRingBaseChange g Φ W W' h (s.sectionRingBaseMap W r)
      = s'.sectionRingBaseMap W' ((g.appLE W W' h).hom r) :=
  calc sectionRingBaseChange g Φ W W' h (s.sectionRingBaseMap W r)
      = sectionRingBaseChange g Φ W W' h
          (DirectSum.of (s.sectionPieces W) 0 (r • s.onePiece W)) :=
        congrArg _ ((sectionRingStructure s).baseMap_apply W r)
    _ = DirectSum.of (s'.sectionPieces W') 0
          (pieceSectionHom g Φ 0 W W' h (r • s.onePiece W)) :=
        sectionRingBaseChange_of g Φ W W' h 0 _
    _ = DirectSum.of (s'.sectionPieces W') 0
          ((g.appLE W W' h).hom r • s'.onePiece W') :=
        congrArg (DirectSum.of (s'.sectionPieces W') 0)
          ((pieceSectionHom_smul g Φ 0 W W' h r (s.onePiece W)).trans
            (congrArg (fun z : s'.sectionPieces W' 0 ↦
              (show s'.base.ringCatSheaf.obj.obj (op W') from (g.appLE W W' h).hom r) • z)
              (pieceSectionHom_one g Φ W W' h)))
    _ = s'.sectionRingBaseMap W' ((g.appLE W W' h).hom r) :=
        ((sectionRingStructure s').baseMap_apply W' _).symm

/-- The square of `Γ(S, W) ⟶ Γ(S', W')` and `𝒜₀(W) ⟶ 𝒜'₀(W')` commutes. -/
theorem baseHom_gradedBaseChange (W : s.base.Opens) (W' : s'.base.Opens)
    (h : W' ≤ g ⁻¹ᵁ W) :
    g.appLE W W' h ≫ s'.baseHom W' =
      s.baseHom W ≫
        CommRingCat.ofHom (gradedBaseChange g Φ W W' h).gradedZeroRingHom := by
  refine CommRingCat.hom_ext (RingHom.ext fun r ↦ Subtype.ext ?_)
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, baseHom_apply_coe,
    CommRingCat.ofHom_apply]
  change _ = gradedBaseChange g Φ W W' h ((s.baseHom W) r : s.sectionRing W)
  rw [gradedBaseChange_apply, baseHom_apply_coe]
  exact (sectionRingBaseChange_baseMap g Φ W W' h r).symm

/-- For affine opens `W' ≤ g⁻¹W` and `Φ` an isomorphism in degree zero, `𝒜'₀(W') = Γ(S', W') ⊗_{Γ(S,
W)} 𝒜₀(W)`. -/
theorem isPushout_gradeZero_baseChange (W : s.base.Opens) (W' : s'.base.Opens)
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (h : W' ≤ g ⁻¹ᵁ W)
    (hΦ0 : IsIso (Φ.app 0))
    [Algebra ↥Γ(s.base, W) ↥Γ(s'.base, W')]
    (halg : ∀ r : ↥Γ(s.base, W),
      algebraMap ↥Γ(s.base, W) ↥Γ(s'.base, W') r = (g.appLE W W' h).hom r)
    [Algebra ↥(s.sectionRingGrading W 0) ↥(s'.sectionRingGrading W' 0)]
    (halgAB : ∀ a : ↥(s.sectionRingGrading W 0),
      algebraMap ↥(s.sectionRingGrading W 0) ↥(s'.sectionRingGrading W' 0) a
        = (gradedBaseChange g Φ W W' h).gradedZeroRingHom a)
    [Algebra ↥Γ(s.base, W) ↥(s'.sectionRingGrading W' 0)]
    [IsScalarTower ↥Γ(s.base, W) ↥(s.sectionRingGrading W 0) ↥(s'.sectionRingGrading W' 0)]
    [IsScalarTower ↥Γ(s.base, W) ↥Γ(s'.base, W') ↥(s'.sectionRingGrading W' 0)] :
    Algebra.IsPushout ↥Γ(s.base, W) ↥Γ(s'.base, W')
      ↥(s.sectionRingGrading W 0) ↥(s'.sectionRingGrading W' 0) := by
  let mUV : Module ↥Γ(s.base, W) ↥Γ(s'.pieceNat 0, W') :=
    Module.compHom _ (g.appLE W W' h).hom
  let tUV : IsScalarTower ↥Γ(s.base, W) ↥Γ(s'.base, W') ↥Γ(s'.pieceNat 0, W') :=
    ⟨fun x y z ↦ by
      rw [Algebra.smul_def x y, halg x]
      exact mul_smul ((g.appLE W W' h).hom x) y z⟩
  let mP : Module ↥Γ(s.base, W) ↥Γ((Scheme.Modules.pullback g).obj (s.pieceNat 0), W') :=
    Module.compHom _ (g.appLE W W' h).hom
  let tP : IsScalarTower ↥Γ(s.base, W) ↥Γ(s'.base, W')
      ↥Γ((Scheme.Modules.pullback g).obj (s.pieceNat 0), W') :=
    ⟨fun x y z ↦ by
      rw [Algebra.smul_def x y, halg x]
      exact mul_smul ((g.appLE W W' h).hom x) y z⟩
  let rho0 : ↥Γ(s.pieceNat 0, W) →ₗ[↥Γ(s.base, W)] ↥Γ(s'.pieceNat 0, W') :=
    { toFun := fun a ↦ pieceSectionHom g Φ 0 W W' h a
      map_add' := fun a b ↦ map_add _ a b
      map_smul' := fun r a ↦ pieceSectionHom_smul g Φ 0 W W' h r a }
  exact isPushout_pullbackSections_of_isAffineOpen g (s.pieceNat 0) hW hW' h halg
    (((pieceLinearEquiv g Φ 0 W' hΦ0).symm.restrictScalars ↥Γ(s.base, W)).toLinearMap.comp rho0)
    (fun a ↦ (pieceLinearEquiv g Φ 0 W' hΦ0).symm_apply_apply _)
    (s.gradeZeroLinearEquiv W).symm
    ((s'.gradeZeroLinearEquiv W').symm ≪≫ₗ (pieceLinearEquiv g Φ 0 W' hΦ0).symm)
    (fun a ↦ by
      obtain ⟨b, rfl⟩ := (s.gradeZeroLinearEquiv W).surjective a
      rw [halgAB, gradedZeroRingHom_gradeZeroLinearEquiv_baseChange, LinearEquiv.trans_apply,
        LinearEquiv.symm_apply_apply]
      exact (congrArg _ ((s'.gradeZeroLinearEquiv W').symm_apply_apply _)).trans
        ((pieceLinearEquiv g Φ 0 W' hΦ0).symm_apply_apply _))

/-- For affine opens `W' ≤ g⁻¹W` and `Φ` an isomorphism in degree zero, `Spec 𝒜'₀(W')` is the
pullback of `Spec 𝒜₀(W)` along `Spec Γ(S', W') ⟶ Spec Γ(S, W)`. -/
theorem isPullback_specMap_baseHom_baseChange (W : s.base.Opens) (W' : s'.base.Opens)
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (h : W' ≤ g ⁻¹ᵁ W)
    (hΦ0 : IsIso (Φ.app 0)) :
    IsPullback (Spec.map (s'.baseHom W'))
      (Spec.map (CommRingCat.ofHom (gradedBaseChange g Φ W W' h).gradedZeroRingHom))
      (Spec.map (g.appLE W W' h)) (Spec.map (s.baseHom W)) := by
  let aUV : Algebra ↥Γ(s.base, W) ↥Γ(s'.base, W') := (g.appLE W W' h).hom.toAlgebra
  have halg : ∀ r : ↥Γ(s.base, W),
      algebraMap ↥Γ(s.base, W) ↥Γ(s'.base, W') r = (g.appLE W W' h).hom r := fun _ ↦ rfl
  let aAB : Algebra ↥(s.sectionRingGrading W 0) ↥(s'.sectionRingGrading W' 0) :=
    ((gradedBaseChange g Φ W W' h).gradedZeroRingHom).toAlgebra
  let aUB : Algebra ↥Γ(s.base, W) ↥(s'.sectionRingGrading W' 0) :=
    (((gradedBaseChange g Φ W W' h).gradedZeroRingHom).comp (s.baseHom W).hom).toAlgebra
  let tAB : IsScalarTower ↥Γ(s.base, W) ↥(s.sectionRingGrading W 0)
      ↥(s'.sectionRingGrading W' 0) := IsScalarTower.of_algebraMap_eq' rfl
  let tB : IsScalarTower ↥Γ(s.base, W) ↥Γ(s'.base, W') ↥(s'.sectionRingGrading W' 0) :=
    IsScalarTower.of_algebraMap_eq'
      (CommRingCat.hom_ext_iff.1 (baseHom_gradedBaseChange g Φ W W' h)).symm
  have := isPushout_gradeZero_baseChange g Φ W W' hW hW' h hΦ0 halg (fun _ ↦ rfl)
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout _ _ _ _)

end DCAG.RelativeProj.Situation

end
