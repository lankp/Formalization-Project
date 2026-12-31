/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/ReesSmulCompatible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.UngradedRealizationCoproductSections
public import SchemeTheory.CohomologyOfSchemes.ReesCmpAssembly
public import SchemeTheory.CohomologyOfSchemes.ReesSpecStructureHomogeneous

/-!
# Finiteness of the graded cohomology over the Rees algebra

Let `X` be proper over `Spec A` with `A` Noetherian, `I` an ideal of `A` with Rees algebra `B`, and
`M` a quasi-coherent graded module of finite type over `⨁ₙ (I 𝒪_X)ⁿ` without negative pieces.  The
isomorphism `⨁ₙ Hᵖ(X, Mₙ) ≅ Hᵖ(X', F')` with the cohomology on the relative spectrum is linear over
`B`.  Hence `⨁ₙ Hᵖ(X, Mₙ)` is finite over `B`.

## Main definitions

* `reesCmp`: the isomorphism over `B`.

## Main results

* `reesSmulCompatible`: `∐ₙ Mₙ ≅ π_* F'` is compatible with the action of `B`.
* `isCohomologyReesFiniteOfGradedModule`: the finiteness.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01LX, 01SB, 0897
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.RelativeSpec DCAG.AffineAlgebraEquivalence
open DCAG.AlgebraicGeometry.GradedProperCohomology
open DCAG.Cohomology.AffineBase DCAG.Blowup
open scoped DirectSum

universe v₁ u₁ u

namespace DCAG.Cohomology.FormalFunctions

/-! ### Lemmas on categories -/

/-- Equal functors take a morphism to the same morphism, up to the equalities of the objects. -/
private theorem map_eqToHom_of_functor_eq {C : Type u₁} [Category.{v₁} C] {D : Type u₁}
    [Category.{v₁} D] {F₁ F₂ : C ⥤ D} (hF : F₁ = F₂) {G G' : C} (ψ : G ⟶ G')
    (h : F₁.obj G = F₂.obj G) (h' : F₁.obj G' = F₂.obj G') :
    F₁.map ψ ≫ eqToHom h' = eqToHom h ≫ F₂.map ψ := by
  subst hF
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- An identity for composites of morphisms. -/
theorem rees_assemble {C : Type u₁} [Category.{v₁} C] {o p q s x y : C}
    {a : o ⟶ p} {i1 : p ⟶ q} {i0 : o ⟶ q} {c : q ⟶ s} {r : s ⟶ x} {T : x ⟶ x}
    {e : x ⟶ y} {P : y ⟶ y}
    (hL : a ≫ i1 ≫ c ≫ r = (i0 ≫ c ≫ r) ≫ T) (he : T ≫ e = e ≫ P) :
    a ≫ i1 ≫ c ≫ r ≫ e = i0 ≫ (c ≫ r ≫ e) ≫ P := by
  have h1 : a ≫ i1 ≫ c ≫ r ≫ e = (a ≫ i1 ≫ c ≫ r) ≫ e := by
    simp only [Category.assoc]
  rw [h1, hL, Category.assoc, he]
  simp only [Category.assoc]

/-! ### Modules on the relative spectrum -/

/-- The functor from quasi-coherent modules on the relative spectrum to modules over the algebra
`𝒜`, followed by the restriction to `𝒪_S`, is the direct image. -/
theorem restrictScalars_relativeSpecQcohEquivalence_functor
    {S : Scheme.{u}} (𝒜 : AlgebraSheaf S) [AlgebraSheaf.IsQuasicoherent 𝒜] :
    (relativeSpecQcohEquivalence 𝒜).functor ⋙
        ObjectProperty.ι (SheafOfModules.isQuasicoherent (AlgebraSheaf.ringSheaf 𝒜)) ⋙
        SheafOfModules.restrictScalars (AlgebraSheaf.structureMap 𝒜) =
      ObjectProperty.ι (SheafOfModules.isQuasicoherent (relativeSpec 𝒜).ringCatSheaf) ⋙
        AlgebraicGeometry.Scheme.Modules.pushforward (relativeSpecToBase 𝒜) := by
  have hmap : AlgebraSheaf.structureMap 𝒜 ≫ (pushforwardRingIso 𝒜).inv =
      (relativeSpecToBase 𝒜).toRingCatSheafHom :=
    (Iso.comp_inv_eq _).2 (structureMap_comp_pushforwardRingIso 𝒜).symm
  change (ObjectProperty.ι (SheafOfModules.isQuasicoherent (relativeSpec 𝒜).ringCatSheaf) ⋙
      DCAG.AlgebraicGeometry.AffineQcohPushforward.pushforwardModules
        (relativeSpecToBase 𝒜).base (relativeSpec 𝒜).ringCatSheaf ⋙
      SheafOfModules.restrictScalars
        (AlgebraSheaf.structureMap 𝒜 ≫ (pushforwardRingIso 𝒜).inv)) = _
  exact congrArg (fun α ↦ ObjectProperty.ι
      (SheafOfModules.isQuasicoherent (relativeSpec 𝒜).ringCatSheaf) ⋙
    DCAG.AlgebraicGeometry.AffineQcohPushforward.pushforwardModules
      (relativeSpecToBase 𝒜).base (relativeSpec 𝒜).ringCatSheaf ⋙
    SheafOfModules.restrictScalars α) hmap

/-- The same statement on morphisms. -/
theorem restrictScalars_relativeSpecQcohEquivalence_functor_map
    {S : Scheme.{u}} (𝒜 : AlgebraSheaf S) [AlgebraSheaf.IsQuasicoherent 𝒜]
    {G G' : (SheafOfModules.isQuasicoherent (relativeSpec 𝒜).ringCatSheaf).FullSubcategory}
    (ψ : G ⟶ G') :
    (SheafOfModules.restrictScalars (AlgebraSheaf.structureMap 𝒜)).map
          ((ObjectProperty.ι _).map ((relativeSpecQcohEquivalence 𝒜).functor.map ψ)) ≫
        eqToHom (restrictScalars_relativeSpecQcohEquivalence_functor_obj_obj 𝒜 G') =
      eqToHom (restrictScalars_relativeSpecQcohEquivalence_functor_obj_obj 𝒜 G) ≫
        (AlgebraicGeometry.Scheme.Modules.pushforward (relativeSpecToBase 𝒜)).map
          ((ObjectProperty.ι _).map ψ) :=
  map_eqToHom_of_functor_eq (restrictScalars_relativeSpecQcohEquivalence_functor 𝒜) ψ _ _

section Rees

variable {A : Type u} [CommRing A] (I : Ideal A) (X : Over (Spec (.of A)))

/-! ### The section of `⨁ₙ ℐⁿ` by which a homogeneous element of `B` acts -/

/-- The inclusion of a global section of `ℐⁱ` in `⨁ₙ ℐⁿ` commutes with restriction. -/
theorem ungradedSheaf_map_ungradedIncl_eval
    (i : ℤ) (s : ((baseReesAlgebra I X).piece i).val.sections)
    {U V : (Opens X.left)ᵒᵖ} (f : U ⟶ V) :
    ((baseReesAlgebra I X).ungradedSheaf.obj.map f).hom
        ((baseReesAlgebra I X).ungradedIncl i (s.eval U)) =
      (baseReesAlgebra I X).ungradedIncl i (s.eval V) := by
  refine Eq.trans ((baseReesAlgebra I X).toPresheafGradedAlgebra.totalSheafRestrict_inclSheaf
    (J := Opens.grothendieckTopology X.left) f i (s.eval U)) ?_
  exact congrArg ((baseReesAlgebra I X).ungradedIncl i)
    (PresheafOfModules.sections_property s f)

/-- On every open, the section of `ℐᵏ` given by a homogeneous `b` is the function on `X'` by which
`b` acts. -/
theorem pushforwardRingIso_inv_app_ungradedIncl (k : ℕ) (b : ↥(reesGrading I k))
    (U : (Opens X.left)ᵒᵖ) :
    ((pushforwardRingIso (reesAlgebraSheaf (baseIdealSheaf A I X.hom))).inv.hom.app U).hom
        ((baseReesAlgebra I X).ungradedIncl (k : ℤ) ((gradedReesSection I X b).eval U)) =
      AlgebraicGeometry.baseRingToSections ↥(reesAlgebra I)
        (Over.mk (reesSpecStructure I X))
        (op ((reesRelativeSpec I X).hom ⁻¹ᵁ U.unop)) (b : ↥(reesAlgebra I)) := by
  have hres := ungradedSheaf_map_ungradedIncl_eval I X (k : ℤ) (gradedReesSection I X b)
    (U.unop.leTop.op : (op (⊤ : X.left.Opens)) ⟶ U)
  have hnat := NatTrans.naturality_apply
    (pushforwardRingIso (reesAlgebraSheaf (baseIdealSheaf A I X.hom))).inv.hom
    (U.unop.leTop.op : (op (⊤ : X.left.Opens)) ⟶ U)
    ((baseReesAlgebra I X).ungradedIncl (k : ℤ)
      ((gradedReesSection I X b).eval (op (⊤ : X.left.Opens))))
  refine Eq.trans (congrArg (fun z ↦
    ((pushforwardRingIso (reesAlgebraSheaf (baseIdealSheaf A I X.hom))).inv.hom.app U).hom z)
    hres.symm) ?_
  refine hnat.trans ?_
  exact congrArg
    (fun z ↦ (((DCAG.AlgebraicGeometry.AffineQcohPushforward.pushforwardRing
      (relativeSpecToBase (reesAlgebraSheaf (baseIdealSheaf A I X.hom))).base
      (relativeSpec (reesAlgebraSheaf (baseIdealSheaf A I X.hom))).ringCatSheaf).obj.map
        (U.unop.leTop.op : (op (⊤ : X.left.Opens)) ⟶ U)).hom) z)
    (specAlgebraRingHom_reesSpecStructure_reesGrading I X k b).symm

variable (M : SheafOfModules.GradedModule.{u, u, u} (baseReesAlgebra I X))
  (hqc : ∀ n : ℤ, (pieceModule M n).IsQuasicoherent)
  (hneg : ∀ n : ℤ, n < 0 → IsZero (M.piece n : X.left.Modules))

/-! ### Compatibility with the action -/

/-- The isomorphism `∐ₙ Mₙ ≅ π_* F'` as a composite. -/
theorem reesCoprodPushforwardIso_hom :
    (reesCoprodPushforwardIso I X M hqc hneg).hom =
      (SheafOfModules.GradedModule.coprodIsoUngradedSheaf M hneg).hom ≫
        (SheafOfModules.restrictScalars (AlgebraSheaf.structureMap
            (reesAlgebraSheaf (baseIdealSheaf A I X.hom)))).map
          ((ObjectProperty.ι _).map (reesBaseChangeModuleIso I X M hqc hneg).inv) ≫
        eqToHom (restrictScalars_relativeSpecQcohEquivalence_functor_obj_obj
          (reesAlgebraSheaf (baseIdealSheaf A I X.hom))
          ((relativeSpecQcohEquivalence
            (reesAlgebraSheaf (baseIdealSheaf A I X.hom))).inverse.obj
              (reesTotalQcoh I X M hqc hneg))) := rfl

/-- Let `φ` be linear over `⨁ₙ ℐⁿ` on the module `⨁ₙ Mₙ`, and `T` the multiplication by the section
given by `b` on its target.  Then `φ` takes the action of `b` on `Mₙ` to `T`. -/
private theorem rees_smul_key (k n : ℕ) (b : ↥(reesGrading I k))
    {N : SheafOfModules.{u} (baseReesAlgebra I X).ungradedSheaf}
    (φ : SheafOfModules.GradedModule.ungradedSheaf M ⟶ N) (T : N ⟶ N)
    (hT : ∀ (U : (Opens X.left)ᵒᵖ) (w : (N.val.obj U : Type u)),
      T.val.app U w =
        (baseReesAlgebra I X).ungradedIncl (k : ℤ) ((gradedReesSection I X b).eval U) • w) :
    actHom I X M b (n : ℤ) (degree_add_eq k n) ≫
        Limits.Sigma.ι (fun m : ℕ ↦ M.piece (m : ℤ)) (k + n) ≫
          (SheafOfModules.GradedModule.coprodIsoUngradedSheaf M hneg).hom ≫
          (SheafOfModules.restrictScalars (AlgebraSheaf.structureMap
            (reesAlgebraSheaf (baseIdealSheaf A I X.hom)))).map φ =
      (Limits.Sigma.ι (fun m : ℕ ↦ M.piece (m : ℤ)) n ≫
          (SheafOfModules.GradedModule.coprodIsoUngradedSheaf M hneg).hom ≫
          (SheafOfModules.restrictScalars (AlgebraSheaf.structureMap
            (reesAlgebraSheaf (baseIdealSheaf A I X.hom)))).map φ) ≫
        (SheafOfModules.restrictScalars (AlgebraSheaf.structureMap
          (reesAlgebraSheaf (baseIdealSheaf A I X.hom)))).map T := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  ext x
  have hA := (SheafOfModules.GradedModule.coprodIsoUngradedSheaf_hom_sigma_ι_smul M hneg U k n
    (k + n) (degree_add_eq k n) ((gradedReesSection I X b).eval U) x).symm
  refine Eq.trans (congrArg (fun z ↦ φ.val.app U z) hA) ?_
  refine ((φ.val.app U).hom.map_smul _ _).trans ?_
  refine Eq.trans ?_ (hT U _).symm
  exact congrArg (fun z ↦
    (baseReesAlgebra I X).ungradedIncl (k : ℤ) ((gradedReesSection I X b).eval U) • z)
    (congrArg (fun y ↦ φ.val.app U y)
      (SheafOfModules.GradedModule.coprodIsoUngradedSheaf_hom_sigma_ι M hneg U n x).symm)

/-- For `b` homogeneous, the direct image of the multiplication by `b` on `F'` corresponds to the
action of `b` on `∐ₙ Mₙ`. -/
theorem reesSmulCompatible :
    ReesSmulCompatible I X M (reesBaseChangeModule I X M hqc hneg)
      (reesCoprodPushforwardIso I X M hqc hneg) := by
  intro k n b
  let : Linear ↥(reesAlgebra I) (reesRelativeSpec I X).left.Modules :=
    AlgebraicGeometry.modulesLinear ↥(reesAlgebra I) (Over.mk (reesSpecStructure I X))
  rw [reesCoprodPushforwardIso_hom I X M hqc hneg]
  exact rees_assemble
      (rees_smul_key I X M hneg k n b
        ((ObjectProperty.ι _).map (reesBaseChangeModuleIso I X M hqc hneg).inv)
        ((ObjectProperty.ι _).map ((relativeSpecQcohEquivalence
          (reesAlgebraSheaf (baseIdealSheaf A I X.hom))).functor.map
          (ObjectProperty.homMk ((b : ↥(reesAlgebra I)) • 𝟙
            (reesBaseChangeModule I X M hqc hneg)))))
        (by
          intro U w
          exact congrArg (fun t : (reesRelativeSpec I X).left.ringCatSheaf.obj.obj
              (op ((reesRelativeSpec I X).hom ⁻¹ᵁ U.unop)) ↦
            t • id (α := ((reesBaseChangeModule I X M hqc hneg).val.obj
              (op ((reesRelativeSpec I X).hom ⁻¹ᵁ U.unop)) : Type u)) w)
            (pushforwardRingIso_inv_app_ungradedIncl I X k b U).symm))
      (restrictScalars_relativeSpecQcohEquivalence_functor_map
        (reesAlgebraSheaf (baseIdealSheaf A I X.hom))
        (ObjectProperty.homMk ((b : ↥(reesAlgebra I)) • 𝟙
          (reesBaseChangeModule I X M hqc hneg))))

/-! ### The isomorphism over the Rees algebra -/

variable (p : ℕ) (hX : AlgebraicGeometry.IsProper X.hom)

attribute [local irreducible] DCAG.Cohomology.AffineComparison.cohomologyIsoPushforward
  reesClosedImmersion reesClosedImmersionOver

/-- The isomorphism of the cohomology groups takes the product of homogeneous elements to the
product. -/
theorem reesCmpAddEquiv_smul_of (k n : ℕ) (b : ↥(reesGrading I k))
    (x : gradedCohomologyPiece I X M p n) :
    letI := isQuasicoherent_reesBaseChangeModule I X M hqc hneg
    reesCmpAddEquiv I X M p (reesBaseChangeModule I X M hqc hneg) hX
        (reesCoprodPushforwardIso I X M hqc hneg)
        (DirectSum.of (gradedCohomologyPiece I X M p) (k + n)
          (gradedCohomologySmul I X M p b x)) =
      specAlgebraRingHom ↥(reesAlgebra I) (reesSpecStructure I X) (b : ↥(reesAlgebra I)) •
        reesCmpAddEquiv I X M p (reesBaseChangeModule I X M hqc hneg) hX
          (reesCoprodPushforwardIso I X M hqc hneg)
          (DirectSum.of (gradedCohomologyPiece I X M p) n x) := by
  let := isQuasicoherent_reesBaseChangeModule I X M hqc hneg
  have e2 := congrArg (fun φ : M.piece (n : ℤ) ⟶
      (AlgebraicGeometry.Scheme.Modules.pushforward (reesRelativeSpec I X).hom).obj
        (reesBaseChangeModule I X M hqc hneg) ↦
    (((moduleGlobalSections X.left).rightDerived p).map φ).hom x)
    (reesSmulCompatible I X M hqc hneg k n b)
  have hL := (map_three X p (actHom I X M b (n : ℤ) (degree_add_eq k n))
    (Limits.Sigma.ι (fun m : ℕ ↦ M.piece (m : ℤ)) (k + n))
    (reesCoprodPushforwardIso I X M hqc hneg).hom x).trans
    (congrArg (fun φ ↦ ((cohomologyFunctor X p).map φ).hom x) (Category.assoc _ _ _))
  have hR := (map_three X p (Limits.Sigma.ι (fun m : ℕ ↦ M.piece (m : ℤ)) n)
    (reesCoprodPushforwardIso I X M hqc hneg).hom
    ((AlgebraicGeometry.Scheme.Modules.pushforward (reesRelativeSpec I X).hom).map
      (let : Linear ↥(reesAlgebra I) (reesRelativeSpec I X).left.Modules :=
         AlgebraicGeometry.modulesLinear ↥(reesAlgebra I) (Over.mk (reesSpecStructure I X))
       (b : ↥(reesAlgebra I)) • 𝟙 (reesBaseChangeModule I X M hqc hneg))) x).trans
    (congrArg (fun φ ↦ ((cohomologyFunctor X p).map φ).hom x) (Category.assoc _ _ _))
  refine (reesCmpAddEquiv_of I X M p (reesBaseChangeModule I X M hqc hneg) hX
    (reesCoprodPushforwardIso I X M hqc hneg) (k + n)
    (gradedCohomologySmul I X M p b x)).trans ?_
  refine Eq.trans ?_ (congrArg (fun z ↦
      specAlgebraRingHom ↥(reesAlgebra I) (reesSpecStructure I X) (b : ↥(reesAlgebra I)) • z)
    (reesCmpAddEquiv_of I X M p (reesBaseChangeModule I X M hqc hneg) hX
      (reesCoprodPushforwardIso I X M hqc hneg) n x)).symm
  refine Eq.trans ?_
    (smul_cohomologyIsoPushforward_inv I X p (reesBaseChangeModule I X M hqc hneg)
      (b : ↥(reesAlgebra I)) _).symm
  exact congrArg (DCAG.Cohomology.AffineComparison.cohomologyIsoPushforward
    (reesRelativeSpec I X).hom (reesBaseChangeModule I X M hqc hneg) p).inv.hom
    (hL.trans (e2.trans hR.symm))

attribute [local instance] cohomologyGradedModule

/-- The isomorphism of the cohomology groups is linear over `⨁ₖ Iᵏ`. -/
theorem reesCmpAddEquiv_smul (c : ⨁ k, ↥(reesGrading I k))
    (y : ⨁ n : ℕ, gradedCohomologyPiece I X M p n) :
    letI := isQuasicoherent_reesBaseChangeModule I X M hqc hneg
    reesCmpAddEquiv I X M p (reesBaseChangeModule I X M hqc hneg) hX
        (reesCoprodPushforwardIso I X M hqc hneg) (c • y) =
      specAlgebraRingHom ↥(reesAlgebra I) (reesSpecStructure I X)
          ((DirectSum.decomposeRingEquiv (reesGrading I)).symm c) •
        reesCmpAddEquiv I X M p (reesBaseChangeModule I X M hqc hneg) hX
          (reesCoprodPushforwardIso I X M hqc hneg) y := by
  let := isQuasicoherent_reesBaseChangeModule I X M hqc hneg
  induction c using DirectSum.induction_on with
  | zero => simp
  | of k b =>
      induction y using DirectSum.induction_on with
      | zero => simp
      | of n x =>
          rw [DirectSum.Gmodule.of_smul_of]
          refine Eq.trans (reesCmpAddEquiv_smul_of I X M hqc hneg p hX k n b x) ?_
          exact congrArg (fun r ↦ specAlgebraRingHom ↥(reesAlgebra I) (reesSpecStructure I X) r •
            reesCmpAddEquiv I X M p (reesBaseChangeModule I X M hqc hneg) hX
              (reesCoprodPushforwardIso I X M hqc hneg)
              (DirectSum.of (gradedCohomologyPiece I X M p) n x))
            (DirectSum.decompose_symm_of (reesGrading I) b).symm
      | add y y' hy hy' => simp only [smul_add, map_add, hy, hy']
  | add c c' hc hc' => simp only [add_smul, map_add, hc, hc']

/-- The isomorphism `⨁ₙ Hᵖ(X, Mₙ) ≅ Hᵖ(X', F')` over the Rees algebra. -/
def reesCmp :
    letI := gradedCohomologySumModuleRees I X M p hneg
    letI := isQuasicoherent_reesBaseChangeModule I X M hqc hneg
    gradedCohomologySum M p ≃ₗ[↥(reesAlgebra I)]
      ↥((ModuleCat.restrictScalars (specAlgebraRingHom ↥(reesAlgebra I)
          (reesSpecStructure I X))).obj
        (cohomologyOf (reesRelativeSpec I X).left p
          (reesBaseChangeModule I X M hqc hneg))) :=
  letI := isQuasicoherent_reesBaseChangeModule I X M hqc hneg
  letI := gradedCohomologySumModule I X M p hneg
  letI := gradedCohomologySumModuleRees I X M p hneg
  AddEquiv.toLinearEquiv
    ((natIntSumEquiv I X M p hneg).symm.trans
      (reesCmpAddEquiv I X M p (reesBaseChangeModule I X M hqc hneg) hX
        (reesCoprodPushforwardIso I X M hqc hneg)))
    (fun r z ↦ by
      change reesCmpAddEquiv I X M p (reesBaseChangeModule I X M hqc hneg) hX
          (reesCoprodPushforwardIso I X M hqc hneg)
          ((natIntSumEquiv I X M p hneg).symm
            (DirectSum.decomposeRingEquiv (reesGrading I) r • z)) = _
      rw [moduleOfAddEquiv_symm_smul, reesCmpAddEquiv_smul I X M hqc hneg p hX,
        RingEquiv.symm_apply_apply]
      rfl)

include hqc hneg hX

/-- Let `X` be proper over `Spec A` with `A` Noetherian and `M` quasi-coherent of finite type
without negative pieces.  Then `⨁ₙ Hᵖ(X, Mₙ)` is finite over the Rees algebra of `I`. -/
theorem isCohomologyReesFiniteOfGradedModule [IsNoetherianRing A]
    (hft : M.IsFiniteType) :
    IsCohomologyReesFiniteOfGradedModule I X M p :=
  have := isQuasicoherent_reesBaseChangeModule I X M hqc hneg
  have := isCoherent_reesBaseChangeModule I X M hX hqc hft hneg
  isCohomologyReesFiniteOfGradedModule_of_closedImmersion I X M p hX hneg
    (reesClosedImmersion I X) (isClosedImmersion_reesClosedImmersion I X)
    (reesBaseChangeModule I X M hqc hneg)
    (reesCmp I X M hqc hneg p hX)

end Rees

end DCAG.Cohomology.FormalFunctions
