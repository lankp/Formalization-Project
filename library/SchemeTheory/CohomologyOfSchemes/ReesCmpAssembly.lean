/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/ReesCmpAssembly.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Natural
public import SchemeTheory.CohomologyOfSchemes.CohomologyCoproductDirectSum
public import SchemeTheory.CohomologyOfSchemes.ReesBaseChangeCoherent
public import SchemeTheory.CohomologyOfSchemes.ReesSpecStructureSections

/-!
# The graded cohomology as the cohomology of the relative spectrum

Let `X` be proper over `Spec A`, `I` an ideal of `A` with Rees algebra `B`, and `π : X' ⟶ X` the
relative spectrum of `⨁ₙ (I 𝒪_X)ⁿ`. For a graded module `M` with `∐ₙ Mₙ ≅ π_* F'` one has
`⨁ₙ Hᵖ(X, Mₙ) ≅ Hᵖ(X, ∐ₙ Mₙ) ≅ Hᵖ(X, π_* F') ≅ Hᵖ(X', F')`.

## Main definitions

* `reesSpecStructure`: the morphism `X' ⟶ Spec B`.
* `reesCmpAddEquiv`: the isomorphism of the cohomology groups.
* `ReesSmulCompatible`: compatibility of `∐ₙ Mₙ ≅ π_* F'` with the action of `B`.
* `reesCoprodPushforwardIso`: the isomorphism `∐ₙ Mₙ ≅ π_* F'`.

## Main results

* `reesCmpAddEquiv_of`: the isomorphism on `Hᵖ(X, Mₙ)`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01SB, 089W, 0897
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.RelativeSpec DCAG.AffineAlgebraEquivalence
open DCAG.AlgebraicGeometry.GradedProperCohomology
open DCAG.Cohomology.AffineBase DCAG.Blowup
open scoped DirectSum

universe u

namespace DCAG.Cohomology.FormalFunctions

noncomputable section

/-- The additive isomorphism of an isomorphism of modules. -/
def addEquivOfModuleIso {R : Type u} [Ring R] {N P : ModuleCat.{u} R} (e : N ≅ P) :
    (N : Type u) ≃+ (P : Type u) where
  toFun := e.hom.hom
  invFun := e.inv.hom
  left_inv x := congrArg (fun φ : N ⟶ N ↦ φ.hom x) e.hom_inv_id
  right_inv y := congrArg (fun φ : P ⟶ P ↦ φ.hom y) e.inv_hom_id
  map_add' := map_add _

/-- An isomorphism of modules, followed by its inverse, is the identity on elements. -/
theorem moduleIso_inv_hom_apply {R : Type u} [Ring R] {N P : ModuleCat.{u} R} (e : N ≅ P)
    (x : (N : Type u)) : e.inv.hom (e.hom.hom x) = x :=
  congrArg (fun φ : N ⟶ N ↦ φ.hom x) e.hom_inv_id

/-- The inverse of an isomorphism of modules, followed by it, is the identity on elements. -/
theorem moduleIso_hom_inv_apply {R : Type u} [Ring R] {N P : ModuleCat.{u} R} (e : N ≅ P)
    (y : (P : Type u)) : e.hom.hom (e.inv.hom y) = y :=
  congrArg (fun φ : P ⟶ P ↦ φ.hom y) e.inv_hom_id

variable {A : Type u} [CommRing A] (I : Ideal A) (X : Over (Spec (.of A)))

/-- A scheme proper over an affine base is quasi-compact. -/
theorem compactSpace_of_isProper (hX : AlgebraicGeometry.IsProper X.hom) :
    CompactSpace (X.left : Type u) :=
  let := hX
  QuasiCompact.compactSpace_of_compactSpace X.hom

/-- A scheme separated over an affine base is quasi-separated. -/
theorem quasiSeparatedSpace_of_isProper (hX : AlgebraicGeometry.IsProper X.hom) :
    QuasiSeparatedSpace (X.left : Type u) :=
  let := hX
  quasiSeparatedSpace_of_quasiSeparated X.hom

variable (M : SheafOfModules.GradedModule.{u, u, u} (baseReesAlgebra I X)) (p : ℕ)

section Assembly

/-- The morphism `X' ⟶ Spec B`, as a closed immersion in `Spec B ×_{Spec A} X` followed by the
projection. -/
abbrev reesSpecStructure : (reesRelativeSpec I X).left ⟶ Spec (.of ↥(reesAlgebra I)) :=
  reesClosedImmersion I X ≫ pullback.fst (Over.mk (reesSpecToBase I)).hom X.hom

variable (F' : (reesRelativeSpec I X).left.Modules) [F'.IsQuasicoherent]
  (hX : AlgebraicGeometry.IsProper X.hom)
  (ε : (∐ fun n : ℕ ↦ M.piece (n : ℤ)) ≅
    (AlgebraicGeometry.Scheme.Modules.pushforward (reesRelativeSpec I X).hom).obj F')

/-- The isomorphism `⨁ₙ Hᵖ(X, Mₙ) ≅ Hᵖ(X', F')` of groups, given by `∐ₙ Mₙ ≅ π_* F'`. -/
def reesCmpAddEquiv :
    (⨁ n : ℕ, gradedCohomologyPiece I X M p n) ≃+
      (cohomologyOf (reesRelativeSpec I X).left p F' : Type u) :=
  haveI := compactSpace_of_isProper X hX
  haveI := quasiSeparatedSpace_of_isProper X hX
  (addEquivOfModuleIso
      (DCAG.Cohomology.CoproductDirectSum.cohomologyCoprodDirectSumIso X.left p
        (fun n : ℕ ↦ M.piece (n : ℤ))).symm).trans
    ((addEquivOfModuleIso (((moduleGlobalSections X.left).rightDerived p).mapIso ε)).trans
      (addEquivOfModuleIso
        (DCAG.Cohomology.AffineComparison.cohomologyIsoPushforward
          (reesRelativeSpec I X).hom F' p).symm))

/-- On `Hᵖ(X, Mₙ)` the isomorphism is the map in cohomology of `Mₙ ⟶ ∐ₙ Mₙ ≅ π_* F'`. -/
theorem reesCmpAddEquiv_of (n : ℕ) (x : gradedCohomologyPiece I X M p n) :
    reesCmpAddEquiv I X M p F' hX ε (DirectSum.of (gradedCohomologyPiece I X M p) n x) =
      (DCAG.Cohomology.AffineComparison.cohomologyIsoPushforward
          (reesRelativeSpec I X).hom F' p).inv.hom
        ((((moduleGlobalSections X.left).rightDerived p).map ε.hom).hom
          ((((moduleGlobalSections X.left).rightDerived p).map
            (Sigma.ι (fun m : ℕ ↦ M.piece (m : ℤ)) n)).hom x)) := by
  have := compactSpace_of_isProper X hX
  have := quasiSeparatedSpace_of_isProper X hX
  have h2 := DCAG.Cohomology.CoproductDirectSum.map_sigmaι_comp_cohomologyCoprodDirectSumIso_hom
    X.left p (fun m : ℕ ↦ M.piece (m : ℤ)) n
  have h3 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h2) x
  refine congrArg (fun w ↦
    (DCAG.Cohomology.AffineComparison.cohomologyIsoPushforward
        (reesRelativeSpec I X).hom F' p).inv.hom
      ((((moduleGlobalSections X.left).rightDerived p).map ε.hom).hom w)) ?_
  exact Eq.trans (congrArg (fun w ↦
    (DCAG.Cohomology.CoproductDirectSum.cohomologyCoprodDirectSumIso X.left p
      (fun m : ℕ ↦ M.piece (m : ℤ))).inv.hom w) h3.symm) (moduleIso_inv_hom_apply _ _)

/-- For `b` homogeneous of degree `k`, the direct image of the multiplication by `b` on `F'`
corresponds to the action of `b` on `∐ₙ Mₙ`. -/
def ReesSmulCompatible : Prop :=
  ∀ (k n : ℕ) (b : ↥(reesGrading I k)),
    actHom I X M b (n : ℤ) (degree_add_eq k n) ≫
        Limits.Sigma.ι (fun m : ℕ ↦ M.piece (m : ℤ)) (k + n) ≫ ε.hom =
      Limits.Sigma.ι (fun m : ℕ ↦ M.piece (m : ℤ)) n ≫ ε.hom ≫
        (AlgebraicGeometry.Scheme.Modules.pushforward (reesRelativeSpec I X).hom).map
          (letI : Linear ↥(reesAlgebra I) (reesRelativeSpec I X).left.Modules :=
             AlgebraicGeometry.modulesLinear ↥(reesAlgebra I) (Over.mk (reesSpecStructure I X))
           (b : ↥(reesAlgebra I)) • 𝟙 F')

attribute [local irreducible] DCAG.Cohomology.AffineComparison.cohomologyIsoPushforward
  reesClosedImmersion reesClosedImmersionOver

/-- The multiplication by an element of `B` on `Hᵖ(X', F')` is that on `Hᵖ(X, π_* F')` given by the
direct image. -/
theorem smul_cohomologyIsoPushforward_inv (r : ↥(reesAlgebra I))
    (v : ((((moduleGlobalSections X.left).rightDerived p).obj
      ((AlgebraicGeometry.Scheme.Modules.pushforward
        (reesRelativeSpec I X).hom).obj F')) : Type u)) :
    specAlgebraRingHom ↥(reesAlgebra I) (reesSpecStructure I X) r •
        (DCAG.Cohomology.AffineComparison.cohomologyIsoPushforward
          (reesRelativeSpec I X).hom F' p).inv.hom v =
      (DCAG.Cohomology.AffineComparison.cohomologyIsoPushforward
          (reesRelativeSpec I X).hom F' p).inv.hom
        ((((moduleGlobalSections X.left).rightDerived p).map
          ((AlgebraicGeometry.Scheme.Modules.pushforward (reesRelativeSpec I X).hom).map
            (letI : Linear ↥(reesAlgebra I) (reesRelativeSpec I X).left.Modules :=
               AlgebraicGeometry.modulesLinear ↥(reesAlgebra I)
                 (Over.mk (reesSpecStructure I X))
             r • 𝟙 F'))).hom v) := by
  have h := DCAG.Cohomology.AffineComparison.cohomologyIsoPushforward_baseSmul
    (Over.mk (reesSpecStructure I X)) (reesRelativeSpec I X).hom F' p r
    ((DCAG.Cohomology.AffineComparison.cohomologyIsoPushforward
      (reesRelativeSpec I X).hom F' p).inv.hom v)
  rw [moduleIso_hom_inv_apply] at h
  exact (moduleIso_inv_hom_apply
      (DCAG.Cohomology.AffineComparison.cohomologyIsoPushforward
        (reesRelativeSpec I X).hom F' p) _).symm.trans
    (congrArg (DCAG.Cohomology.AffineComparison.cohomologyIsoPushforward
      (reesRelativeSpec I X).hom F' p).inv.hom h)

/-- The cohomology takes a composite of three morphisms to the composite of the maps, on elements.
-/
theorem map_three {N₁ N₂ N₃ N₄ : X.left.Modules} (f : N₁ ⟶ N₂) (g : N₂ ⟶ N₃)
    (h : N₃ ⟶ N₄) (x : (cohomologyFunctor X p).obj N₁) :
    ((cohomologyFunctor X p).map h).hom (((cohomologyFunctor X p).map g).hom
        (((cohomologyFunctor X p).map f).hom x)) =
      ((cohomologyFunctor X p).map ((f ≫ g) ≫ h)).hom x := by
  rw [cohomologyFunctor_map_comp_apply, cohomologyFunctor_map_comp_apply]
  exact congrArg (fun φ : N₁ ⟶ N₄ ↦ ((cohomologyFunctor X p).map φ).hom x)
    (Category.assoc f g h).symm

end Assembly

/-- The module over the algebra `𝒜` of a quasi-coherent module `G` on the relative spectrum is, as a
module on `S`, the direct image of `G`. -/
theorem restrictScalars_relativeSpecQcohEquivalence_functor_obj_obj
    {S : Scheme.{u}} (𝒜 : AlgebraSheaf S) [AlgebraSheaf.IsQuasicoherent 𝒜]
    (G : (SheafOfModules.isQuasicoherent (relativeSpec 𝒜).ringCatSheaf).FullSubcategory) :
    (SheafOfModules.restrictScalars (AlgebraSheaf.structureMap 𝒜)).obj
        ((relativeSpecQcohEquivalence 𝒜).functor.obj G).obj =
      (AlgebraicGeometry.Scheme.Modules.pushforward (relativeSpecToBase 𝒜)).obj G.obj := by
  have hmap : AlgebraSheaf.structureMap 𝒜 ≫ (pushforwardRingIso 𝒜).inv =
      (relativeSpecToBase 𝒜).toRingCatSheafHom :=
    (Iso.comp_inv_eq _).2 (structureMap_comp_pushforwardRingIso 𝒜).symm
  change (SheafOfModules.restrictScalars
      (AlgebraSheaf.structureMap 𝒜 ≫ (pushforwardRingIso 𝒜).inv)).obj
    ((DCAG.AlgebraicGeometry.AffineQcohPushforward.pushforwardModules
      (relativeSpecToBase 𝒜).base (relativeSpec 𝒜).ringCatSheaf).obj G.obj) = _
  exact congrArg (fun α ↦ (SheafOfModules.restrictScalars α).obj
    ((DCAG.AlgebraicGeometry.AffineQcohPushforward.pushforwardModules
      (relativeSpecToBase 𝒜).base (relativeSpec 𝒜).ringCatSheaf).obj G.obj)) hmap

/-- The isomorphism `∐ₙ Mₙ ≅ π_* F'`. -/
def reesCoprodPushforwardIso
    (hqc : ∀ n : ℤ, (pieceModule M n).IsQuasicoherent)
    (hneg : ∀ n : ℤ, n < 0 → IsZero (M.piece n : X.left.Modules)) :
    (∐ fun n : ℕ ↦ M.piece (n : ℤ)) ≅
      (AlgebraicGeometry.Scheme.Modules.pushforward (reesRelativeSpec I X).hom).obj
        (reesBaseChangeModule I X M hqc hneg) :=
  SheafOfModules.GradedModule.coprodIsoUngradedSheaf M hneg ≪≫
    ((SheafOfModules.restrictScalars
        (AlgebraSheaf.structureMap
          (DCAG.Blowup.reesAlgebraSheaf (baseIdealSheaf A I X.hom)))).mapIso
      ((ObjectProperty.ι _).mapIso (reesBaseChangeModuleIso I X M hqc hneg))).symm ≪≫
    eqToIso (restrictScalars_relativeSpecQcohEquivalence_functor_obj_obj
      (DCAG.Blowup.reesAlgebraSheaf (baseIdealSheaf A I X.hom)) _)

end

end DCAG.Cohomology.FormalFunctions
