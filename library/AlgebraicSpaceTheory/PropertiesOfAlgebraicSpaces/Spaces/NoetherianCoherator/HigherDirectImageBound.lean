/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NoetherianCoherator/HigherDirectImageBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeMap
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QcqsInduction
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactQuasiSeparatedOverAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.NoetherianCoherator.MayerVietorisVanishing
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# A bound on the degrees of the higher direct images over an affine target

Let `X` be a quasi-compact and quasi-separated algebraic space and `h : X ⟶ T` a morphism to an
affine algebraic space. There is an integer `N` such that `R^p h_*𝓖 = 0` for every quasi-coherent
`𝒪_X`-module `𝓖` and every `p ≥ N`.

## Main results

* `AlgebraicGeometry.Space.exists_isZero_rightDerived_modulePushforward_of_isAffineSpace`: the bound
  over an affine target.
* `AlgebraicGeometry.Space.exists_isZero_rightDerived_modulePushforward_of_qcqs`: the bound for a
  morphism between quasi-compact quasi-separated algebraic spaces, by restriction to an affine
  surjective étale chart of the target (Stacks 03H6), the base change of Stacks 03LX for higher
  direct images, and faithfulness of restriction to a surjective chart.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] hasInjectiveResolutions_modules

attribute [local instance 5000] modulePushforward_additive

attribute [local instance] etaleModulePullback_additive

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A uniform vanishing bound for the higher direct images of quasi-coherent modules along a
morphism of algebraic spaces. -/
abbrev HasBoundedHigherDirectImages {Y T : AlgebraicSpaces B S hS} (h : Y ⟶ T) : Prop :=
  ∃ N : ℕ, ∀ G : Modules.{u, u} B S hS Y.1 Y.2, G.IsQuasicoherentOnSite → ∀ p : ℕ, N ≤ p →
    IsZero (((modulePushforward B S hS h).rightDerived p).obj G)

/-- For a morphism `h : X ⟶ T` and `g : Y ⟶ X`, a uniform vanishing bound for the higher direct
images of quasi-coherent modules along `Y ⟶ X ⟶ T`. -/
abbrev HigherDirectImageBounded {X T : AlgebraicSpaces B S hS} (h : X ⟶ T)
    (Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (g : Y ⟶ X.1) : Prop :=
  ∀ hY : IsAlgebraicSpace B S hS Y, HasBoundedHigherDirectImages B S hS
    ((ObjectProperty.homMk g : (⟨Y, hY⟩ : AlgebraicSpaces B S hS) ⟶ X) ≫ h)

/-- Let `U` and `V` form an elementary distinguished square over `W` and let `k : W ⟶ T`. If the
higher direct images of quasi-coherent modules along the restrictions of `k` to `U`, `V` and
`U ×_W V` vanish above a fixed degree, then so do those along `k`. -/
theorem hasBoundedHigherDirectImages_of_isElementaryDistinguishedSquare
    {W T : AlgebraicSpaces B S hS} {U : Subfunctor W.1} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : V ⟶ W.1} (hsq : IsElementaryDistinguishedSquare B S hS W.2 U f) (k : W ⟶ T)
    (hU : HasBoundedHigherDirectImages B S hS (edsOpenHom B S hS hsq ≫ k))
    (hV : HasBoundedHigherDirectImages B S hS (edsEtaleHom B S hS hsq ≫ k))
    (hP : HasBoundedHigherDirectImages B S hS (edsInterHom B S hS hsq ≫ k)) :
    HasBoundedHigherDirectImages B S hS k := by
  obtain ⟨NU, hNU⟩ := hU
  obtain ⟨NV, hNV⟩ := hV
  obtain ⟨NP, hNP⟩ := hP
  refine ⟨max NU (max NV (NP + 1)) + 1, fun G hG p hp ↦ ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by lia⟩
  exact isZero_rightDerived_succ_of_eds B S hS hsq k G q
    (hNU _ (isQuasicoherentOnSite_etaleModulePullback B S hS _ (isEtale_edsOpenHom B S hS hsq) G hG)
      (q + 1) (by lia))
    (hNV _ (isQuasicoherentOnSite_etaleModulePullback B S hS _ (isEtale_edsEtaleHom B S hS hsq) G
      hG) (q + 1) (by lia))
    (hNP ((etaleModulePullback.{u, u} B S hS _ (isEtale_edsInterHom B S hS hsq)).obj G)
      (isQuasicoherentOnSite_etaleModulePullback B S hS _ (isEtale_edsInterHom B S hS hsq) G hG)
      q (by lia))

/-- The higher direct images of quasi-coherent modules along a morphism from a quasi-compact
quasi-separated algebraic space to an affine one vanish above a fixed degree. -/
theorem exists_isZero_rightDerived_modulePushforward_of_isAffineSpace {X T : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (hT : IsAffineSpace B S hS T.1) (h : X ⟶ T) :
    ∃ N : ℕ, ∀ G : Modules.{u, u} B S hS X.1 X.2, G.IsQuasicoherentOnSite → ∀ p : ℕ, N ≤ p →
      IsZero (((modulePushforward B S hS h).rightDerived p).obj G) := by
  have key := qcqs_induction_on_self B S hS X hXqc hXqs (HigherDirectImageBounded B S hS h)
    (fun V hV hY ↦ (⟨1, fun G hG p hp ↦
      isZero_rightDerived_modulePushforward_of_isAffineHom_of_isQuasicoherentOnSite B S hS _
        (isAffineHom_of_isAffineSpace B S hS _ hV hT) G hG p hp⟩ :
        HasBoundedHigherDirectImages B S hS _))
    (by
      intro W V U f hcomp hsq _ _ _ _ hPU hPV hPpb hY
      have eV : edsEtaleHom B S hS hsq ≫ (W.1.hom ≫ h) =
          (ObjectProperty.homMk V.1.hom.hom :
            (⟨V.1.left.1, hsq.isAlgebraicSpace⟩ : AlgebraicSpaces B S hS) ⟶ X) ≫ h := by
        ext1
        change f ≫ W.1.hom.hom ≫ h.hom = V.1.hom.hom ≫ h.hom
        rw [← Category.assoc, hcomp]
      refine hasBoundedHigherDirectImages_of_isElementaryDistinguishedSquare B S hS hsq
        (W.1.hom ≫ h) (hPU hsq.isOpenSubspace.1) ?_ (hPpb (edsInter B S hS hsq).2)
      rw [eV]
      exact hPV hsq.isAlgebraicSpace)
  have e : (ObjectProperty.homMk (𝟙 X.1) : X ⟶ X) ≫ h = h := by
    ext1
    exact Category.id_comp _
  have hX := key X.2
  rwa [e] at hX

/-- A faithful additive functor reflects zero objects. -/
theorem _root_.CategoryTheory.Functor.isZero_of_isZero_obj_of_faithful {C D : Type*} [Category* C]
    [Category* D] [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Faithful] [F.Additive] {M : C}
    (h : IsZero (F.obj M)) : IsZero M :=
  (IsZero.iff_id_eq_zero M).2 <| F.map_injective <| by
    rw [F.map_id, F.map_zero]; exact h.eq_of_src _ _

/-- The higher direct images of quasi-coherent modules along a morphism of quasi-compact
quasi-separated algebraic spaces vanish above a fixed degree. -/
theorem exists_isZero_rightDerived_modulePushforward_of_qcqs
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1) :
    ∃ N : ℕ, ∀ G : Modules.{u, u} B S hS X.1 X.2, G.IsQuasicoherentOnSite → ∀ p : ℕ, N ≤ p →
      IsZero (((modulePushforward B S hS f).rightDerived p).obj G) := by
  obtain ⟨U, g₀, hU, hsurj, het⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS Y.1 Y.2).1 hYqc
  let g : schemeSpace U ⟶ Y := ObjectProperty.homMk g₀
  have hVaff : IsAffineSpace B S hS (schemeSpace U).1 := isAffineSpace_yoneda B S hS U hU
  let X₀ := AlgebraicSpaces.fiberProduct B S hS f g
  have hX₀qc : IsQuasiCompactSpace B S hS X₀.1 :=
    isQuasiCompactSpace_pullback B S hS f.hom g.hom X.2 Y.2 hXqc
      hVaff.isQuasiCompactSpace hYqs
  have hX₀qs : IsAbsolutelyQuasiSeparated B S hS X₀.1 :=
    isAbsolutelyQuasiSeparated_pullback B S hS f.hom g.hom X.2 (schemeSpace U).2 Y.2 hXqs
      (hVaff.isAbsolutelyQuasiSeparated B S hS)
  have sq := AlgebraicSpaces.isPullback_fiberProduct B S hS f g
  obtain ⟨N, hN⟩ := exists_isZero_rightDerived_modulePushforward_of_isAffineSpace B S hS
    hX₀qc hX₀qs hVaff (ObjectProperty.homMk (pullback.snd f.hom g.hom) : X₀ ⟶ schemeSpace U)
  refine ⟨N, fun G hG p hp ↦ ?_⟩
  have := faithful_etaleModulePullback.{u, u} B S hS U g het hsurj
  have := etaleModulePullback_additive.{u, u} B S hS g het
  refine (etaleModulePullback.{u, u} B S hS g het).isZero_of_isZero_obj_of_faithful ?_
  refine IsZero.of_iso ?_
    ((moduleHigherPushforwardEtaleBaseChangeIso B S hS _ _ f g sq het p).app G).symm
  exact hN _ (isQuasicoherentOnSite_etaleModulePullback B S hS _ _ G hG) p hp

end AlgebraicGeometry.Space
