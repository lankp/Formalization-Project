/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekStructureSheafCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProjectiveSpace.AffineChartPullbackComparison
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.AffineRightAdjointDerivedHom
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SeparatedFiniteTypeOpens
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BoundedBelow
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BoundedBelowPlus
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.ProperRestriction
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.ClosureCompactification
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.OpenRestriction
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekStructureSheafChartsPredicate
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationTransportModels
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FibreDimensionBound

/-!
# The upper shriek functor on affine opens

Let `f : X ⟶ Y` be a morphism of schemes separated and of finite type over a Noetherian scheme.
Let `U = Spec A` and `V = Spec R` be affine opens with `U ⊆ f⁻¹(V)`, let `A = P/I` with `P = R[x_1,
…, x_n]`, and let `ω` over `R` give the bounded below complex `E` on `V`.  Then `RHom_P(A, ω ⊗
P)[n]` gives `f^! E` on `U`.  The proof uses the closure of `U` in `Pⁿ_V` as compactification.

## Main definitions

* `DCAG.Duality.chartImmersion`: the closed immersion `U ⟶ Spec P`.
* `DCAG.Duality.ChartCompactification.compactification`: the closure of `U` in `Pⁿ_V`.

## Main results

* `DCAG.Duality.nonempty_twistedInverseImage_specMap_derivedTilde_iso`: the twisted inverse image
  along `Spec S ⟶ Spec R` is `RHom_R(S, -)`, [Stacks, Tag 0A9F].
* `DCAG.Duality.upperShriekCharts`: the statement for bounded below `E`, [Stacks, Tag 0BV2].
* `DCAG.Duality.upperShriekStructureSheafCharts`: the case of the structure sheaf.

## References

* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks Project, Tag 0A9F](https://stacks.math.columbia.edu/tag/0A9F)
* [Stacks Project, Tag 0A9L](https://stacks.math.columbia.edu/tag/0A9L)
* [Stacks Project, Tag 0BV2](https://stacks.math.columbia.edu/tag/0BV2)
-/

-- The locally small derived categories, which are not global instances.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Duality

/-! ### Affine schemes -/

/-- The twisted inverse image along `Spec φ`, for `φ : R ⟶ S`, of the complex of sheaves of `M` is
that of `RHom_R(S, M)` ([Stacks, Tag 0A9F]). -/
theorem nonempty_twistedInverseImage_specMap_derivedTilde_iso {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (M : DerivedCategory (ModuleCat.{u} R)) :
    Nonempty ((twistedInverseImage (Spec.map φ)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).obj ((derivedTilde R).obj M) ≅
      (derivedTilde S).obj ((Dualizing.AnyModel.derivedHom.{u, u, u, u, u} φ.hom).obj M)) :=
  let ⟨e⟩ := nonempty_derivedTilde_comp_rightAdjoint_iso_derivedHom φ
    (twistedInverseImageAdjunction (Spec.map φ)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
  ⟨e.app M⟩

/-! ### The twisted inverse image of an isomorphism is restriction -/

section Iso

variable {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
  [QuasiSeparatedSpace Y] (e : X ⟶ Y) [IsIso e] [IsOpenImmersion e]

/-- The twisted inverse image along an isomorphism is the restriction along it. -/
def twistedInverseImageIsoRestrictOfIsIso :
    twistedInverseImage e (isQuasicoherent_homology_derivedPushforward_of_qcqs e) ≅
      OpenImmersion.restrictedDerivedRestrict e :=
  let E := quasiCoherentDerivedPushforwardEquivalenceOfIsIso e
    (isQuasicoherent_homology_derivedPushforward_of_qcqs e)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs (inv e))
    (isQuasicoherent_homology_derivedPushforward_of_qcqs (𝟙 X))
    (isQuasicoherent_homology_derivedPushforward_of_qcqs (𝟙 Y))
  twistedInverseImageIsoOfIsIso e _ _
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (𝟙 X))
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (𝟙 Y)) ≪≫
    (Adjunction.leftAdjointUniq
      (OpenImmersion.restrictedDerivedRestrictAdjunction e) E.symm.toAdjunction).symm

end Iso

/-! ### Derived Hom at the two models of the derived category -/

section DerivedHomModel

variable {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)

/-- `RHom_A(B, M)` at the standard and at the locally small derived category are isomorphic. -/
def derivedHomStandardIsoLocallySmall
    (M : @DerivedCategory (ModuleCat.{u} A) _ _ (HasDerivedCategory.standard _)) :
    @Functor.obj _ _ _ _
        (Dualizing.AnyModel.derivedHom.{u, u, u, u, u} φ) (M : DerivedCategory (ModuleCat.{u} A)) ≅
      ((DCAG.Injectives.grothendieckModelEquiv (ModuleCat.{u} B)).functor.obj
        ((@Dualizing.AnyModel.derivedHom.{u, u, u, u + 1, u + 1} A B _ _
          (HasDerivedCategory.standard _) (HasDerivedCategory.standard _) φ).obj M)) :=
  ((DCAG.DerivedModel.rightDerivedModelIso
    (HomotopyCategory.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))
    (L₁ := @DerivedCategory.Qh (ModuleCat.{u} A) _ _ (HasDerivedCategory.standard _))
    (L₂ := @DerivedCategory.Qh (ModuleCat.{u} A) _ _ inferInstance)
    (G := (DCAG.Injectives.grothendieckModelEquiv (ModuleCat.{u} A)).functor)
    (J := (DCAG.Injectives.grothendieckModelEquiv (ModuleCat.{u} B)).functor)
    (Functor.totalRightDerivedUnit _ _ _) (Functor.totalRightDerivedUnit _ _ _)
    (DCAG.DerivedModel.shrinkComparisonQhIso (ModuleCat.{u} A)).symm
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
      (DCAG.DerivedModel.shrinkComparisonQhIso (ModuleCat.{u} B)).symm)).app M).symm

end DerivedHomModel

/-- The derived pullback along an open immersion of a bounded below complex is bounded below. -/
theorem isBoundedBelow_quasiCoherentDerivedPullback_obj {Z W : Scheme.{u}} (e : Z ⟶ W)
    [IsOpenImmersion e] (K : quasiCoherentDerivedCategory W)
    (hK : DerivedCategoryB.IsBoundedBelow K.obj) :
    DerivedCategoryB.IsBoundedBelow ((quasiCoherentDerivedPullback' e).obj K).obj :=
  let ⟨n₀, hn₀⟩ := hK
  ⟨n₀, fun m hm ↦ ((Scheme.Modules.restrictFunctor e).map_isZero (hn₀ m hm)).of_iso
    ((DerivedCategory.homologyFunctor Z.Modules m).mapIso
        ((derivedRestrictIsoDerivedPullback e).app K.obj).symm ≪≫
      (CategoryTheory.Functor.mapDerivedCategoryHomologyIso
        (Scheme.Modules.restrictFunctor e) m).app K.obj)⟩

/-! ### The affine chart -/

section AffineChart

variable {X : Scheme.{u}} (U : X.Opens) (hU : IsAffineOpen U) {R : CommRingCat.{u}}
  {φ : R →+* Γ(X, U)} (p : Dualizing.PolynomialPresentation φ)

/-- The closed immersion `U ≅ Spec Γ(X, U) ⟶ Spec P` of a polynomial presentation `P → Γ(X, U)`. -/
abbrev chartImmersion : U.toScheme ⟶ Spec (CommRingCat.of p.Poly) :=
  hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom p.toRingHom)

/-- For an isomorphism `e`, the twisted inverse image along `e ≫ q` of `O⟦n⟧` is the shift by `n` of
the restriction along `e` of `q^× O`. -/
private def twistedInverseImageCompObjShiftIso {A B C : Scheme.{u}} [CompactSpace A]
    [QuasiSeparatedSpace A] [CompactSpace B] [QuasiSeparatedSpace B] [CompactSpace C]
    [QuasiSeparatedSpace C] (e : A ⟶ B) [IsIso e] [IsOpenImmersion e] (q : B ⟶ C)
    (O : quasiCoherentDerivedCategory C) (n : ℤ) :
    ((twistedInverseImage (e ≫ q)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).obj (O⟦n⟧)).obj ≅
      ((Scheme.Modules.restrictFunctor e).mapDerivedCategory.obj ((twistedInverseImage q
        (isQuasicoherent_homology_derivedPushforward_of_qcqs q)).obj O).obj)⟦n⟧ :=
  let aq := twistedInverseImage q (isQuasicoherent_homology_derivedPushforward_of_qcqs q)
  letI := (twistedInverseImageAdjunction q
    (isQuasicoherent_homology_derivedPushforward_of_qcqs q)).rightAdjointCommShift ℤ
  let ιQ := ObjectProperty.ι (DerivedCategoryB.derivedCategoryB (A := B.Modules)
    (SheafOfModules.isQuasicoherent B.ringCatSheaf))
  let R := (Scheme.Modules.restrictFunctor e).mapDerivedCategory
  let i₁ := (ObjectProperty.ι _).mapIso
    ((twistedInverseImageCompIso e q _ _
      (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).app (O⟦n⟧) ≪≫
      (twistedInverseImageIsoRestrictOfIsIso e).app (aq.obj (O⟦n⟧)))
  let i₂ : R.obj (aq.obj (O⟦n⟧)).obj ≅ (R.obj (aq.obj O).obj)⟦n⟧ :=
    R.mapIso (ιQ.mapIso ((aq.commShiftIso n).app O) ≪≫ (ιQ.commShiftIso n).app _) ≪≫
      (R.commShiftIso n).app _
  i₁ ≪≫ i₂

/-- Let `P → A = Γ(X, U)` be a polynomial presentation in `n` variables and `N` a complex over `P`.
The twisted inverse image along `U ⟶ Spec P` of the complex of sheaves of `N`, shifted by `n`, is
the complex of sheaves of `RHom_P(A, N)[n]`. -/
theorem nonempty_twistedInverseImage_chartImmersion_iso
    (N : @DerivedCategory (ModuleCat.{u} p.Poly) _ _ (HasDerivedCategory.standard _)) :
    letI : IsAffine U.toScheme := hU
    Nonempty (((twistedInverseImage (chartImmersion U hU p)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).obj
          (((derivedTilde (CommRingCat.of p.Poly)).obj
            ((DCAG.Injectives.grothendieckModelEquiv (ModuleCat.{u} p.Poly)).functor.obj N))⟦
            (p.variableCount : ℤ)⟧)).obj ≅
      (@Functor.mapDerivedCategory _ _ _ (HasDerivedCategory.standard _) _ _ _ _
        (tilde.functor Γ(X, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom) _ _ _).obj
          (((Dualizing.derivedHom.{u, 0, u} p.toRingHom).obj N)⟦(p.variableCount : ℤ)⟧)) := by
  let : IsAffine U.toScheme := hU
  let P := CommRingCat.of p.Poly
  let ψ : P ⟶ Γ(X, U) := CommRingCat.ofHom p.toRingHom
  let e := hU.isoSpec.hom
  let n : ℤ := p.variableCount
  let aψ := twistedInverseImage (Spec.map ψ)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs (Spec.map ψ))
  let N' := (DCAG.Injectives.grothendieckModelEquiv (ModuleCat.{u} p.Poly)).functor.obj N
  obtain ⟨e₁⟩ := nonempty_twistedInverseImage_specMap_derivedTilde_iso ψ N'
  let O := (derivedTilde P).obj N'
  let Rs := (Scheme.Modules.restrictFunctor e).mapDerivedCategory
  let T := (tilde.functor Γ(X, U)).mapDerivedCategory
  let i₁ := twistedInverseImageCompObjShiftIso e (Spec.map ψ) O n
  let i₃ : Rs.obj (aψ.obj O).obj ≅ (T ⋙ Rs).obj _ :=
    Rs.mapIso ((ObjectProperty.ι _).mapIso e₁)
  let F := tilde.functor Γ(X, U) ⋙ Scheme.Modules.restrictFunctor e
  let i₄ : (T ⋙ Rs).obj ((Dualizing.AnyModel.derivedHom.{u, u, u, u, u} ψ.hom).obj N') ≅
      F.mapDerivedCategory.obj
        ((@Dualizing.AnyModel.derivedHom.{u, u, u, u + 1, u + 1} P Γ(X, U) _ _
          (HasDerivedCategory.standard _) (HasDerivedCategory.standard _) ψ.hom).obj N) :=
    ((DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso _ _).app _).symm ≪≫
      F.mapDerivedCategory.mapIso (derivedHomStandardIsoLocallySmall ψ.hom _)
  let Z₀ := (Dualizing.derivedHom.{u, 0, u} p.toRingHom).obj N
  let i₆ := (DCAG.Injectives.mapDerivedCategoryObjIso (ModuleCat.{u} Γ(X, U)) F Z₀).symm
  let i₇ := ((@Functor.mapDerivedCategory _ _ _ (HasDerivedCategory.standard _) _ _ _ _ F _ _ _
    ).commShiftIso n).app Z₀
  exact ⟨i₁ ≪≫ (shiftFunctor _ n).mapIso (i₃ ≪≫ i₄ ≪≫ i₆) ≪≫ i₇.symm⟩

end AffineChart

/-! ### The chart immersion lies over the restriction of `f` -/

/-- The composite `U ⟶ Spec P ⟶ Spec Γ(Y, V) ≅ V` is the restriction of `f`. -/
theorem chartImmersion_comp_specMap_C_comp_isoSpec_inv {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V)
    (hUV : U ≤ f ⁻¹ᵁ V) (p : Dualizing.PolynomialPresentation (f.appLE V U hUV).hom) :
    chartImmersion U hU p ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ hV.isoSpec.inv =
      f.resLE V U hUV := by
  rw [← cancel_mono V.ι, Scheme.Hom.resLE_comp_ι]
  simp only [Category.assoc, IsAffineOpen.isoSpec_inv_ι]
  rw [← Spec.map_comp_assoc]
  have hcomp : CommRingCat.ofHom (MvPolynomial.C : Γ(Y, V) →+* p.Poly) ≫
      CommRingCat.ofHom p.toRingHom = f.appLE V U hUV := by
    ext1; exact p.commutes
  rw [hcomp, IsAffineOpen.SpecMap_appLE_fromSpec f hV hU hUV, ← Category.assoc,
    IsAffineOpen.isoSpec_hom_fromSpec]

/-! ### Complexes of sheaves of complexes of modules -/

section TildeTransport

/-- If `ω` over `Γ(X, U)` gives `K` on `U`, it does so at the locally small derived category. -/
theorem nonempty_restrict_iso_of_isTildeModelOn {X : Scheme.{u}} [IsLocallyNoetherian X]
    {K : DerivedCategory X.Modules} {U : X.Opens} {hU : IsAffineOpen U}
    {ω : @DerivedCategory (ModuleCat.{u} Γ(X, U)) _ _ (HasDerivedCategory.standard _)}
    (h : IsTildeModelOnAnyModel K U hU ω) :
    Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K ≅
      (@Functor.mapDerivedCategory _ _ _ (HasDerivedCategory.standard _) _ _ _ _
        (tilde.functor Γ(X, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom) _ _ _).obj ω) :=
  let ⟨e⟩ := h
  ⟨((DCAG.Injectives.mapDerivedCategoryTargetModelIso U.toScheme.Modules
      (Scheme.Modules.restrictFunctor U.ι)).app K).symm ≪≫
    (DCAG.Injectives.grothendieckModelEquiv U.toScheme.Modules).functor.mapIso e ≪≫
    (DCAG.Injectives.mapDerivedCategoryTargetModelIso U.toScheme.Modules
      (hd₁ := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U)))
      (tilde.functor Γ(X, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom)).app ω⟩

/-- If `K` on `Z ≅ Spec R` is given by `ω` over `R`, its restriction along `Spec R ≅ Z` is the
complex of sheaves of `ω`. -/
def restrictedDerivedRestrictInvIsoDerivedTilde {Z : Scheme.{u}} {R : CommRingCat.{u}}
    (eZ : Z ≅ Spec R) (K : quasiCoherentDerivedCategory Z)
    (ω : @DerivedCategory (ModuleCat.{u} R) _ _ (HasDerivedCategory.standard _))
    (e : K.obj ≅ (@Functor.mapDerivedCategory _ _ _ (HasDerivedCategory.standard _) _ _ _ _
      (tilde.functor R ⋙ Scheme.Modules.restrictFunctor eZ.hom) _ _ _).obj ω) :
    (OpenImmersion.restrictedDerivedRestrict eZ.inv).obj K ≅
      (derivedTilde R).obj ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj ω) :=
  let T := (derivedTilde R).obj ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj ω)
  let e' : K ≅ (OpenImmersion.restrictedDerivedRestrict eZ.hom).obj T :=
    ObjectProperty.isoMk _ (e ≪≫
      DCAG.Injectives.mapDerivedCategoryObjIso (ModuleCat.{u} R)
        (tilde.functor R ⋙ Scheme.Modules.restrictFunctor eZ.hom) ω ≪≫
      (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso _ _).app _)
  (restrictedDerivedRestrictIsoQuasiCoherentDerivedPullback eZ.inv).app K ≪≫
    (quasiCoherentDerivedPullback' eZ.inv).mapIso (e' ≪≫
      (restrictedDerivedRestrictIsoQuasiCoherentDerivedPullback eZ.hom).app T) ≪≫
    (quasiCoherentDerivedPullbackCompIso eZ.inv eZ.hom).app T ≪≫
    (quasiCoherentDerivedPullbackCongr eZ.inv_hom_id).app T ≪≫
    (quasiCoherentDerivedPullbackIdIso _ _).app T

/-- For a polynomial presentation `P → A` of an `R`-algebra, the derived pullback to `Spec P` of
the complex of sheaves of `ω` over `R` is that of `ω ⊗_R P` ([Stacks, Tag 08DW]). -/
def quasiCoherentDerivedPullbackSpecMapDerivedTildeIso {R : CommRingCat.{u}} {A : Type u}
    [CommRing A] {φ : R →+* A} (p : Dualizing.PolynomialPresentation φ)
    (ω : @DerivedCategory (ModuleCat.{u} R) _ _ (HasDerivedCategory.standard _)) :
    (quasiCoherentDerivedPullback' (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : R →+* p.Poly)))).obj
          ((derivedTilde R).obj ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj ω)) ≅
      (derivedTilde (CommRingCat.of p.Poly)).obj
        ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj
          (p.derivedExtension.{u, u}.obj ω)) :=
  letI : Limits.PreservesFiniteLimits
      (ModuleCat.extendScalars.{u, u, u} (MvPolynomial.C : R →+* p.Poly)) :=
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat'.{u, u} _ p.flat_C
  ObjectProperty.isoMk _
    ((affinePullbackComparison R (CommRingCat.of p.Poly)
        (CommRingCat.ofHom MvPolynomial.C)).app _ ≪≫
      (tilde.functor (CommRingCat.of p.Poly)).mapDerivedCategory.mapIso
        ((Dualizing.totalDerivedExtensionScalarsIsoExtendScalarsOfModels _).app _ ≪≫
          (DCAG.Injectives.mapDerivedCategoryObjIso (ModuleCat.{u} R)
            (ModuleCat.extendScalars.{u, u, u} (MvPolynomial.C : R →+* p.Poly)) ω).symm ≪≫
          ((DCAG.Injectives.mapDerivedCategoryTargetModelIso (ModuleCat.{u} p.Poly)
            (hd₁ := HasDerivedCategory.standard (ModuleCat.{u} R))
            (ModuleCat.extendScalars.{u, u, u} (MvPolynomial.C : R →+* p.Poly))).app ω).symm))

end TildeTransport

end DCAG.Duality

namespace DCAG.Duality.ChartCompactification

open AlgebraicGeometry _root_.DCAG.Duality.ProjectiveSpace
  _root_.AlgebraicGeometry.ProjectiveSpace DCAG.AlgebraicGeometry.ProjPolyChart

attribute [local instance] MvPolynomial.gradedAlgebra

variable {S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S] {X Y : FTS S} (f : X ⟶ Y)
  {U : X.left.Opens} (hU : IsAffineOpen U) {V : Y.left.Opens} (hV : IsAffineOpen V)
  (hUV : U ≤ f.left ⁻¹ᵁ V) (p : Dualizing.PolynomialPresentation (f.left.appLE V U hUV).hom)

/-- The projection `Pⁿ_V ⟶ V`. -/
abbrev π :
    AlgebraicGeometry.Proj (polyGrading Γ(Y.left, V) p.variableCount) ⟶
      (FTS.ofAffineOpen Y V hV).left :=
  projToSpecCoeff Γ(Y.left, V) p.variableCount ≫ hV.isoSpec.inv

/-- The projection `π f hV hUV p : Pⁿ_V ⟶ V` is a proper morphism. -/
instance : IsProper (π f hV hUV p) :=
  MorphismProperty.comp_mem @IsProper _ _
    (DCAG.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff Γ(Y.left, V) p.variableCount)
    (inferInstance : IsProper hV.isoSpec.inv)

/-- The closed immersion `U ⟶ D₊(T₀) = 𝔸ⁿ_V` of the presentation `p`. -/
abbrev ι : (FTS.ofAffineOpen X U hU).left ⟶ (chartOpen Γ(Y.left, V) p.variableCount).toScheme :=
  (hU.isoSpec.hom : U.toScheme ⟶ Spec Γ(X.left, U)) ≫
    Spec.map (CommRingCat.ofHom p.toRingHom) ≫
      (chartIsoAffineSpace Γ(Y.left, V) p.variableCount).inv

/-- The morphism `ι f hU hUV p : U ⟶ D₊(T₀)` is a closed immersion of schemes. -/
instance : IsClosedImmersion (ι f hU hUV p) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom p.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ p.surjective
  have h₂ : IsClosedImmersion (Spec.map (CommRingCat.ofHom p.toRingHom) ≫
      (chartIsoAffineSpace Γ(Y.left, V) p.variableCount).inv) :=
    IsClosedImmersion.comp _ _
  exact @IsClosedImmersion.comp _ _ _ hU.isoSpec.hom _ inferInstance h₂

omit [CompactSpace S] in
/-- The composite `U ⟶ D₊(T₀) ⟶ Pⁿ_V ⟶ V` is the morphism `U ⟶ V` induced by `f`. -/
theorem ι_comp : ι f hU hUV p ≫ chartι Γ(Y.left, V) p.variableCount ≫ π f hV hUV p =
    (FTS.homOfAffineOpens f hU hV hUV).left := by
  change (chartImmersion U hU p ≫ (chartIsoAffineSpace Γ(Y.left, V) p.variableCount).inv) ≫
      chartι Γ(Y.left, V) p.variableCount ≫ projToSpecCoeff Γ(Y.left, V) p.variableCount ≫
        hV.isoSpec.inv = f.left.resLE V U hUV
  rw [Category.assoc, ← Category.assoc (chartι _ _), ← chartIsoAffineSpace_hom_comp,
    Category.assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact chartImmersion_comp_specMap_C_comp_isoSpec_inv f.left hU hV hUV p

/-- The compactification of `U ⟶ V` by the closure of `U` in `Pⁿ_V`. -/
abbrev compactification :
    CompactificationOf (Over.mk (FTS.homOfAffineOpens f hU hV hUV).left) :=
  CompactificationOf.ofClosedInOpen (FTS.homOfAffineOpens f hU hV hUV) (π f hV hUV p)
    (chartι Γ(Y.left, V) p.variableCount) (ι f hU hUV p) (ι_comp f hU hV hUV p)

/-- The chart `D₊(T₀)` of `Pⁿ_V` is affine. -/
instance (R : CommRingCat.{u}) (n : ℕ) : IsAffine (chartOpen R n).toScheme :=
  IsAffine.of_isIso (chartIsoAffineSpace R n).hom

/-- The restriction of the structure sheaf along an open immersion is the structure sheaf. -/
def restrictDerivedStructureSheafIso {Z W : Scheme.{u}} (e : Z ⟶ W) [IsOpenImmersion e] :
    (OpenImmersion.restrictedDerivedRestrict e).obj (DerivedPushforward.derivedStructureSheaf W) ≅
      DerivedPushforward.derivedStructureSheaf Z :=
  (restrictedDerivedRestrictIsoQuasiCoherentDerivedPullback e).app _ ≪≫
    ObjectProperty.isoMk _ (derivedPullbackStructureSheafIso e)

/-- The restriction along an open immersion of a shift of the structure sheaf is this shift of the
structure sheaf. -/
def restrictDerivedStructureSheafShiftIso {Z W : Scheme.{u}} (e : Z ⟶ W) [IsOpenImmersion e]
    (n : ℤ) :
    ((OpenImmersion.restrictedDerivedRestrict e).obj
      ((DerivedPushforward.derivedStructureSheaf W)⟦n⟧)).obj ≅
        ((DerivedPushforward.derivedStructureSheaf Z)⟦n⟧).obj :=
  (OpenImmersion.derivedRestrict e).mapIso
      (((ObjectProperty.ι _).commShiftIso n).app (DerivedPushforward.derivedStructureSheaf W)) ≪≫
    ((OpenImmersion.derivedRestrict e).commShiftIso n).app
      (DerivedPushforward.derivedStructureSheaf W).obj ≪≫
    (shiftFunctor _ n).mapIso ((ObjectProperty.ι _).mapIso (restrictDerivedStructureSheafIso e)) ≪≫
    (((ObjectProperty.ι _).commShiftIso n).app (DerivedPushforward.derivedStructureSheaf Z)).symm

/-- The complex of sheaves on `U` of `φ^! ω`, for `φ : Γ(Y, V) → Γ(X, U)` with the polynomial
presentation `p`. -/
abbrev tildeModel
    (ω : @DerivedCategory (ModuleCat.{u} Γ(Y.left, V)) _ _ (HasDerivedCategory.standard _)) :
    DerivedCategory U.toScheme.Modules :=
  (@Functor.mapDerivedCategory _ _ _ (HasDerivedCategory.standard _) _ _ _ _
    (tilde.functor Γ(X.left, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom) _ _ _).obj
      (p.upperShriekFunctor.{u, u}.obj ω)

/-- On `D₊(T₀) ≅ 𝔸ⁿ_R` in `Pⁿ_R`, the twisted inverse image of the structure sheaf of `Spec R` is
its pullback, shifted by `n`. -/
theorem nonempty_chart_twistedInverseImage_derivedTilde_unit_iso (R : CommRingCat.{u}) (n : ℕ) :
    Nonempty ((OpenImmersion.restrictedDerivedRestrict (chartIsoAffineSpace R n).inv).obj
      ((quasiCoherentDerivedPullback' (chartι R n)).obj
        ((twistedInverseImage (projToSpecCoeff R n)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).obj
            ((derivedTilde R).obj ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj
              ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
                (ModuleCat.of R R)))))) ≅
      ((quasiCoherentDerivedPullback' (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)))).obj
          ((derivedTilde R).obj ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj
            ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
              (ModuleCat.of R R)))))⟦(n : ℤ)⟧) := by
  let eA := chartIsoAffineSpace R n
  let t : (derivedTilde R).obj ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))) ≅
        DerivedPushforward.derivedStructureSheaf (Spec R) :=
    (derivedStructureSheafIsoDerivedTilde R).symm
  let C := Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R))
  exact ⟨(OpenImmersion.restrictedDerivedRestrict eA.inv).mapIso
      ((quasiCoherentDerivedPullback' (chartι R n)).mapIso
        ((twistedInverseImage (projToSpecCoeff R n)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).mapIso t) ≪≫
        chartPullbackTwistedInverseImageIso R n
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _)) ≪≫
    ObjectProperty.isoMk _ (restrictDerivedStructureSheafShiftIso eA.inv n) ≪≫
    (shiftFunctor _ (n : ℤ)).mapIso ((ObjectProperty.isoMk _
      (derivedPullbackStructureSheafIso C).symm :
        DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of (MvPolynomial (Fin n) R))) ≅
          (quasiCoherentDerivedPullback' C).obj
            (DerivedPushforward.derivedStructureSheaf (Spec R))) ≪≫
        (quasiCoherentDerivedPullback' C).mapIso t.symm)⟩

/-- If `ω` over `Γ(Y, V)` gives `K` on `V`, the twisted inverse image of `K` on `Pⁿ_V` is that of
the complex of sheaves of `ω` on `Spec Γ(Y, V)`. -/
private def twistedInverseImageProjIso
    (K : quasiCoherentDerivedCategory (FTS.ofAffineOpen Y V hV).left)
    (ω : @DerivedCategory (ModuleCat.{u} Γ(Y.left, V)) _ _ (HasDerivedCategory.standard _))
    (e : K.obj ≅ (@Functor.mapDerivedCategory _ _ _ (HasDerivedCategory.standard _)
      _ _ _ _ (tilde.functor Γ(Y.left, V) ⋙ Scheme.Modules.restrictFunctor hV.isoSpec.hom)
        _ _ _).obj ω) :
    (twistedInverseImage (π f hV hUV p)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).obj K ≅
      (twistedInverseImage (projToSpecCoeff Γ(Y.left, V) p.variableCount)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).obj
        ((derivedTilde Γ(Y.left, V)).obj
          ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj ω)) :=
  letI : IsAffine V.toScheme := hV
  let q := projToSpecCoeff Γ(Y.left, V) p.variableCount
  (twistedInverseImageCompIso q hV.isoSpec.inv
    (isQuasicoherent_homology_derivedPushforward_of_qcqs q)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs hV.isoSpec.inv)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).app K ≪≫
    (twistedInverseImage q (isQuasicoherent_homology_derivedPushforward_of_qcqs q)).mapIso
      ((twistedInverseImageIsoRestrictOfIsIso hV.isoSpec.inv).app K ≪≫
        restrictedDerivedRestrictInvIsoDerivedTilde hV.isoSpec K ω e)

/-- The twisted inverse image along the closed immersion `U ⟶ D₊(T₀)` is that along
`𝔸ⁿ ≅ D₊(T₀)` followed by that along `U ⟶ 𝔸ⁿ`. -/
private def twistedInverseImageιIso
    (Z : quasiCoherentDerivedCategory (chartOpen Γ(Y.left, V) p.variableCount).toScheme) :
    letI : IsAffine U.toScheme := hU
    (twistedInverseImage (ι f hU hUV p)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs (ι f hU hUV p))).obj Z ≅
      (twistedInverseImage (chartImmersion U hU p)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).obj
        ((twistedInverseImage (chartIsoAffineSpace Γ(Y.left, V) p.variableCount).inv
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).obj Z) :=
  letI : IsAffine U.toScheme := hU
  let c := chartImmersion U hU p
  let e := (chartIsoAffineSpace Γ(Y.left, V) p.variableCount).inv
  (twistedInverseImageCongr (Category.assoc _ _ _).symm
      (isQuasicoherent_homology_derivedPushforward_of_qcqs _)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (c ≫ e))).app Z ≪≫
    (twistedInverseImageCompIso c e
      (isQuasicoherent_homology_derivedPushforward_of_qcqs c)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs e)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (c ≫ e))).app Z

/-- Let `ω` over `Γ(Y, V)` give `K` on `V`.  Then `g^! K`, for `g : U ⟶ V` and the closure of `U` in
`Pⁿ_V`, is the complex of sheaves of `φ^! ω`, if the restriction map of the twisted inverse image
([Stacks, Tag 0A9L]) for the closure is an isomorphism and `h0A9U` computes the twisted inverse
image to `D₊(T₀)`. -/
theorem nonempty_upperShriek_compactification_iso
    (K : quasiCoherentDerivedCategory (FTS.ofAffineOpen Y V hV).left)
    (ω : @DerivedCategory (ModuleCat.{u} Γ(Y.left, V)) _ _ (HasDerivedCategory.standard _))
    (hK : Nonempty (K.obj ≅ (@Functor.mapDerivedCategory _ _ _ (HasDerivedCategory.standard _)
      _ _ _ _ (tilde.functor Γ(Y.left, V) ⋙ Scheme.Modules.restrictFunctor hV.isoSpec.hom)
        _ _ _).obj ω))
    (h0A9U : Nonempty ((OpenImmersion.restrictedDerivedRestrict
        (chartIsoAffineSpace Γ(Y.left, V) p.variableCount).inv).obj
      ((quasiCoherentDerivedPullback' (chartι Γ(Y.left, V) p.variableCount)).obj
        ((twistedInverseImage (projToSpecCoeff Γ(Y.left, V) p.variableCount)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).obj
            ((derivedTilde Γ(Y.left, V)).obj
              ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj ω)))) ≅
      ((quasiCoherentDerivedPullback' (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : Γ(Y.left, V) →+* p.Poly)))).obj
          ((derivedTilde Γ(Y.left, V)).obj
            ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj
              ω)))⟦(p.variableCount : ℤ)⟧))
    [IsIso ((closedInOpenRestrictionMap (chartι Γ(Y.left, V) p.variableCount)
      (ι f hU hUV p)).app ((twistedInverseImage (π f hV hUV p)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).obj K))] :
    Nonempty (((schemeShriek (FTS.homOfAffineOpens f hU hV hUV)
        (compactification f hU hV hUV p)).obj K).obj ≅ tildeModel f hU hUV p ω) := by
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  have : CompactSpace U.toScheme := inferInstance
  have : QuasiSeparatedSpace U.toScheme := inferInstance
  let R := Γ(Y.left, V)
  let n := p.variableCount
  let a := chartι R n
  let eV := hV.isoSpec
  let eA := chartIsoAffineSpace R n
  let c : U.toScheme ⟶ Spec (CommRingCat.of p.Poly) := chartImmersion U hU p
  let proj := projToSpecCoeff R n
  let aproj := twistedInverseImage proj (isQuasicoherent_homology_derivedPushforward_of_qcqs proj)
  let ac := twistedInverseImage c (isQuasicoherent_homology_derivedPushforward_of_qcqs c)
  let aι := twistedInverseImage (ι f hU hUV p)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs (ι f hU hUV p))
  let M := (derivedTilde R).obj ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj ω)
  obtain ⟨eK⟩ := hK
  obtain ⟨e₃⟩ := h0A9U
  let e₁ := upperShriekOfClosedInOpenObjIsoOfIsIso (FTS.homOfAffineOpens f hU hV hUV)
    (π f hV hUV p) a (ι f hU hUV p) (ι_comp f hU hV hUV p) K
  let e₂ := twistedInverseImageProjIso f hV hUV p K ω eK
  let Z := (quasiCoherentDerivedPullback' a).obj (aproj.obj M)
  let e₄ := twistedInverseImageιIso f hU hUV p Z
  let e₆ := (twistedInverseImageIsoRestrictOfIsIso eA.inv).app Z ≪≫ e₃ ≪≫
    (shiftFunctor _ (n : ℤ)).mapIso (quasiCoherentDerivedPullbackSpecMapDerivedTildeIso p ω)
  obtain ⟨e₇⟩ := nonempty_twistedInverseImage_chartImmersion_iso U hU p
    (p.derivedExtension.{u, u}.obj ω)
  exact ⟨(ObjectProperty.ι _).mapIso (e₁ ≪≫
    aι.mapIso ((quasiCoherentDerivedPullback' a).mapIso e₂) ≪≫ e₄ ≪≫
      ac.mapIso e₆) ≪≫ e₇⟩

/-- Let `ω` over `Γ(Y, V)` give `E` on `V`.  Then `φ^! ω` gives `f^! E` on `U`, for every
compactification of `f`, if the four restriction maps `(j')^* ∘ a ⟶ a' ∘ j^*` that occur
([Stacks, Tag 0A9L]) are isomorphisms and `h0A9U` computes the twisted inverse image to `D₊(T₀)`.
-/
theorem nonempty_restrict_upperShriek_iso_tildeModel [AlgebraicGeometry.IsNoetherian S]
    (j : CompactificationOf (Over.mk f.left)) (E : quasiCoherentDerivedCategory Y.left)
    (ω : @DerivedCategory (ModuleCat.{u} Γ(Y.left, V)) _ _ (HasDerivedCategory.standard _))
    (hE : IsTildeModelOnAnyModel E.obj V hV ω)
    (h0A9U : Nonempty ((OpenImmersion.restrictedDerivedRestrict
        (chartIsoAffineSpace Γ(Y.left, V) p.variableCount).inv).obj
      ((quasiCoherentDerivedPullback' (chartι Γ(Y.left, V) p.variableCount)).obj
        ((twistedInverseImage (projToSpecCoeff Γ(Y.left, V) p.variableCount)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).obj
            ((derivedTilde Γ(Y.left, V)).obj
              ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj ω)))) ≅
      ((quasiCoherentDerivedPullback' (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : Γ(Y.left, V) →+* p.Poly)))).obj
          ((derivedTilde Γ(Y.left, V)).obj
            ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj
              ω)))⟦(p.variableCount : ℤ)⟧))
    (h₁ : letI : IsAffine V.toScheme := hV
      IsIso ((restrictOpenRestrictionMap (f := f) (i := FTS.ofAffineOpenι Y V hV) (c := j)).app E))
    (h₂ : letI : IsAffine V.toScheme := hV
      letI : IsAffine U.toScheme := hU
      IsIso ((DominatingCompactification.restrictionMapFst (FTS.homOfAffineOpens f hU hV hUV)
        (j.restrictOpenPullback f _ _ _ (FTS.ofAffineOpenι_comp f hU hV hUV))
        (compactification f hU hV hUV p)).app ((twistedInverseImage
          (j.restrictOpenPullback f _ _ _ (FTS.ofAffineOpenι_comp f hU hV hUV)).toBase
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).obj
            ((quasiCoherentDerivedPullback' (FTS.ofAffineOpenι Y V hV).left).obj E))))
    (h₃ : letI : IsAffine V.toScheme := hV
      letI : IsAffine U.toScheme := hU
      IsIso ((DominatingCompactification.restrictionMapSnd (FTS.homOfAffineOpens f hU hV hUV)
        (j.restrictOpenPullback f _ _ _ (FTS.ofAffineOpenι_comp f hU hV hUV))
        (compactification f hU hV hUV p)).app ((twistedInverseImage
          (compactification f hU hV hUV p).toBase
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).obj
            ((quasiCoherentDerivedPullback' (FTS.ofAffineOpenι Y V hV).left).obj E))))
    (h₄ : letI : IsAffine V.toScheme := hV
      letI : IsAffine U.toScheme := hU
      IsIso ((closedInOpenRestrictionMap (chartι Γ(Y.left, V) p.variableCount)
        (ι f hU hUV p)).app ((twistedInverseImage (π f hV hUV p)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).obj
            ((quasiCoherentDerivedPullback' (FTS.ofAffineOpenι Y V hV).left).obj E)))) :
    Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj
        ((schemeShriek f j).obj E).obj ≅ tildeModel f hU hUV p ω) := by
  let : IsAffine V.toScheme := hV
  let : IsAffine U.toScheme := hU
  let g := FTS.homOfAffineOpens f hU hV hUV
  let w := FTS.ofAffineOpenι_comp f hU hV hUV
  let c₁ := j.restrictOpenPullback f g _ _ w
  let c₀ := compactification f hU hV hUV p
  let K := (quasiCoherentDerivedPullback' (FTS.ofAffineOpenι Y V hV).left).obj E
  have := h₁
  have := h₂
  have := h₃
  have := h₄
  have : IsLocallyNoetherian Y.left := inferInstance
  obtain ⟨eE⟩ := nonempty_restrict_iso_of_isTildeModelOn hE
  let i₀ : (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj
      ((schemeShriek f j).obj E).obj ≅
        ((quasiCoherentDerivedPullback' U.ι).obj ((schemeShriek f j).obj E)).obj :=
    (derivedRestrictIsoDerivedPullback U.ι).app _
  let i₁ := upperShriekRestrictOpenObjIsoOfIsIso f g (FTS.ofAffineOpenι X U hU)
    (FTS.ofAffineOpenι Y V hV) w j E
  let i₂ := DominatingCompactification.upperShriekObjIsoOfIsIso g c₁ c₀ K
  obtain ⟨i₄⟩ := nonempty_upperShriek_compactification_iso f hU hV hUV p K ω
    ⟨((derivedRestrictIsoDerivedPullback V.ι).app E.obj).symm ≪≫ eE⟩ h0A9U
  exact ⟨i₀ ≪≫ (ObjectProperty.ι _).mapIso (i₁ ≪≫ i₂) ≪≫ i₄⟩

/-- Let `ω` over `Γ(Y, V)` give the bounded below complex `E` on `V`.  Then `φ^! ω` gives `f^! E`
on `U`, for every compactification of `f`, if `h0A9U` computes the twisted inverse image to
`D₊(T₀)`. -/
private theorem nonempty_restrict_upperShriek_iso_tildeModel_of_isBoundedBelow
    (hS : AlgebraicGeometry.IsNoetherian S)
    (j : CompactificationOf (Over.mk f.left)) (E : quasiCoherentDerivedCategory Y.left)
    (hE : DerivedCategoryB.IsBoundedBelow E.obj)
    (ω : @DerivedCategory (ModuleCat.{u} Γ(Y.left, V)) _ _ (HasDerivedCategory.standard _))
    (hω : IsTildeModelOnAnyModel E.obj V hV ω)
    (h0A9U : Nonempty ((OpenImmersion.restrictedDerivedRestrict
        (chartIsoAffineSpace Γ(Y.left, V) p.variableCount).inv).obj
      ((quasiCoherentDerivedPullback' (chartι Γ(Y.left, V) p.variableCount)).obj
        ((twistedInverseImage (projToSpecCoeff Γ(Y.left, V) p.variableCount)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).obj
            ((derivedTilde Γ(Y.left, V)).obj
              ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj ω)))) ≅
      ((quasiCoherentDerivedPullback' (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : Γ(Y.left, V) →+* p.Poly)))).obj
          ((derivedTilde Γ(Y.left, V)).obj
            ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj
              ω)))⟦(p.variableCount : ℤ)⟧)) :
    Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj
        ((schemeShriek f j).obj E).obj ≅ tildeModel f hU hUV p ω) := by
  have := hS
  have : IsAffine V.toScheme := hV
  have : IsAffine U.toScheme := hU
  have : AlgebraicGeometry.IsNoetherian Y.left := ⟨⟩
  have : AlgebraicGeometry.IsNoetherian V.toScheme := isNoetherian_of_isOpenImmersion V.ι
  have : AlgebraicGeometry.IsNoetherian (FTS.ofAffineOpen Y V hV).left :=
    inferInstanceAs (AlgebraicGeometry.IsNoetherian V.toScheme)
  have : IsNoetherianRing Γ(Y.left, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have hEV := isBoundedBelow_quasiCoherentDerivedPullback_obj (FTS.ofAffineOpenι Y V hV).left E hE
  let g := FTS.homOfAffineOpens f hU hV hUV
  let c₁ := j.restrictOpenPullback f g _ _ (FTS.ofAffineOpenι_comp f hU hV hUV)
  let c₀ := compactification f hU hV hUV p
  have : AlgebraicGeometry.IsNoetherian c₁.space := isNoetherian_of_isProper c₁.toBase
  have : AlgebraicGeometry.IsNoetherian c₀.space := isNoetherian_of_isProper c₀.toBase
  have := isNoetherian_of_isProper (π f hV hUV p)
  exact nonempty_restrict_upperShriek_iso_tildeModel f hU hV hUV p j E ω hω h0A9U
    (isIso_twistedInverseImageRestrictionMap_app_of_isProper _ _ _ _
      (IsPullback.of_hasPullback _ _) _ hE)
    (isIso_twistedInverseImageRestrictionMap_app_of_isProper _ _ _ _
      (DominatingCompactification.isPullback_fst g c₁ c₀) _
      (isBoundedBelow_twistedInverseImage_obj _ _ hEV))
    (isIso_twistedInverseImageRestrictionMap_app_of_isProper _ _ _ _
      (DominatingCompactification.isPullback_snd g c₁ c₀) _
      (isBoundedBelow_twistedInverseImage_obj _ _ hEV))
    (isIso_twistedInverseImageRestrictionMap_app_of_isProper _ _ _ _
      (CompactificationOf.isPullback_closedInOpen _ _) _
      (isBoundedBelow_twistedInverseImage_obj _ _ hEV))

end DCAG.Duality.ChartCompactification

namespace DCAG.Duality

open ChartCompactification

/-- Let `S` be Noetherian and `f : X ⟶ Y` a morphism of `FTS S`.  For affine opens `U ⊆ f⁻¹(V)` and
a polynomial presentation `P → Γ(X, U)` of `φ : Γ(Y, V) → Γ(X, U)` in `n` variables, `φ^! Γ(Y, V) =
RHom_P(Γ(X, U), P)[n]` gives `f^! 𝒪_Y` on `U`. -/
theorem upperShriekStructureSheafCharts {S : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S]
    {X Y : FTS S} (f : X ⟶ Y) (j : CompactificationOf (Over.mk f.left)) :
    UpperShriekStructureSheafCharts f j := by
  intro V hV U hU hUV p
  exact nonempty_restrict_upperShriek_iso_tildeModel_of_isBoundedBelow f hU hV hUV p inferInstance j
    (DerivedPushforward.derivedStructureSheaf Y.left)
    (DCAG.Duality.KoszulRegular.isBoundedBelow_singleFunctor_obj _) (structureModel (Y := Y) V)
    (isTildeModelOnAnyModel_unit V hV)
    (nonempty_chart_twistedInverseImage_derivedTilde_unit_iso Γ(Y.left, V) p.variableCount)

open ChartCompactification _root_.DCAG.Duality.ProjectiveSpace
  _root_.AlgebraicGeometry.ProjectiveSpace DCAG.AlgebraicGeometry.ProjPolyChart

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **Stacks Project, Tag 0BV2, second assertion.** Let `S` be Noetherian, `f : X ⟶ Y` a morphism of
`FTS S` and `E` in `D⁺_QCoh(𝒪_Y)`.  Let `U = Spec A` and `V = Spec R` be affine opens with
`U ⊆ f⁻¹(V)`, let `A = P/I` with `P = R[x_1, …, x_n]`, and let `ω` over `R` give `E` on `V`.  Then
`φ^! ω = RHom_P(A, ω ⊗ P)[n]` gives `f^! E` on `U`, for every compactification of `f`. -/
@[stacks 0BV2 "the second assertion"]
theorem upperShriekCharts
    {S : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S]
    {X Y : FTS S} (f : X ⟶ Y) (j : CompactificationOf (Over.mk f.left))
    (E : quasiCoherentDerivedCategory Y.left) (hE : DerivedCategoryB.IsBoundedBelow E.obj) :
    UpperShriekCharts f j E := by
  intro V hV U hU hUV p ω hω
  have : AlgebraicGeometry.IsNoetherian Y.left := ⟨⟩
  have : IsNoetherianRing Γ(Y.left, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  exact nonempty_restrict_upperShriek_iso_tildeModel_of_isBoundedBelow f hU hV hUV p inferInstance
    j E hE ω hω
    (nonempty_chart_twistedInverseImage_iso Γ(Y.left, V) p.variableCount _)

end DCAG.Duality
