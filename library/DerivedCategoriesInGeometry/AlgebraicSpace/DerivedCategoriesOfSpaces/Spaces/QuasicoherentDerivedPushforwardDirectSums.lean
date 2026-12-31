/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedPushforwardDirectSums.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactQuasiSeparatedOverAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedIsoLocal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.QcqsUnitCompact
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedPushforwardEtaleBaseChange
public import Preliminaries.Categories.EqToHomAbsorption
public import Preliminaries.DifferentialGradedAlgebra.Module.DegreeZeroShift
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorFullyFaithful
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift

/-!
# The derived direct image commutes with direct sums on `D_QCoh`

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces over a scheme
`S`. Then `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` commutes with direct sums.

## Main results

* `AlgebraicGeometry.Space.preservesCoproducts_quasicoherentDerivedPushforward`
* `AlgebraicGeometry.Space.preservesColimit_derivedModulePushforward`
* `AlgebraicGeometry.Space.preservesColimit_derivedModulePushforward_of_isAffineSpace`
* `AlgebraicGeometry.Space.isZero_of_forall_isAffineChart`: a module that vanishes on the affine
  étale charts is zero

## References

* [Stacks Project, Tag 08FB](https://stacks.math.columbia.edu/tag/08FB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-! ### Locality on the affine étale charts -/

/-- A module on an algebraic space is zero if its restriction to every affine étale chart is zero.
-/
theorem isZero_of_forall_isAffineChart (Y : AlgebraicSpaces B S hS)
    (M : Modules.{u, u} B S hS Y.1 Y.2)
    (h : ∀ A : SmallEtale B S hS Y.1, IsAffineChart B S hS Y.1 A →
      IsZero ((etaleModulePullback.{u, u} B S hS (chartToSpace B S hS Y A)
        (isEtale_chartToSpace B S hS Y A)).obj M)) :
    IsZero M := by
  let K := (HomologicalComplex.single (Modules.{u, u} B S hS Y.1 Y.2) (ComplexShape.up ℤ) 0).obj M
  have hK : K.ExactAt 0 := by
    refine exactAt_of_forall_isAffineChart B S hS Y.1 Y.2 K 0 fun A hA ↦ ?_
    let F := DCAG.Cohomology.SiteInverseLimits.sectionsFunctor
      (smallEtaleRingedSite B S hS Y.1 Y.2) A
    have hz : IsZero (F.obj M) := by
      have := (SheafOfModules.isZero_iff_forall_isZero_obj _ _).mp (h A hA)
        (idEtaleChart B S hS ((SmallEtale.toOver B S hS Y.1).obj A))
      exact Functor.map_isZero (forget₂ _ AddCommGrpCat) this
    refine HomologicalComplex.ExactAt.of_iso ?_
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app M).symm
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact hz.of_iso (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (F.obj M))
  rw [HomologicalComplex.exactAt_iff_isZero_homology] at hK
  exact hK.of_iso (HomologicalComplex.singleObjHomologySelfIso _ 0 M).symm

/-! ### An affine target -/

attribute [local instance] isGrothendieckAbelian_modules_ringUniverse
  DCAG.SmallDerivedCategory.hasColimitsOfShape_discrete_derivedCategory

/-- The map `cofanMap` is natural in the point of the cofan. -/
private theorem cofanMap_comp {D : Type*} [Category D] [Preadditive D] (K : D) {I : Type*}
    [DecidableEq I] {E : I → D} {T T' : D} (j : ∀ i, E i ⟶ T) (v : T ⟶ T')
    (x : DirectSum I fun i ↦ (K ⟶ E i)) :
    cofanMap K (fun i ↦ j i ≫ v) x = cofanMap K j x ≫ v := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i y => rw [cofanMap_of, cofanMap_of, Category.assoc]
  | add x y hx hy => rw [map_add, map_add, hx, hy, Preadditive.add_comp]

/-- For a fully faithful functor `F`, composition with `b` is bijective on the morphisms out of `Q`
if composition with `F(b)` is on those out of `F(Q)`. -/
private theorem bijective_comp_of_fullyFaithful {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} (hF : F.FullyFaithful) {Q K₁ K₂ : C} (b : K₁ ⟶ K₂)
    (h : Function.Bijective fun g : F.obj Q ⟶ F.obj K₁ ↦ g ≫ F.map b) :
    Function.Bijective fun g : Q ⟶ K₁ ↦ g ≫ b := by
  refine ⟨fun x y hxy ↦ hF.map_injective (h.1 ?_), fun z ↦ ?_⟩
  · simpa only [Functor.map_comp] using congrArg F.map hxy
  · obtain ⟨w, hw⟩ := h.2 (F.map z)
    exact ⟨hF.preimage w, hF.map_injective (by rw [F.map_comp, hF.map_preimage, ← hw])⟩

/-- Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces and `K` an
object of `D(𝒪_Y)` such that `K` and `Lf^*K` are compact with respect to quasi-coherent objects.
For objects `Eᵢ` of `D_QCoh(𝒪_X)`, composition with `⨁ Rf_* Eᵢ ⟶ Rf_*(⨁ Eᵢ)` is bijective on the
morphisms out of `K`. -/
private theorem bijective_comp_sigmaComparison (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom) {I : Type u}
    (E : I → DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (hE : ∀ i, QcohDerived B S hS X (E i))
    (K : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)) (hK : IsQcohCompact B S hS Y K)
    (hKX : IsQcohCompact B S hS X ((smallEtaleDerivedModulePullback B S hS f).obj K)) :
    Function.Bijective fun g : K ⟶ ∐ fun i ↦ (derivedModulePushforward B S hS f).obj (E i) ↦
      g ≫ sigmaComparison (derivedModulePushforward B S hS f) E := by
  classical
  let R := derivedModulePushforward B S hS f
  have h₁ : Function.Bijective (cofanMap K (Sigma.ι fun i ↦ R.obj (E i))) :=
    hK (fun i ↦ R.obj (E i)) (fun i ↦
      qcohDerived_derivedModulePushforward_obj B S hS f hfqc hfqs _ (hE i)) _
        (coproductIsCoproduct _)
  have := (smallEtaleDerivedModuleAdjunction B S hS f).right_adjoint_additive
  have h₂ : Function.Bijective (cofanMap K fun i ↦ R.map (Sigma.ι E i)) :=
    (bijective_cofanMap_map_iff_of_adjunction (smallEtaleDerivedModuleAdjunction B S hS f)
      K (Sigma.ι E)).2 (hKX E hE _ (coproductIsCoproduct _))
  have h₃ : ⇑(cofanMap K fun i ↦ R.map (Sigma.ι E i)) =
      (fun g ↦ g ≫ sigmaComparison R E) ∘ cofanMap K (Sigma.ι fun i ↦ R.obj (E i)) := by
    rw [show (fun i ↦ R.map (Sigma.ι E i)) =
      fun i ↦ Sigma.ι (fun i ↦ R.obj (E i)) i ≫ sigmaComparison R E from
        funext fun i ↦ (ι_comp_sigmaComparison R E i).symm]
    exact funext fun x ↦ cofanMap_comp _ _ _ x
  rw [h₃] at h₂
  exact (Function.Bijective.of_comp_iff _ h₁).1 h₂

/-- Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces with `Y`
affine. The derived pullback of a shift of `𝒪_Y` is compact with respect to quasi-coherent objects.
-/
private theorem isQcohCompact_pullback_of_iso_unitDerived_shift (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hY : IsAffineSpace B S hS Y.1) (K : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)) (a : ℤ)
    (e : K ≅ (unitDerived Y)⟦a⟧) :
    IsQcohCompact B S hS X ((smallEtaleDerivedModulePullback B S hS f).obj K) := by
  have hXqc := isQuasiCompactSpace_of_isQuasiCompact_of_isAffineSpace B S hS f.hom hY hfqc
  have hXqs := isAbsolutelyQuasiSeparated_of_isQuasiSeparated_of_isAffineSpace B S hS f.hom
    (CategoryTheory.ObjectProperty.FullSubcategory.property _) hY hfqs
  let L := smallEtaleDerivedModulePullback B S hS f
  let eL : L.obj K ≅ (unitDerived X)⟦a⟧ :=
    L.mapIso e ≪≫ (L.commShiftIso a).app _ ≪≫ (shiftFunctor _ a).mapIso
      (smallEtaleDerivedModulePullbackUnitIso (B := B) (S := S) (hS := hS) f)
  exact ((isQcohCompact_unitDerived X hXqc hXqs).shift a).of_iso eL.symm

/-- Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces with `Y`
affine. Then `Rf_* : D(𝒪_X) ⥤ D(𝒪_Y)` commutes with direct sums of objects of `D_QCoh(𝒪_X)`. -/
theorem preservesColimit_derivedModulePushforward_of_isAffineSpace (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hY : IsAffineSpace B S hS Y.1) {I : Type u}
    (E : I → DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : ∀ i, QcohDerived B S hS X (E i)) :
    PreservesColimit (Discrete.functor E) (derivedModulePushforward B S hS f) := by
  let R := derivedModulePushforward B S hS f
  let P := QcohDerived B S hS Y
  have := isClosedUnderColimitsOfShape_qcohDerived B S hS Y I
  have := isClosedUnderColimitsOfShape_qcohDerived B S hS X I
  have hRE : ∀ i, P (R.obj (E i)) := fun i ↦
    qcohDerived_derivedModulePushforward_obj B S hS f hfqc hfqs _ (hE i)
  have h1 : P (∐ fun i ↦ R.obj (E i)) :=
    P.prop_colimit (Discrete.functor fun i ↦ R.obj (E i)) fun j ↦ hRE j.as
  have h2 : P (R.obj (∐ E)) := qcohDerived_derivedModulePushforward_obj B S hS f hfqc hfqs _
    ((QcohDerived B S hS X).prop_colimit (Discrete.functor E) fun j ↦ hE j.as)
  let K₁ : P.FullSubcategory := ⟨_, h1⟩
  let K₂ : P.FullSubcategory := ⟨_, h2⟩
  let σ := sigmaComparison R E
  let b : K₁ ⟶ K₂ := ObjectProperty.homMk σ
  have hgen := (isCompactObject_and_isWeakTriangulatedGenerator_unitQuasicoherent
    (X := Y.1) (hX := Y.2) hY).2
  have hb : IsIso b := hgen.isIso_of_bijective_comp b fun Q hQ ↦ by
    obtain ⟨Q₀, a, eQ, hQ₀⟩ := hQ
    obtain rfl := (ObjectProperty.singleton_iff _ _).1 hQ₀
    let eQ' : Q.obj ≅ (unitDerived Y)⟦a⟧ := P.ι.mapIso eQ ≪≫ (P.ι.commShiftIso a).app _
    exact bijective_comp_of_fullyFaithful P.fullyFaithfulι b
      (bijective_comp_sigmaComparison B S hS f hfqc hfqs E hE Q.obj
        (((isQcohCompact_unitDerived_of_isAffineSpace Y hY).shift a).of_iso eQ'.symm)
        (isQcohCompact_pullback_of_iso_unitDerived_shift B S hS f hfqc hfqs hY Q.obj a eQ'))
  have : IsIso σ := inferInstanceAs (IsIso (P.ι.map b))
  exact PreservesCoproduct.of_iso_comparison R E

/-! ### An arbitrary target -/

/-- Let `G` preserve the coproduct of the `R(Eᵢ)` and `R ⋙ G` that of the `Eᵢ`.  Then `G` takes the
map `∐ R(Eᵢ) ⟶ R(∐ Eᵢ)` to an isomorphism. -/
private theorem isIso_map_sigmaComparison {C D A : Type*} [Category* C] [Category* D] [Category* A]
    (R : C ⥤ D) (G : D ⥤ A) {I : Type*} (E : I → C) [HasCoproduct E]
    [HasCoproduct fun i ↦ R.obj (E i)] [HasCoproduct fun i ↦ G.obj (R.obj (E i))]
    [PreservesColimit (Discrete.functor E) (R ⋙ G)]
    [PreservesColimit (Discrete.functor fun i ↦ R.obj (E i)) G] :
    IsIso (G.map (sigmaComparison R E)) := by
  have : HasCoproduct fun i ↦ (R ⋙ G).obj (E i) :=
    inferInstanceAs (HasCoproduct fun i ↦ G.obj (R.obj (E i)))
  have h : sigmaComparison (R ⋙ G) E =
      sigmaComparison G (fun i ↦ R.obj (E i)) ≫ G.map (sigmaComparison R E) := by
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    rw [ι_comp_sigmaComparison]
    change G.map (R.map (Sigma.ι E i)) = Sigma.ι (fun b ↦ G.obj (R.obj (E b))) i ≫ _
    rw [ι_comp_sigmaComparison_assoc, ← G.map_comp, ι_comp_sigmaComparison]
  have h₁ : IsIso (sigmaComparison (R ⋙ G) E) := inferInstance
  rw [h] at h₁
  exact IsIso.of_isIso_comp_left (sigmaComparison G fun i ↦ R.obj (E i)) _

/-- Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces.  Then
`Rf_* : D(𝒪_X) ⥤ D(𝒪_Y)` commutes with direct sums of objects of `D_QCoh(𝒪_X)`. -/
theorem preservesColimit_derivedModulePushforward (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom) {I : Type u}
    (E : I → DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : ∀ i, QcohDerived B S hS X (E i)) :
    PreservesColimit (Discrete.functor E) (derivedModulePushforward B S hS f) := by
  let R := derivedModulePushforward B S hS f
  suffices IsIso (sigmaComparison R E) from PreservesCoproduct.of_iso_comparison R E
  refine isIso_of_isIso_smallEtaleDerivedModulePullback_chartToSpace B S hS
    (SmallEtale.coversTop_affineCharts B S hS Y.1) _ fun ⟨A, hA⟩ ↦ ?_
  have hj := isEtale_chartToSpace B S hS Y A
  refine (NatIso.isIso_map_iff (smallEtaleDerivedModulePullbackIsoEtale B S hS _ hj) _).2 ?_
  have sq := isPullback_chartBaseChangeInclusion B S hS f A
  have hi : IsEtale B S hS (chartBaseChangeInclusion B S hS f A).hom :=
    isEtale_of_isPullback B S hS _ _ _ f sq.flip hj
  let Gj := (etaleModulePullback.{u, u} B S hS (chartToSpace B S hS Y A) hj).mapDerivedCategory
  let Gi := (etaleModulePullback.{u, u} B S hS (chartBaseChangeInclusion B S hS f A)
    hi).mapDerivedCategory
  let R' := derivedModulePushforward B S hS (chartBaseChangeProjection B S hS f A)
  have := (etaleDerivedModuleAdjunction B S hS _ hj).leftAdjoint_preservesColimits
  have := (etaleDerivedModuleAdjunction B S hS _ hi).leftAdjoint_preservesColimits
  have : PreservesColimit (Discrete.functor (Gi.obj ∘ E)) R' :=
    preservesColimit_derivedModulePushforward_of_isAffineSpace B S hS _
      (isQuasiCompact_chartBaseChangeProjection B S hS f A hfqc)
      (isQuasiSeparated_chartBaseChangeProjection B S hS f A hfqs)
      (isAffineSpace_chartSpace B S hS Y A hA) _
      fun i ↦ derivedQuasicoherent_etaleModulePullback B S hS _ hi (E i) (hE i)
  have : PreservesColimit (Discrete.functor E ⋙ Gi) R' :=
    preservesColimit_of_iso_diagram R' (Discrete.compNatIsoDiscrete E Gi).symm
  have : PreservesColimit (Discrete.functor E) (Gi ⋙ R') := comp_preservesColimit Gi R'
  have : PreservesColimit (Discrete.functor E) (R ⋙ Gj) := ⟨fun hc ↦
    ⟨IsColimit.mapCoconeEquiv (derivedPushforwardEtaleBaseChangeIso B S hS sq hj).symm
      (isColimitOfPreserves (Gi ⋙ R') hc)⟩⟩
  exact isIso_map_sigmaComparison R Gj E

/-- Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces.  Then
`Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` commutes with direct sums. -/
@[stacks 08FB]
theorem preservesCoproducts_quasicoherentDerivedPushforward (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom) (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (quasicoherentDerivedPushforward B S hS f hfqc hfqs) := by
  have := isClosedUnderColimitsOfShape_qcohDerived B S hS X I
  have := isClosedUnderColimitsOfShape_qcohDerived B S hS Y I
  refine ⟨fun {K} ↦ ?_⟩
  suffices ∀ E : I → QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2,
      PreservesColimit (Discrete.functor E)
        (quasicoherentDerivedPushforward B S hS f hfqc hfqs) from
    preservesColimit_of_iso_diagram _ Discrete.natIsoFunctor.symm
  intro E
  let ιX := (QcohDerived B S hS X).ι
  let ιY := (QcohDerived B S hS Y).ι
  have : PreservesColimit (Discrete.functor (ιX.obj ∘ E)) (derivedModulePushforward B S hS f) :=
    preservesColimit_derivedModulePushforward B S hS f hfqc hfqs _ fun i ↦ (E i).property
  have : PreservesColimit (Discrete.functor E ⋙ ιX) (derivedModulePushforward B S hS f) :=
    preservesColimit_of_iso_diagram _ (Discrete.compNatIsoDiscrete E ιX).symm
  have : PreservesColimit (Discrete.functor E)
      (quasicoherentDerivedPushforward B S hS f hfqc hfqs ⋙ ιY) :=
    preservesColimit_of_natIso _ (quasicoherentDerivedPushforwardCompιIso B S hS f hfqc hfqs).symm
  exact preservesColimit_of_reflects_of_preserves _ ιY

end AlgebraicGeometry.Space
