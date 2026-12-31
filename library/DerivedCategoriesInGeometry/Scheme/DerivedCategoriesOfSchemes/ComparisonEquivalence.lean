/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/ComparisonEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineComparisonTransport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenPushforwardAdjunction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedPushforwardScheme

/-!
# The comparison functor `D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` and the derived coherator

Let `X` be a scheme, `D(ι) : D(QCoh(𝒪_X)) ⥤ D(𝒪_X)` the functor induced by the inclusion of the
quasi-coherent modules and `RQ_X` a right adjoint of `D(ι)`.  The comparison functor `i_X :
D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` ([Stacks, Tag 06VT]) reflects isomorphisms, and it is an equivalence if
the counit of `D(ι) ⊣ RQ_X` is invertible on `D_QCoh(𝒪_X)`.  By dévissage it suffices that every
object of `D_QCoh(𝒪_X)` supported on a closed `S` has, for each affine open `U`, a distinguished
triangle whose second vertex has invertible counit and whose third is supported on `S ∖ U`.  The
counit is invertible at `Rj_*E` for an affine open `j : U ⟶ X`.  These are the steps of the proof
that `i_X` is an equivalence if derived direct images from affine opens agree on quasi-coherent and
on all modules ([Stacks, Tag 09T6]).

## Main results

* `DCAG.DerivedQCoh.derivedQuasicoherentComparison_reflectsIsomorphisms`: the comparison functor
  reflects isomorphisms.
* `DCAG.DerivedQCoh.derivedQuasicoherentComparison_isEquivalence_of_supportedTriangles`: the
  comparison functor is an equivalence if the triangles exist.
* `DCAG.DerivedQCoh.isIso_coheratorCounit_derivedOpenPushforward`: the counit is invertible at
  `Rj_*E`.

## References

* [Stacks Project, Tag 09T6](https://stacks.math.columbia.edu/tag/09T6)
* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
* [Stacks Project, Tag 014A](https://stacks.math.columbia.edu/tag/014A)
-/

-- The locally small models of `D(R)` for sheaves of modules on a small site and of `D(𝒪_X)`, which
-- are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated
open DCAG.AlgebraicGeometry.QuasicoherentDerived

universe u

namespace DCAG.DerivedQCoh

/-! ### Adjunctions and triangulated functors -/

/-- Let `α` be a natural transformation of triangulated functors that commutes with the shifts, and
`T` a distinguished triangle.  If `α` is invertible at the second and the third vertex of `T`, then
it is so at the first.  See also [Stacks, Tag 014A]. -/
theorem isIso_app₁_of_isIso_app₂₃ {D E : Type*} [Category* D] [Category* E]
    [HasZeroObject D] [HasZeroObject E] [Preadditive D] [Preadditive E]
    [HasShift D ℤ] [HasShift E ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor E n).Additive]
    [Pretriangulated D] [Pretriangulated E]
    (F G : D ⥤ E) [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
    (α : F ⟶ G) [NatTrans.CommShift α ℤ]
    (T : Triangle D) (hT : T ∈ distTriang D)
    (h₂ : IsIso (α.app T.obj₂)) (h₃ : IsIso (α.app T.obj₃)) :
    IsIso (α.app T.obj₁) := by
  have h : (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫ (α.app T.obj₁)⟦(1 : ℤ)⟧' =
      α.app T.obj₃ ≫ G.map T.mor₃ ≫ (G.commShiftIso (1 : ℤ)).hom.app T.obj₁ := by
    rw [Category.assoc, NatTrans.shift_app_comm, ← Category.assoc, α.naturality, Category.assoc]
  exact isIso₁_of_isIso₂₃ (Triangle.homMk (F.mapTriangle.obj T) (G.mapTriangle.obj T)
    (α.app T.obj₁) (α.app T.obj₂) (α.app T.obj₃) (α.naturality T.mor₁) (α.naturality T.mor₂) h)
    (F.map_distinguished T hT) (G.map_distinguished T hT) h₂ h₃

/-- **A conservative left adjoint whose counit is invertible is an equivalence.** -/
theorem isEquivalence_of_reflectsIsomorphisms_of_isIso_counit {D E : Type*}
    [Category* D] [Category* E] {F : D ⥤ E} {G : E ⥤ D} (adj : F ⊣ G)
    [F.ReflectsIsomorphisms] [IsIso adj.counit] : F.IsEquivalence := by
  have hu : ∀ A : D, IsIso (adj.unit.app A) := by
    intro A
    have hmap : IsIso (F.map (adj.unit.app A)) := by
      have hc : IsIso (F.map (adj.unit.app A) ≫ adj.counit.app (F.obj A)) :=
        (adj.left_triangle_components A).symm ▸ (show IsIso (𝟙 (F.obj A)) from inferInstance)
      exact IsIso.of_isIso_comp_right _ (adj.counit.app (F.obj A))
    exact isIso_of_reflects_iso (adj.unit.app A) F
  have := NatIso.isIso_of_isIso_app adj.unit
  exact adj.toEquivalence.isEquivalence_functor

/-- If `adj : F ⊣ G` restricts, along fully faithful `iA` and `iB`, to an adjunction whose left
adjoint `F'` is an equivalence, then the counit of `adj` is invertible on the image of `iB`. -/
theorem isIso_counit_app_of_restrictFullyFaithful {A B A' B' : Type*}
    [Category* A] [Category* B] [Category* A'] [Category* B']
    {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G) {iA : A' ⥤ A} {iB : B' ⥤ B}
    (hiA : iA.FullyFaithful) (hiB : iB.FullyFaithful)
    {F' : A' ⥤ B'} {G' : B' ⥤ A'} [F'.IsEquivalence]
    (eF : iA ⋙ F ≅ F' ⋙ iB) (eG : iB ⋙ G ≅ G' ⋙ iA) (Y : B') :
    IsIso (adj.counit.app (iB.obj Y)) := by
  let a := adj.restrictFullyFaithful hiA hiB eF eG
  have hc : IsIso (iB.map (a.counit.app Y)) := inferInstance
  rw [Adjunction.map_restrictFullyFaithful_counit_app] at hc
  have := IsIso.of_isIso_comp_left (eF.inv.app (G'.obj Y))
    (F.map (eG.inv.app Y) ≫ adj.counit.app (iB.obj Y))
  exact IsIso.of_isIso_comp_left (F.map (eG.inv.app Y)) _

/-! ### The comparison functor reflects isomorphisms -/

/-- **The comparison functor `D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` reflects isomorphisms.** -/
theorem derivedQuasicoherentComparison_reflectsIsomorphisms (X : Scheme.{u}) :
    (derivedQuasicoherentComparison.{u} X).ReflectsIsomorphisms := by
  constructor
  intro A B f hf
  obtain ⟨D, g, δ, hT⟩ := distinguished_cocone_triangle f
  have hD : IsZero ((derivedQuasicoherentComparison.{u} X).obj D) :=
    Triangle.isZero₃_of_isIso₁
      ((derivedQuasicoherentComparison.{u} X).mapTriangle.obj (Triangle.mk f g δ))
      ((derivedQuasicoherentComparison.{u} X).map_distinguished _ hT) hf
  have hID : IsZero
      ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory.obj D) :=
    (Functor.map_isZero (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι hD).of_iso
      ((derivedQuasicoherentComparisonCompι.{u} X).app D).symm
  exact (Triangle.isZero₃_iff_isIso₁ (Triangle.mk f g δ) hT).1
    (isZero_quasicoherent_of_isZero_derivedInclusion X D hID)

/-! ### The equivalence from the dévissage triangles -/

/-- The comparison functor `D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` is an equivalence if the counit of
`D(ι) ⊣ RQ_X` is invertible on `D_QCoh(𝒪_X)`. -/
private theorem derivedQuasicoherentComparison_isEquivalence_of_isIso_counit (X : Scheme.{u})
    (RQ : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf) ⥤
      DerivedCategory (Scheme.QuasicoherentModules X))
    (adj : (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory ⊣ RQ)
    (h : ∀ E, DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) E → IsIso (adj.counit.app E)) :
    (derivedQuasicoherentComparison.{u} X).IsEquivalence := by
  let a : derivedQuasicoherentComparison.{u} X ⊣
      (DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι ⋙ RQ :=
    adj.restrictFullyFaithful (Functor.FullyFaithful.id _)
      (Functor.FullyFaithful.ofFullyFaithful
        (DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι)
      (Functor.leftUnitor _ ≪≫ (derivedQuasicoherentComparisonCompι.{u} X).symm)
      (Functor.rightUnitor _).symm
  have hc : ∀ E : (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).FullSubcategory,
      IsIso (a.counit.app E) := by
    intro E
    have h1 : IsIso (adj.counit.app ((DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι.obj E)) := h E.obj E.property
    have h2 : IsIso ((DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι.map (a.counit.app E)) := by
      dsimp only [a]
      rw [Adjunction.map_restrictFullyFaithful_counit_app]
      infer_instance
    exact isIso_of_reflects_iso _ (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι
  have := NatIso.isIso_of_isIso_app a.counit
  have := derivedQuasicoherentComparison_reflectsIsomorphisms X
  exact isEquivalence_of_reflectsIsomorphisms_of_isIso_counit a

/-- **The comparison functor is an equivalence, by dévissage on the support** ([Stacks, Tag 09T6]).
Let `X` be a quasi-compact scheme and let `RQ_X` be right adjoint to the functor of derived
categories induced by the inclusion of the quasi-coherent modules. Suppose that for every affine
open `U ⊆ X`, every closed `S ⊆ X` and every complex `E` with quasi-coherent cohomology supported on
`S` there is a distinguished triangle starting at `E` whose middle vertex has invertible counit and
whose third vertex again has quasi-coherent cohomology, now supported on `S ∖ U`. Then the
comparison functor `D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` is an equivalence. -/
theorem derivedQuasicoherentComparison_isEquivalence_of_supportedTriangles (X : Scheme.{u})
    [CompactSpace X]
    (RQ : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf) ⥤
      DerivedCategory (Scheme.QuasicoherentModules X))
    (adj : (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory ⊣ RQ)
    (hstep : ∀ U : X.Opens, IsAffineOpen U → ∀ S : Set X, IsClosed S →
      ∀ E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf),
      DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf) E →
      AlgebraicGeometry.CohomologySupportedOn X.ringCatSheaf S E →
        ∃ T : Triangle (DerivedCategory (SheafOfModules.{u} X.ringCatSheaf)),
          T.obj₁ = E ∧ T ∈ distTriang _ ∧ IsIso (adj.counit.app T.obj₂) ∧
          DerivedCategoryB.derivedCategoryB
            (SheafOfModules.isQuasicoherent X.ringCatSheaf) T.obj₃ ∧
          AlgebraicGeometry.CohomologySupportedOn X.ringCatSheaf (S \ U)
            T.obj₃) :
    (derivedQuasicoherentComparison.{u} X).IsEquivalence := by
  let : RQ.CommShift ℤ := adj.rightAdjointCommShift ℤ
  let : adj.CommShift ℤ := adj.commShift_of_leftAdjoint ℤ
  have : RQ.IsTriangulated := adj.isTriangulated_rightAdjoint
  have : RQ.Additive := adj.right_adjoint_additive
  refine derivedQuasicoherentComparison_isEquivalence_of_isIso_counit X RQ adj
    (property_of_finite_affine_support X (fun E ↦ IsIso (adj.counit.app E))
      (DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf))
      (fun E hE ↦ ((RQ ⋙ (SheafOfModules.isQuasicoherent
        X.ringCatSheaf).ι.mapDerivedCategory).map_isZero hE).isIso hE _) (fun T hT h₂ h₃ ↦ ?_)
      hstep)
  exact isIso_app₁_of_isIso_app₂₃
    (RQ ⋙ (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory) (𝟭 _)
    adj.counit T hT h₂ h₃

/-! ### The dévissage step on an affine open -/

/-- **The counit of the derived coherator adjunction is invertible on a derived direct image from an
affine open.** Let `U ⊆ X` be an affine open with quasi-compact quasi-separated inclusion, let
`RQ_X` and `RQ_U` be right adjoints of the functors induced by the two inclusions of the
quasi-coherent modules, and suppose that the right derived functors of `j_*` on quasi-coherent and
on all modules agree under the comparison functors. Then the counit of `D(ι_X) ⊣ RQ_X` is invertible
at `Rj_*E` for every complex `E` of `𝒪_U`-modules with quasi-coherent cohomology. -/
theorem isIso_coheratorCounit_derivedOpenPushforward (X : Scheme.{u}) (U : X.Opens)
    (hU : IsAffineOpen U) [QuasiCompact U.ι] [QuasiSeparated U.ι]
    (RQ : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf) ⥤
      DerivedCategory (Scheme.QuasicoherentModules X))
    (adj : (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory ⊣ RQ)
    (RQU : DerivedCategory (SheafOfModules.{u} U.toScheme.ringCatSheaf) ⥤
      DerivedCategory (Scheme.QuasicoherentModules U.toScheme))
    (adjU : (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).ι.mapDerivedCategory ⊣ RQU)
    (e : derivedQuasicoherentPushforward U.ι ⋙ derivedQuasicoherentComparison.{u} X ⋙
        (DerivedCategoryB.derivedCategoryB
          (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι ≅
      derivedQuasicoherentComparison.{u} U.toScheme ⋙
        (DerivedCategoryB.derivedCategoryB
          (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf)).ι ⋙
        DCAG.Duality.derivedPushforward U.ι)
    (E : (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf)).FullSubcategory) :
    IsIso (adj.counit.app ((DCAG.Duality.derivedPushforward U.ι).obj E.obj)) := by
  have : IsAffine U.toScheme := hU
  have := derivedQuasicoherentComparison_isEquivalence_of_isAffine U.toScheme
  obtain ⟨ffΦ⟩ := fullyFaithful_derivedQuasicoherentPushforward U
  obtain ⟨ffRj⟩ := fullyFaithful_derivedPushforward U.ι
  let JU := (DerivedCategoryB.derivedCategoryB
    (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf)).ι
  let eqG : DCAG.Duality.derivedPushforward U.ι ⋙ RQ ≅
      RQU ⋙ derivedQuasicoherentPushforward U.ι :=
    (adj.comp (DCAG.Duality.OpenImmersion.derivedRestrictPushforwardAdjunction
      U.ι)).rightAdjointUniq
      (((derivedQuasicoherentRestrictPushforwardAdjunction U).comp adjU).ofNatIsoLeft
        (derivedQuasicoherentRestrictCompι U))
  exact isIso_counit_app_of_restrictFullyFaithful adj (G' := JU ⋙ RQU) ffΦ
    ((Functor.FullyFaithful.ofFullyFaithful JU).comp ffRj)
    (Functor.isoWhiskerLeft (derivedQuasicoherentPushforward U.ι)
      (derivedQuasicoherentComparisonCompι.{u} X).symm ≪≫ e)
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft JU eqG ≪≫
      (Functor.associator _ _ _).symm) E

end DCAG.DerivedQCoh

end
