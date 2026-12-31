/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/KoszulOrthogonality/AffineComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardQuasiCoherence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCohomologicalDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Perfect.KoszulSpreadingOut
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictAdjunction
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.MoreOnAlgebra.Duality.KoszulOrthogonality.AffineDetection
public import Preliminaries.MoreOnAlgebra.Perfect.Characterizing
public import Preliminaries.MoreOnAlgebra.Truncation.DerivedKoszulObject
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Objects orthogonal to a Koszul complex on an affine scheme

Let `A` be a commutative ring, `f₁, …, f_r ∈ A`, `X = Spec A`, `U = D(f₁) ∪ … ∪ D(f_r)` and `K` the
Koszul complex as an object of `D(𝒪_X)`. An object `M` of `D(𝒪_X)` with quasi-coherent cohomology,
`M|_U = 0` and `Hom(K⟦n⟧, M) = 0` for all `n` is zero. The equivalence of `D(A)` with `D_QCoh(𝒪_X)`
reduces this to modules.

## Main results

* `DCAG.Koszul.Truncation.isZero_homology_of_forall_hom_koszulObject_eq_zero`: `H^q(M) = 0` if
  `M|_U = 0` and `Hom(K⟦-q⟧, M) = 0`.
* `DCAG.Koszul.Truncation.isZero_of_forall_hom_koszulObject_eq_zero`: the statement above.
* `AlgebraicGeometry.derivedCategoryB_derivedPushforward_of_qcqs`: `Rg_*` preserves quasi-coherent
  cohomology for quasi-compact and quasi-separated `g`.
* `DCAG.DerivedModel.derivedCategoryB_derivedPushforward_of_model`: such a property of `Rg_*` does
  not depend on the choice of the derived categories.

## Implementation notes

The derived categories are the locally small ones of
`Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`.

## References

* [Stacks Project, Tag 09IR](https://stacks.math.columbia.edu/tag/09IR)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
-/

-- The locally small derived categories of modules and of `𝒪_X`-modules.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated Opposite

universe w₁ w₂ w₃ w₄ v₁ u₁ u

/-! ### Restriction along an open immersion, and cohomology -/

namespace DCAG.Duality.OpenImmersion

/-- If the restriction of `M` along an open immersion is zero, then so are the restrictions of its
cohomology sheaves. -/
theorem isZero_restrictFunctor_homology_of_isZero_derivedRestrict
    {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (M : DerivedCategory Y.Modules)
    (hM : IsZero ((derivedRestrict j).obj M)) (m : ℤ) :
    IsZero ((Scheme.Modules.restrictFunctor j).obj
      ((DerivedCategory.homologyFunctor Y.Modules m).obj M)) :=
  IsZero.of_iso ((DerivedCategory.homologyFunctor X.Modules m).map_isZero hM)
    (((Scheme.Modules.restrictFunctor j).mapDerivedCategoryHomologyIso m).app M).symm

/-- Restriction along an open immersion preserves quasi-coherent cohomology. -/
theorem derivedCategoryB_derivedRestrict {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (E : DerivedCategory Y.Modules)
    (hE : DerivedCategoryB.derivedCategoryB (A := Y.Modules)
      (SheafOfModules.isQuasicoherent Y.ringCatSheaf) E) :
    DerivedCategoryB.derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) ((derivedRestrict j).obj E) := by
  intro n
  refine (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (((Scheme.Modules.restrictFunctor j).mapDerivedCategoryHomologyIso n).app E).symm ?_
  have : ((DerivedCategory.homologyFunctor Y.Modules n).obj E).IsQuasicoherent := hE n
  exact (inferInstance : ((Scheme.Modules.restrictFunctor j).obj
    ((DerivedCategory.homologyFunctor Y.Modules n).obj E)).IsQuasicoherent)

end DCAG.Duality.OpenImmersion

/-! ### Quasi-coherence of the third vertex of a triangle -/

namespace AlgebraicGeometry

/-- If two objects of a distinguished triangle in `D(𝒪_X)` have quasi-coherent cohomology, then so
does the third. -/
theorem derivedCategoryB_obj₃_of_distTriang {X : Scheme.{u}}
    (T : Triangle (DerivedCategory X.Modules)) (hT : T ∈ distTriang (DerivedCategory X.Modules))
    (h₁ : DerivedCategoryB.derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) T.obj₁)
    (h₂ : DerivedCategoryB.derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) T.obj₂) :
    DerivedCategoryB.derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) T.obj₃ := by
  have hiso := DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms
    (A := X.Modules) (SheafOfModules.isQuasicoherent X.ringCatSheaf)
    (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre X)
  exact ObjectProperty.ext_of_isTriangulatedClosed₃ _ T hT h₁ h₂

end AlgebraicGeometry

/-! ### Vanishing of morphisms and the associated complex -/

namespace AlgebraicGeometry

/-- Let `C` be a complex of `R`-modules and `N` an object of `D(R)` whose associated object of
`D(𝒪_{Spec R})` is `Z`. If every morphism from the shift by `n` of the complex associated with `C`
to `Z` is zero, then so is every morphism `C⟦n⟧ ⟶ N`. -/
theorem hom_eq_zero_of_hom_mapHomologicalComplex_eq_zero (R : CommRingCat.{u})
    (C : CochainComplex (ModuleCat.{u} R) ℤ) (N : DerivedCategory (ModuleCat.{u} R))
    (Z : (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).FullSubcategory)
    (e : (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).ι.obj
      ((derivedTilde R).obj N) ≅ Z.obj)
    (n : ℤ)
    (h : ∀ g : (DerivedCategory.Q.obj
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj C))⟦n⟧ ⟶ Z.obj,
      g = 0)
    (g : (DerivedCategory.Q.obj C)⟦n⟧ ⟶ N) :
    g = 0 := by
  have hfaithful : (tilde.functor R).mapDerivedCategory.Faithful :=
    Functor.Faithful.of_iso (derivedTildeCompι R)
  let δ : (tilde.functor R).mapDerivedCategory.obj N ≅ Z.obj :=
    ((derivedTildeCompι R).app N).symm ≪≫ e
  let α : (tilde.functor R).mapDerivedCategory.obj ((DerivedCategory.Q.obj C)⟦n⟧) ≅
      (DerivedCategory.Q.obj
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj C))⟦n⟧ :=
    ((tilde.functor R).mapDerivedCategory.commShiftIso n).app (DerivedCategory.Q.obj C) ≪≫
      (shiftFunctor (DerivedCategory (Spec R).Modules) n).mapIso
        (((tilde.functor R).mapDerivedCategoryFactors).app C)
  exact (tilde.functor R).mapDerivedCategory.map_injective <| by
    simpa using h (α.inv ≫ (tilde.functor R).mapDerivedCategory.map g ≫ δ.hom)

/-- The counit of the adjunction between the associated complex and the derived global sections is
an isomorphism on `D_QCoh(𝒪_{Spec R})`. -/
private theorem isIso_derivedTildeQuasicoherentAdjunction_counit_app (R : CommRingCat.{u})
    (Z : (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).FullSubcategory) :
    IsIso ((derivedTildeQuasicoherentAdjunction R).counit.app Z) :=
  inferInstance

end AlgebraicGeometry

/-! ### Quasi-coherence of the derived direct image -/

section Pushforward

open RingedSpaceModuleAdjunction DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

namespace DerivedCategoryB

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]

/-- The cohomology objects of the class of a complex `K` have the property `P` if and only if those
of `K` have it. -/
theorem derivedCategoryB_Q_obj_iff (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms]
    (K : CochainComplex A ℤ) :
    DerivedCategoryB.derivedCategoryB P (DerivedCategory.Q.obj K) ↔
      ∀ n : ℤ, P (K.homology n) :=
  ⟨fun h n ↦ P.prop_of_iso ((DerivedCategory.homologyFunctorFactors A n).app K) (h n),
    fun h n ↦ P.prop_of_iso ((DerivedCategory.homologyFunctorFactors A n).app K).symm (h n)⟩

/-- If the cohomology objects of `E` have the property `P`, then so do those of every `F ≅ E`. -/
theorem derivedCategoryB_of_iso (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms]
    {E F : DerivedCategory A} (e : E ≅ F)
    (h : DerivedCategoryB.derivedCategoryB P E) :
    DerivedCategoryB.derivedCategoryB P F :=
  fun n ↦ P.prop_of_iso ((DerivedCategory.homologyFunctor A n).mapIso e) (h n)

end DerivedCategoryB

namespace DCAG.DerivedModel

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]

/-- If every complex has a K-injective resolution, then every object of the derived category is the
class of a K-injective complex. -/
theorem exists_isKInjective_iso
    (hres : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (φ : K ⟶ I),
      I.IsKInjective ∧ QuasiIso φ)
    (E : DerivedCategory A) :
    ∃ I : CochainComplex A ℤ, I.IsKInjective ∧ Nonempty (E ≅ DerivedCategory.Q.obj I) := by
  obtain ⟨I, φ, hI, hφ⟩ := hres (DerivedCategory.Q.objPreimage E)
  have : IsIso (DerivedCategory.Q.map φ) := inferInstance
  exact ⟨I, hI,
    ⟨(DerivedCategory.Q.objObjPreimageIso E).symm ≪≫ asIso (DerivedCategory.Q.map φ)⟩⟩

variable {X Y : RingedSpace.{u, u}} (g : X ⟶ Y)

section

variable [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Y))]

/-- For a K-injective complex `I`, `Rg_* I` is the class of `g_* I`. -/
def derivedPushforwardQIsoOfIsKInjective
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) (hI : I.IsKInjective) :
    (derivedPushforward g).obj (DerivedCategory.Q.obj I) ≅
      DerivedCategory.Q.obj
        (((modulePushforward g).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  have := isIso_derivedPushforwardUnit_app_of_isKInjective g I hI
  (derivedPushforward g).mapIso
      ((DerivedCategory.quotientCompQhIso
        (SheafOfModules.{u} (structureSheafRing X))).app I).symm ≪≫
    (asIso ((derivedPushforwardUnit g).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))).symm ≪≫
    DerivedCategory.Qh.mapIso
      (((modulePushforward g).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app I) ≪≫
    (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (structureSheafRing Y))).app _

/-- The functor `Rg_*` maps objects whose cohomology has the property `P` to objects whose
cohomology has the property `R` if and only if `g_*` does so for K-injective complexes. -/
theorem derivedCategoryB_derivedPushforward_iff
    (P : ObjectProperty (SheafOfModules.{u} (structureSheafRing X))) [P.IsClosedUnderIsomorphisms]
    (R : ObjectProperty (SheafOfModules.{u} (structureSheafRing Y)))
    [R.IsClosedUnderIsomorphisms] :
    (∀ E, DerivedCategoryB.derivedCategoryB P E →
        DerivedCategoryB.derivedCategoryB R ((derivedPushforward g).obj E)) ↔
      ∀ I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ, I.IsKInjective →
        (∀ n, P (I.homology n)) → ∀ n, R ((((modulePushforward g).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I).homology n) := by
  refine ⟨fun h I hI hP ↦ (DerivedCategoryB.derivedCategoryB_Q_obj_iff R _).1
    (DerivedCategoryB.derivedCategoryB_of_iso R (derivedPushforwardQIsoOfIsKInjective g I hI)
      (h _ ((DerivedCategoryB.derivedCategoryB_Q_obj_iff P I).2 hP))), fun h E hE ↦ ?_⟩
  obtain ⟨I, hI, ⟨e⟩⟩ := exists_isKInjective_iso (exists_quasiIso_isKInjective X) E
  exact DerivedCategoryB.derivedCategoryB_of_iso R
    ((derivedPushforward g).mapIso e ≪≫ derivedPushforwardQIsoOfIsKInjective g I hI).symm
    ((DerivedCategoryB.derivedCategoryB_Q_obj_iff R _).2 (h I hI
      ((DerivedCategoryB.derivedCategoryB_Q_obj_iff P I).1
        (DerivedCategoryB.derivedCategoryB_of_iso P e hE))))

end

/-- Suppose that `Rg_*` maps objects whose cohomology has the property `P` to objects whose
cohomology has the property `R`, for one choice of the derived categories. Then this holds for every
choice. -/
theorem derivedCategoryB_derivedPushforward_of_model
    (h₁ : HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X)))
    (k₁ : HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Y)))
    (h₂ : HasDerivedCategory.{w₃} (SheafOfModules.{u} (structureSheafRing X)))
    (k₂ : HasDerivedCategory.{w₄} (SheafOfModules.{u} (structureSheafRing Y)))
    (P : ObjectProperty (SheafOfModules.{u} (structureSheafRing X)))
    (hP : P.IsClosedUnderIsomorphisms)
    (R : ObjectProperty (SheafOfModules.{u} (structureSheafRing Y)))
    (hR : R.IsClosedUnderIsomorphisms)
    (hbase : ∀ E : @DerivedCategory _ _ _ h₂,
      @DerivedCategoryB.derivedCategoryB _ _ _ h₂ P E →
        @DerivedCategoryB.derivedCategoryB _ _ _ k₂ R
          ((@derivedPushforward _ _ g h₂ k₂).obj E))
    (E : @DerivedCategory _ _ _ h₁)
    (hE : @DerivedCategoryB.derivedCategoryB _ _ _ h₁ P E) :
    @DerivedCategoryB.derivedCategoryB _ _ _ k₁ R ((@derivedPushforward _ _ g h₁ k₁).obj E) :=
  (@derivedCategoryB_derivedPushforward_iff _ _ g h₁ k₁ P hP R hR).2
    ((@derivedCategoryB_derivedPushforward_iff _ _ g h₂ k₂ P hP R hR).1 hbase) E hE

end DCAG.DerivedModel

namespace AlgebraicGeometry

/-- For a quasi-compact and quasi-separated morphism `g`, `Rg_*` preserves quasi-coherent cohomology
([Stacks, Tag 08D5, (1)]). -/
theorem derivedCategoryB_derivedPushforward_of_qcqs {X S : Scheme.{u}} (g : X ⟶ S)
    [QuasiCompact g] [QuasiSeparated g] (E : DerivedCategory X.Modules)
    (hE : DerivedCategoryB.derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) E) :
    DerivedCategoryB.derivedCategoryB (A := S.Modules)
      (SheafOfModules.isQuasicoherent S.ringCatSheaf)
      ((DCAG.Duality.derivedPushforward g).obj E) := by
  refine DCAG.DerivedModel.derivedCategoryB_derivedPushforward_of_model g.toLRSHom.toShHom
    (Scheme.Modules.hasDerivedCategory X) (Scheme.Modules.hasDerivedCategory S)
    (HasDerivedCategory.standard _) (HasDerivedCategory.standard _)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf) ?_
    (SheafOfModules.isQuasicoherent S.ringCatSheaf) ?_
    (fun E₂ hE₂ ↦ AlgebraicGeometry.isQuasicoherent_derivedPushforward g ⟨E₂, hE₂⟩) E hE
  · exact inferInstanceAs
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).IsClosedUnderIsomorphisms
  · exact inferInstanceAs
      (SheafOfModules.isQuasicoherent S.ringCatSheaf).IsClosedUnderIsomorphisms

end AlgebraicGeometry

namespace DCAG.Koszul.Truncation

/-- The open subscheme `D(f₁) ∪ … ∪ D(f_r)` of `Spec A` is quasi-compact. -/
@[ega "I 1.1.10" "more general"]
instance compactSpace_openComplement {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) :
    CompactSpace (openComplement f).toScheme :=
  isCompact_iff_compactSpace.mp (by
    rw [TopologicalSpace.Opens.coe_iSup]
    exact isCompact_iUnion fun i ↦ ((isAffineOpen_top (Spec (.of A))).basicOpen _).isCompact)

/-- The derived direct image along `D(f₁) ∪ … ∪ D(f_r) ⟶ Spec A` preserves quasi-coherent
cohomology. -/
theorem derivedCategoryB_derivedPushforward_openComplement {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A) (E : DerivedCategory (openComplement f).toScheme.Modules)
    (hE : DerivedCategoryB.derivedCategoryB (A := (openComplement f).toScheme.Modules)
      (SheafOfModules.isQuasicoherent (openComplement f).toScheme.ringCatSheaf) E) :
    DerivedCategoryB.derivedCategoryB (A := (Spec (CommRingCat.of A)).Modules)
      (SheafOfModules.isQuasicoherent (Spec (CommRingCat.of A)).ringCatSheaf)
      ((DCAG.Duality.derivedPushforward (openComplement f).ι).obj E) :=
  AlgebraicGeometry.derivedCategoryB_derivedPushforward_of_qcqs _ E hE

end DCAG.Koszul.Truncation

end Pushforward

namespace DCAG.Koszul.Truncation

/-! ### Power torsion from a vanishing restriction -/

/-- If the restriction of `M` to `U` is zero, then `M(V) = 0` for every open `V ⊆ U`. -/
private lemma subsingleton_obj_of_isZero_restrict {X : Scheme.{u}} {U : X.Opens} {M : X.Modules}
    (hM : IsZero ((Scheme.Modules.restrictFunctor U.ι).obj M)) {V : X.Opens} (hV : V ≤ U) :
    Subsingleton (M.val.obj (op V)) := by
  have hW : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    simpa [Scheme.Hom.image_preimage_eq_opensRange_inf] using hV
  have h1 := ModuleCat.isZero_iff_subsingleton.mp (Functor.map_isZero
    (_root_.SheafOfModules.evaluation U.toScheme.ringCatSheaf (op (U.ι ⁻¹ᵁ V))) hM)
  have h2 : Subsingleton (M.val.obj (op (U.ι ''ᵁ (U.ι ⁻¹ᵁ V)))) := h1
  rwa [hW] at h2

/-- If the module associated with `Q` has no nonzero section over `D(b)`, then every element of `Q`
is killed by a power of `b`. -/
private lemma exists_pow_smul_eq_zero_of_subsingleton_basicOpen {R : CommRingCat.{u}}
    {Q : ModuleCat.{u} R} {b : R} (y : Q)
    (h : Subsingleton ((modulesSpecToSheaf.obj (tilde Q)).presheaf.obj
      (op (PrimeSpectrum.basicOpen b)))) : ∃ k : ℕ, b ^ k • y = 0 := by
  have h4 : (tilde.toOpen Q (PrimeSpectrum.basicOpen b)).hom y = 0 := Subsingleton.elim _ _
  obtain ⟨⟨s, k, rfl⟩, hk⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers b) _).mp h4
  exact ⟨k, hk⟩

/-- If the module associated with `P` is zero on `D(f₁) ∪ … ∪ D(f_r)`, then every element of `P` is
killed by a power of each `f_i`. -/
theorem exists_pow_smul_eq_zero_of_isZero_restrict_tilde {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A)
    (P : ModuleCat.{u} A)
    (hzero : IsZero ((Scheme.Modules.restrictFunctor (openComplement f).ι).obj
      ((tilde.functor (CommRingCat.of A)).obj P)))
    (i : Fin r) (x : P) : ∃ k : ℕ, f i ^ k • x = 0 := by
  have hVle : (Spec (CommRingCat.of A)).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (f i)) ≤ openComplement f :=
    le_iSup (fun j ↦ (Spec (CommRingCat.of A)).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (f j))) i
  have h2 := subsingleton_obj_of_isZero_restrict hzero hVle
  rw [AlgebraicGeometry.basicOpen_eq_of_affine] at h2
  exact exists_pow_smul_eq_zero_of_subsingleton_basicOpen (R := CommRingCat.of A) x h2

/-! ### The cohomology sheaves of the associated object -/

/-- The cohomology sheaves of the object associated with `N` are the modules associated with the
cohomology modules of `N`. -/
theorem nonempty_homology_derivedTilde_iso {A : Type u} [CommRing A]
    (N : DerivedCategory (ModuleCat.{u} A)) (m : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor (Spec (CommRingCat.of A)).Modules m).obj
        ((DerivedCategoryB.derivedCategoryB (A := (Spec (CommRingCat.of A)).Modules)
          (SheafOfModules.isQuasicoherent (Spec (CommRingCat.of A)).ringCatSheaf)).ι.obj
            ((derivedTilde (CommRingCat.of A)).obj N)) ≅
      (tilde.functor (CommRingCat.of A)).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) m).obj N)) := by
  have : (tilde.functor (CommRingCat.of A)).Additive :=
    AlgebraicGeometry.instAdditiveModuleCatCarrierModulesSpecFunctor
  have : PreservesFiniteLimits (tilde.functor (CommRingCat.of A)) :=
    AlgebraicGeometry.tilde.preservesFiniteLimits _
  have : (tilde.functor (CommRingCat.of A)).IsLeftAdjoint := tilde.adjunction.isLeftAdjoint
  exact ⟨(DerivedCategory.homologyFunctor (Spec (CommRingCat.of A)).Modules m).mapIso
      ((derivedTildeCompι (CommRingCat.of A)).app N) ≪≫
    ((tilde.functor (CommRingCat.of A)).mapDerivedCategoryHomologyIso m).app N⟩

/-! ### Detection on `Spec A` -/

/-- If `M` is isomorphic to the object associated with `N`, then `H^m(M)` is the module associated
with `H^m(N)`. -/
private lemma nonempty_tilde_homology_iso {A : Type u} [CommRing A]
    {N : DerivedCategory (ModuleCat.{u} A)}
    {M : DerivedCategory (Spec (CommRingCat.of A)).Modules}
    (e : (DerivedCategoryB.derivedCategoryB (A := (Spec (CommRingCat.of A)).Modules)
      (SheafOfModules.isQuasicoherent (Spec (CommRingCat.of A)).ringCatSheaf)).ι.obj
        ((derivedTilde (CommRingCat.of A)).obj N) ≅ M) (m : ℤ) :
    Nonempty ((tilde.functor (CommRingCat.of A)).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) m).obj N) ≅
      (DerivedCategory.homologyFunctor (Spec (CommRingCat.of A)).Modules m).obj M) :=
  (nonempty_homology_derivedTilde_iso N m).map fun ε ↦
    ε.symm ≪≫ (DerivedCategory.homologyFunctor (Spec (CommRingCat.of A)).Modules m).mapIso e

/-- Let `M` be isomorphic to the object associated with `N` and zero on `D(f₁) ∪ … ∪ D(f_r)`. Every
element of `H^m(N)` is killed by a power of each `f_i`. -/
private lemma exists_pow_smul_homology_eq_zero {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    {N : DerivedCategory (ModuleCat.{u} A)}
    {M : DerivedCategory (Spec (CommRingCat.of A)).Modules}
    (e : (DerivedCategoryB.derivedCategoryB (A := (Spec (CommRingCat.of A)).Modules)
      (SheafOfModules.isQuasicoherent (Spec (CommRingCat.of A)).ringCatSheaf)).ι.obj
        ((derivedTilde (CommRingCat.of A)).obj N) ≅ M)
    (hres : IsZero ((DCAG.Duality.OpenImmersion.derivedRestrict (openComplement f).ι).obj M))
    (i : Fin r) (m : ℤ) (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) m).obj N) :
    ∃ k : ℕ, f i ^ k • x = 0 := by
  obtain ⟨ε⟩ := nonempty_tilde_homology_iso e m
  exact exists_pow_smul_eq_zero_of_isZero_restrict_tilde f _ (IsZero.of_iso
    (DCAG.Duality.OpenImmersion.isZero_restrictFunctor_homology_of_isZero_derivedRestrict
      (openComplement f).ι M hres m)
    ((Scheme.Modules.restrictFunctor (openComplement f).ι).mapIso ε)) i x

/-- Let `K` be the Koszul complex of `f₁, …, f_r` on `X = Spec A` and `U = D(f₁) ∪ … ∪ D(f_r)`. If
`M` has quasi-coherent cohomology, `M|_U = 0` and every morphism `K⟦-q⟧ ⟶ M` is zero, then
`H^q(M) = 0`. -/
theorem isZero_homology_of_forall_hom_koszulObject_eq_zero {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A) (M : DerivedCategory (Spec (CommRingCat.of A)).Modules)
    (hM : (DerivedCategoryB.derivedCategoryB (A := (Spec (CommRingCat.of A)).Modules)
      (SheafOfModules.isQuasicoherent (Spec (CommRingCat.of A)).ringCatSheaf)) M)
    (hres : IsZero ((DCAG.Duality.OpenImmersion.derivedRestrict
      (openComplement f).ι).obj M))
    (q : ℤ) (h : ∀ g : (koszulObject f)⟦-q⟧ ⟶ M, g = 0) :
    IsZero ((DerivedCategory.homologyFunctor (Spec (CommRingCat.of A)).Modules q).obj M) := by
  let Z : (DerivedCategoryB.derivedCategoryB (A := (Spec (CommRingCat.of A)).Modules)
    (SheafOfModules.isQuasicoherent (Spec (CommRingCat.of A)).ringCatSheaf)).FullSubcategory :=
    ⟨M, hM⟩
  let N := (derivedGlobalSectionsQuasicoherent (CommRingCat.of A)).obj Z
  have hcounit :=
    AlgebraicGeometry.isIso_derivedTildeQuasicoherentAdjunction_counit_app (CommRingCat.of A) Z
  let eZ : (DerivedCategoryB.derivedCategoryB (A := (Spec (CommRingCat.of A)).Modules)
      (SheafOfModules.isQuasicoherent (Spec (CommRingCat.of A)).ringCatSheaf)).ι.obj
        ((derivedTilde (CommRingCat.of A)).obj N) ≅ Z.obj :=
    (DerivedCategoryB.derivedCategoryB (A := (Spec (CommRingCat.of A)).Modules)
      (SheafOfModules.isQuasicoherent (Spec (CommRingCat.of A)).ringCatSheaf)).ι.mapIso
        (asIso ((derivedTildeQuasicoherentAdjunction (CommRingCat.of A)).counit.app Z))
  have hN : ∀ g : (derivedKoszul f)⟦-q⟧ ⟶ N, g = 0 :=
    fun g ↦ AlgebraicGeometry.hom_eq_zero_of_hom_mapHomologicalComplex_eq_zero
      (CommRingCat.of A) ((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat) N Z eZ
      (-q) h g
  obtain ⟨ε⟩ := nonempty_tilde_homology_iso eZ q
  exact IsZero.of_iso ((tilde.functor (CommRingCat.of A)).map_isZero
    (isZero_homology_of_forall_hom_derivedKoszul_eq_zero f N
      (exists_pow_smul_homology_eq_zero f eZ hres) q hN)) ε.symm

/-- Let `K` be the Koszul complex of `f₁, …, f_r` on `X = Spec A` and `U = D(f₁) ∪ … ∪ D(f_r)`. If
`M` has quasi-coherent cohomology, `M|_U = 0` and every morphism `K⟦n⟧ ⟶ M` is zero for all `n`,
then `M = 0`. -/
theorem isZero_of_forall_hom_koszulObject_eq_zero {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A) (M : DerivedCategory (Spec (CommRingCat.of A)).Modules)
    (hM : (DerivedCategoryB.derivedCategoryB (A := (Spec (CommRingCat.of A)).Modules)
      (SheafOfModules.isQuasicoherent (Spec (CommRingCat.of A)).ringCatSheaf)) M)
    (hres : IsZero ((DCAG.Duality.OpenImmersion.derivedRestrict
      (openComplement f).ι).obj M))
    (h : ∀ (n : ℤ) (g : (koszulObject f)⟦n⟧ ⟶ M), g = 0) :
    IsZero M :=
  DCAG.Duality.isZero_of_forall_isZero_homology M fun q ↦
    isZero_homology_of_forall_hom_koszulObject_eq_zero f M hM hres q (h (-q))

end DCAG.Koszul.Truncation

end
