/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinMorphisms/UpperShriekCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkCompositionAssembly
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinMorphisms.LocalInvertibility
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinMorphisms.OpenLocus
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.DerivedTildeInvertible
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.DualizingInvertible
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.StalkwiseInvertibleLocalization
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BoundedBelow
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BoundedBelowPlus
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekStructureSheafCharts
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.GorensteinFibresLocalization
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.DerivedPullbackAlongOpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExtensionByZeroDerivedAdjunction
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsSelfIso
public import SchemeTheory.Descent.FlatBaseChange
import all DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CohenMacaulayLocus
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.InvertibleHomologySingle

/-!
# Gorenstein points of a flat morphism and invertibility of `f^!𝒪_Y`

Let `S` be a Noetherian scheme and `f : X ⟶ Y` a flat morphism of `AlgebraicGeometry.FTS S`. Then
`f` is Gorenstein at a point `x` if and only if `f^!𝒪_Y` is invertible on a neighbourhood of `x`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isGorensteinAt_fromSpec_iff`: on an affine chart, `f` is Gorenstein
  at a point if and only if the local ring of the fibre algebra at the matching prime is.
* `DCAG.Duality.isInvertible_derivedStalkFunctor_of_isInvertible_restrict`: an object of `D(𝒪_X)`
  that is invertible on an open `W` has invertible derived stalks at the points of `W`.
* `DCAG.Duality.isGorensteinAt_iff_exists_isInvertible`: the criterion.

## References

* [Stacks Project, Tag 0C08](https://stacks.math.columbia.edu/tag/0C08)
* [Stacks Project, Tag 0E4C](https://stacks.math.columbia.edu/tag/0E4C)
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

/-! ### Gorenstein points on an affine chart -/

/-- The chart algebra of a flat, locally finitely presented morphism over affine opens is flat and
finitely presented, and admits a polynomial presentation. -/
private theorem chart_algebra_flat_finitePresentation {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    [LocallyOfFinitePresentation f] {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens}
    (hV : IsAffineOpen V) (hUV : U ≤ f ⁻¹ᵁ V) :
    letI : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
    Module.Flat Γ(Y, V) Γ(X, U) ∧ Algebra.FinitePresentation Γ(Y, V) Γ(X, U) ∧
      Nonempty (Dualizing.PolynomialPresentation (algebraMap Γ(Y, V) Γ(X, U))) := by
  let : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  have hfp : Algebra.FinitePresentation Γ(Y, V) Γ(X, U) :=
    HasRingHomProperty.appLE @LocallyOfFinitePresentation f inferInstance ⟨V, hV⟩ ⟨U, hU⟩ hUV
  exact ⟨HasRingHomProperty.appLE @Flat f inferInstance ⟨V, hV⟩ ⟨U, hU⟩ hUV, hfp,
    Dualizing.nonempty_polynomialPresentation _ (RingHom.finiteType_algebraMap.mpr inferInstance)⟩

namespace AlgebraicGeometry.Scheme.Hom

/-- Let `f` be flat and locally of finite presentation, and `U ⊆ f⁻¹(V)` affine opens. Then `f` is
Gorenstein at the point of `U` given by a prime `z` of `Γ(X, U)` if and only if the localization of
the fibre algebra `κ(z ∩ Γ(S, V)) ⊗ Γ(X, U)` at the prime matching `z` is Gorenstein. -/
theorem isGorensteinAt_fromSpec_iff {X S : Scheme.{u}} (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens}
    (hV : IsAffineOpen V) (hUV : U ≤ f ⁻¹ᵁ V) (z : PrimeSpectrum Γ(X, U)) :
    letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
    ∀ [IsNoetherianRing (Localization.AtPrime (affineFiberPoint (R := Γ(S, V)) z).asIdeal)],
      f.IsGorensteinAt (isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f)
          (hU.fromSpec z) ↔
        Dualizing.IsGorensteinLocalRing
          (Localization.AtPrime (affineFiberPoint (R := Γ(S, V)) z).asIdeal) := by
  let : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  intro _
  obtain ⟨_, _, -⟩ := chart_algebra_flat_finitePresentation f hU hV hUV
  let f' : Spec (.of Γ(X, U)) ⟶ Spec (.of Γ(S, V)) :=
    Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) Γ(X, U)))
  have : LocallyOfFinitePresentation f' :=
    (LocallyOfFinitePresentation.SpecMap_iff _).mpr
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  have w : hU.fromSpec ≫ f = f' ≫ hV.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec f hV hU hUV).symm
  exact (isGorensteinAt_iff_of_comp_eq hU.fromSpec hV.fromSpec f f' w _
    (isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f')
    (isLocallyNoetherian_fiber_of_locallyOfFinitePresentation _) z).trans
    (isGorensteinAt_specMap_iff _ z)

end AlgebraicGeometry.Scheme.Hom

namespace DCAG.Duality

/-! ### Fibre algebras from fibre local rings -/

/-- Let `R → A` be of finite type. If for every prime `z` of `A` the localization of the fibre
algebra over `z ∩ R` at the prime matching `z` is Gorenstein, then every fibre algebra `κ(P) ⊗_R A`
is a Gorenstein ring. -/
theorem isGorensteinRing_fiber_of_isGorensteinLocalRing_affineFiberPoint {R A : Type u}
    [CommRing R] [CommRing A] [Algebra R A] (p : Dualizing.PolynomialPresentation (algebraMap R A))
    (h : ∀ z : PrimeSpectrum A,
      letI := Dualizing.isNoetherianRing_baseChange
        (PrimeSpectrum.comap (algebraMap R A) z).asIdeal.ResidueField p
      Dualizing.IsGorensteinLocalRing
        (Localization.AtPrime (affineFiberPoint (R := R) z).asIdeal))
    (P : Ideal R) [P.IsPrime] :
    letI := Dualizing.isNoetherianRing_baseChange P.ResidueField p
    Dualizing.IsGorensteinRing (P.Fiber A) := by
  let := Dualizing.isNoetherianRing_baseChange P.ResidueField p
  intro Q _
  let z₀ := (PrimeSpectrum.preimageEquivFiber R A ⟨P, inferInstance⟩).symm ⟨Q, inferInstance⟩
  have key : ∀ (P₁ : PrimeSpectrum R) (_ : P₁ = PrimeSpectrum.comap (algebraMap R A) z₀.1)
      (Q₁ : Ideal (P₁.asIdeal.Fiber A)) [Q₁.IsPrime],
      Q₁.comap (Algebra.TensorProduct.includeRight :
        A →ₐ[R] P₁.asIdeal.Fiber A).toRingHom = z₀.1.asIdeal →
      letI := Dualizing.isNoetherianRing_baseChange P₁.asIdeal.ResidueField p
      Dualizing.IsGorensteinLocalRing (Localization.AtPrime Q₁) := by
    intro P₁ hP₁ Q₁ _ hQ₁
    subst hP₁
    have hQ := DCAG.Discriminant.fiber_prime_eq_of_comap_eq _ Q₁
      (affineFiberPoint (R := R) z₀.1).asIdeal (hQ₁.trans (affineFiberPoint_comap z₀.1).symm)
    subst hQ
    exact h z₀.1
  exact key ⟨P, inferInstance⟩ z₀.2.symm Q rfl

/-! ### From invertibility on an open to invertibility of derived stalks -/

section Restrict

attribute [local instance 10000] HasDerivedCategory.standard

/-- If the restriction of `E ∈ D(𝒪_X)` to an open `W` is invertible, then for `x ∈ W` the derived
stalk `E_x` is an invertible object of `D(𝒪_{X,x})`. -/
theorem isInvertible_derivedStalkFunctor_of_isInvertible_restrict {X : Scheme.{u}}
    (W : X.Opens) (E : DerivedCategory X.Modules) (x : W.toScheme)
    (h : letI := Scheme.Modules.derivedMonoidal W.toScheme
      MonoidalCategory.IsInvertible
        ((Scheme.Modules.restrictFunctor W.ι).mapDerivedCategory.obj E)) :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
      (X.presheaf.stalk (W.ι.base x))).choose
    MonoidalCategory.IsInvertible ((derivedStalkFunctor (W.ι.base x)).obj E) := by
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
    (X.presheaf.stalk (W.ι.base x))).choose
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
    (W.toScheme.presheaf.stalk x)).choose
  have h₁ : MonoidalCategory.IsInvertible ((derivedStalkFunctor x).obj
      ((Scheme.Modules.restrictFunctor W.ι).mapDerivedCategory.obj E)) :=
    isInvertible_derivedStalkFunctor_of_isInvertible (X := W.toScheme) x _ h
  let σ : X.presheaf.stalk (W.ι.base x) ≃+* W.toScheme.presheaf.stalk x :=
    stalkRingEquivOfIsOpenImmersion W.ι x
  let M := (derivedStalkFunctor (W.ι.base x)).obj E
  let e₁ : (derivedStalkFunctor x).obj
        ((Scheme.Modules.restrictFunctor W.ι).mapDerivedCategory.obj E) ≅
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
        σ.toRingHom).functor.obj M :=
    (derivedStalkFunctor x).mapIso
      ((Scheme.Modules.derivedRestrictIsoDerivedPullback W.ι).app E) ≪≫
    (derivedPullbackStalkIso W.ι x).app E
  obtain ⟨n, ⟨e₂⟩⟩ := (Dualizing.isInvertible_iff_exists_iso_single _).1
    (MonoidalCategory.isInvertible_of_iso e₁ h₁)
  refine (Dualizing.isInvertible_iff_exists_iso_single M).2 ⟨n, ⟨?_⟩⟩
  exact ((CochainComplex.DerivedExtensionScalars.totalDerivedExtendRestrictScalarsSelfIso.{u, u}
      σ).app M).symm ≪≫
    (ModuleCat.restrictScalars σ.toRingHom).mapDerivedCategory.mapIso e₂ ≪≫
    ((ModuleCat.restrictScalars σ.toRingHom).mapDerivedCategorySingleFunctor n).app _ ≪≫
      (DerivedCategory.singleFunctor _ n).mapIso (ModuleCat.restrictScalarsIsoOfEquiv σ)

end Restrict

/-! ### The criterion -/

section Criterion

variable {S : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S] {X Y : AlgebraicGeometry.FTS S}
  (f : X ⟶ Y) (j : AlgebraicGeometry.CompactificationOf (Over.mk f.left))

omit [AlgebraicGeometry.IsNoetherian S] in
/-- The fibres of a morphism of `AlgebraicGeometry.FTS S` are locally Noetherian. -/
theorem isLocallyNoetherian_fiber_left (f : X ⟶ Y) :
    ∀ y : Y.left, IsLocallyNoetherian (f.left.fiber y) := fun _ ↦ inferInstance

/-- Let `ω ∈ D(𝒪_X)` have quasi-coherent cohomology sheaves. If `ω|_U ≅ K~` on an affine open
`U ∋ x` and `ω|_W` is invertible on an open `W ∋ x`, then `K ⊗^L 𝒪_{X,x}` is invertible. -/
private theorem isInvertible_derivedExtensionScalars_stalk {X : Scheme.{u}}
    (ω : DerivedCategory X.Modules)
    (hQ₀ : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj ω).IsQuasicoherent)
    {U W : X.Opens} (hU : IsAffineOpen U) {x : X} (hxU : x ∈ U) (hxW : x ∈ W)
    (hW : letI := Scheme.Modules.derivedMonoidal W.toScheme
      MonoidalCategory.IsInvertible
        ((Scheme.Modules.restrictFunctor W.ι).mapDerivedCategory.obj ω))
    (K : @DerivedCategory (ModuleCat.{u} Γ(X, U)) _ _ (HasDerivedCategory.standard _))
    (e : (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj ω ≅
      @Functor.mapDerivedCategory _ _ _ (HasDerivedCategory.standard _) _ _ _ _
        (tilde.functor Γ(X, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom) _ _ _ |>.obj K) :
    letI := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
    letI := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
      (X.presheaf.stalk x)).choose
    letI : Algebra Γ(X, U) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
    MonoidalCategory.IsInvertible ((DCAG.PseudoCoherence.derivedExtensionScalars
      (algebraMap Γ(X, U) (X.presheaf.stalk x))).obj K) := by
  have hstalk := @isInvertible_derivedStalkFunctor_of_isInvertible_restrict X W ω
    ⟨x, hxW⟩ (isInvertible_restrictFunctor_standard W ω hW)
  let e' := DCAG.Injectives.mapDerivedCategoryObjIso X.Modules
    (Scheme.Modules.restrictFunctor U.ι) ω ≪≫ e
  have hQ : ∀ i : ℤ, ((@DerivedCategory.homologyFunctor X.Modules _ _
      (HasDerivedCategory.standard _) i).obj ω).IsQuasicoherent := fun i ↦
    isQuasicoherent_of_iso _ _ _ ((homologyFunctorModelIso X.Modules i).app ω) (hQ₀ i)
  have hω : ∀ i : ℤ, Nonempty (DCAG.AlgebraicGeometry.CoherentTFAE.specModule
      ((@DerivedCategory.homologyFunctor X.Modules _ _
      (HasDerivedCategory.standard _) i).obj ω) hU ≅
      (@DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, U)) _ _
        (HasDerivedCategory.standard _) i).obj K) := fun i ↦
    ⟨specModuleIsoOfTildeIso _ hU _
      (@homologyRestrictIsoTilde X (HasDerivedCategory.standard _) ω U hU K e' i)⟩
  exact (@isInvertible_derivedStalk_iff_of_specModule_iso X
    (HasDerivedCategory.standard _) ω hQ U hU x hxU K hω).1 hstalk

/-- If `f` is flat and Gorenstein at `x`, then `f^!𝒪_Y` is invertible on a neighbourhood of `x`. -/
private theorem exists_isInvertible_restrict_of_isGorensteinAt [Flat f.left] {x : X.left}
    (hG : f.left.IsGorensteinAt (isLocallyNoetherian_fiber_left f) x) :
    ∃ W : X.left.Opens, x ∈ W ∧
      letI := Scheme.Modules.derivedMonoidal W.toScheme
      MonoidalCategory.IsInvertible
        ((Scheme.Modules.restrictFunctor W.ι).mapDerivedCategory.obj
          (relativeDualizingComplexObj f j)) := by
  have : LocallyOfFiniteType f.left := locallyOfFiniteType_left f
  let G : X.left.Opens := ⟨{z | f.left.IsGorensteinAt
    (isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f.left) z},
    Scheme.Hom.isOpen_setOf_isGorensteinAt f.left⟩
  obtain ⟨V, hV, U, hU, hUV, hxU, hUG⟩ :=
    Scheme.Hom.exists_isAffineOpen_le_preimage f.left (G := G) (x := x) hG
  let : Algebra Γ(Y.left, V) Γ(X.left, U) := (f.left.appLE V U hUV).hom.toAlgebra
  have : IsNoetherianRing Γ(Y.left, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : IsNoetherianRing Γ(X.left, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨_, hfp, ⟨p⟩⟩ := chart_algebra_flat_finitePresentation f.left hU hV hUV
  have hfib := isGorensteinRing_fiber_of_isGorensteinLocalRing_affineFiberPoint p
    (fun z ↦ by
      let := Dualizing.isNoetherianRing_baseChange
        (PrimeSpectrum.comap (algebraMap Γ(Y.left, V) Γ(X.left, U)) z).asIdeal.ResidueField p
      exact (Scheme.Hom.isGorensteinAt_fromSpec_iff f.left hU hV hUV z).1
        (hUG (hU.range_fromSpec.le ⟨z, rfl⟩)))
  obtain ⟨e⟩ := upperShriekStructureSheafCharts f j V hV U hU hUV p
  exact ⟨U, hxU, @MonoidalCategory.isInvertible_of_iso _ _
    (Scheme.Modules.derivedMonoidal U.toScheme) _ _ e.symm
    (isInvertible_tilde_restrict_of_isInvertible hU
      ((Dualizing.isGorensteinRing_fiber_iff_isInvertible_upperShriekFunctor_unit p).1 hfib))⟩

/-- If `f` is flat and `f^!𝒪_Y` is invertible on an open `W`, then `f` is Gorenstein at the points
of `W`. -/
private theorem isGorensteinAt_of_isInvertible_restrict [Flat f.left] {x : X.left}
    {W : X.left.Opens} (hxW : x ∈ W)
    (hW : letI := Scheme.Modules.derivedMonoidal W.toScheme
      MonoidalCategory.IsInvertible
        ((Scheme.Modules.restrictFunctor W.ι).mapDerivedCategory.obj
          (relativeDualizingComplexObj f j))) :
    f.left.IsGorensteinAt (isLocallyNoetherian_fiber_left f) x := by
  have : LocallyOfFiniteType f.left := locallyOfFiniteType_left f
  obtain ⟨V, hV, U, hU, hUV, hxU, -⟩ :=
    Scheme.Hom.exists_isAffineOpen_le_preimage f.left (G := ⊤) (x := x) trivial
  let : Algebra Γ(Y.left, V) Γ(X.left, U) := (f.left.appLE V U hUV).hom.toAlgebra
  have : IsNoetherianRing Γ(Y.left, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : IsNoetherianRing Γ(X.left, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨_, hfp, ⟨p⟩⟩ := chart_algebra_flat_finitePresentation f.left hU hV hUV
  obtain ⟨e⟩ := upperShriekStructureSheafCharts f j V hV U hU hUV p
  have hloc := isInvertible_derivedExtensionScalars_stalk (relativeDualizingComplexObj f j)
    ((schemeShriek f j).obj (DerivedPushforward.derivedStructureSheaf Y.left)).property
    hU hxU hxW hW _ e
  let z := hU.primeIdealOf ⟨x, hxU⟩
  let : Algebra Γ(X.left, U) (X.left.presheaf.stalk x) :=
    X.left.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have : IsLocalization.AtPrime (X.left.presheaf.stalk x) z.asIdeal :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  let := Dualizing.isNoetherianRing_baseChange
    (PrimeSpectrum.comap (algebraMap Γ(Y.left, V) Γ(X.left, U)) z).asIdeal.ResidueField p
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X.left, U))
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.left.presheaf.stalk x))
  have hInv := @MonoidalCategory.isInvertible_of_iso _ _
    (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
      (X.left.presheaf.stalk x)).choose _ _
    ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap Γ(X.left, U) (X.left.presheaf.stalk x))).functor.mapIso
        ((Dualizing.uliftDerivedSelfIso Γ(X.left, U)).app _)) hloc
  have hR := Dualizing.isGorensteinLocalRing_fiber_of_isInvertible_localization p z.asIdeal
    (X.left.presheaf.stalk x) _ _ (affineFiberPoint_comap z) hInv
  have hGz := (Scheme.Hom.isGorensteinAt_fromSpec_iff f.left hU hV hUV z).2 hR
  rwa [hU.fromSpec_primeIdealOf] at hGz

/-- A flat morphism `f` of `AlgebraicGeometry.FTS S` is Gorenstein at `x` if and only if `f^!𝒪_Y` is
an invertible object of `D(𝒪_W)` for some open neighbourhood `W` of `x`. -/
theorem isGorensteinAt_iff_exists_isInvertible [Flat f.left] (x : X.left) :
    f.left.IsGorensteinAt (isLocallyNoetherian_fiber_left f) x ↔
      ∃ W : X.left.Opens, x ∈ W ∧
        letI := Scheme.Modules.derivedMonoidal W.toScheme
        MonoidalCategory.IsInvertible
          ((Scheme.Modules.restrictFunctor W.ι).mapDerivedCategory.obj
            (relativeDualizingComplexObj f j)) :=
  ⟨exists_isInvertible_restrict_of_isGorensteinAt f j,
    fun ⟨_, hxW, hW⟩ ↦ isGorensteinAt_of_isInvertible_restrict f j hxW hW⟩

end Criterion

end DCAG.Duality
