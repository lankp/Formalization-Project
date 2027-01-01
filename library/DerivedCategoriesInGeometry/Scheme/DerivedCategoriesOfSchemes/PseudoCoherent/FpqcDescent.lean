/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/FpqcDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.FppfDescent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentFrom.AffineLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import Preliminaries.CohomologyOfSheaves.AffineCrossing
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DirectSummands
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Locality
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Pushforward
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Composition
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeConverse
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.KoszulPushforward
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Characterization
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# Pseudo-coherence descends along an fpqc covering

Let `{f_i : X_i ⟶ X}` be an fpqc covering of schemes, `E` an object of `D_QCoh(𝒪_X)` and `m` an
integer. Then `E` is `m`-pseudo-coherent if and only if all `Lf_i^*E` are. For the converse, one may
replace `X` by an affine open and the covering by finitely many flat morphisms from affine schemes;
then the statement is descent along a faithfully flat ring map.

## Main definitions

* `DCAG.Cohomology.PseudoCoherence.FpqcDescent.derivedPullbackQIso`
* `DCAG.Cohomology.PseudoCoherence.FpqcDescent.derivedPullbackIdIso`
* `DCAG.Cohomology.PseudoCoherence.FpqcDescent.derivedPullbackRestrictIso`

## Main results

* `DCAG.Cohomology.PseudoCoherence.FpqcDescent.isPseudoCoherentFrom_of_faithfullyFlat_pi`
* `DCAG.Cohomology.PseudoCoherence.FpqcDescent.isPseudoCoherentFrom_of_faithfullyFlat_pi_spec`
* `DCAG.Cohomology.PseudoCoherence.FpqcDescent.isPseudoCoherentFrom_iff_forall_fpqc`

## Implementation notes

The derived categories are the locally small ones of
`Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`.

## References

* [Stacks Project, Tag 09UE](https://stacks.math.columbia.edu/tag/09UE)
* [Stacks Project, Tag 03L7](https://stacks.math.columbia.edu/tag/03L7)
-/

-- The locally small derived categories of modules, of sheaves of modules and of `𝒪_X`-modules.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.RingedSpace RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.HigherDirectImage

universe u v

namespace DCAG.Cohomology.PseudoCoherence.FpqcDescent

/-! ### Complexes -/

section Standard

attribute [local instance 2000] _root_.HasDerivedCategory.standard

/-- A complex isomorphic to an `m`-pseudo-coherent one is `m`-pseudo-coherent. -/
public theorem isPseudoCoherentComplexFrom_of_isoComplex {X : RingedSpace.{u, u}}
    {K K' : CochainComplex (StrictlyPerfect.OXMod.{u, u} X) ℤ} (m : ℤ)
    (h : IsPseudoCoherentComplexFrom K m) (e : K ≅ K') :
    IsPseudoCoherentComplexFrom K' m :=
  AlgebraicGeometry.RingedSpace.isPseudoCoherentComplexFrom_of_iso
    (DerivedCategory.Q.obj K) m ⟨K, h, ⟨Iso.refl _⟩⟩ K' (DerivedCategory.Q.mapIso e.symm)

/-- The termwise pullback of an `m`-pseudo-coherent complex along a flat morphism of ringed spaces
is `m`-pseudo-coherent. -/
public theorem isPseudoCoherentComplexFrom_modulePullback_of_isFlat {X Y : RingedSpace.{u, u}}
    (f : X ⟶ Y) (hf : AlgebraicGeometry.IsFlat f)
    (K : CochainComplex (StrictlyPerfect.OXMod.{u, u} Y) ℤ) (m : ℤ)
    (hK : IsPseudoCoherentComplexFrom K m) :
    IsPseudoCoherentComplexFrom
      (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) m :=
  AlgebraicGeometry.RingedSpace.isPseudoCoherentComplexFrom_of_iso _ m
    (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isPseudoCoherentFrom_derivedPullback
      f (DerivedCategory.Q.obj K) m ⟨K, hK, ⟨Iso.refl _⟩⟩)
    _ (AlgebraicGeometry.RingedSpace.derivedPullbackQIso f hf K).symm

end Standard

/-! ### Descent of module-level pseudo-coherence along a finite family of flat ring maps -/

section Pi

attribute [local instance 2000] _root_.HasDerivedCategory.standard

open DCAG.PseudoCoherence

variable {n : ℕ} {S : Fin n → Type u} [∀ i, CommRing (S i)]

/-- The `i`-th factor of a finite product of rings is its localization at the idempotent
`Pi.single i 1`. -/
public theorem exists_ringEquiv_localizationAway_piSingle (i : Fin n) :
    ∃ e : S i ≃+* Localization.Away (Pi.single i (1 : S i) : ∀ j, S j),
      e.toRingHom.comp (Pi.evalRingHom S i) =
        algebraMap (∀ j, S j) (Localization.Away (Pi.single i (1 : S i) : ∀ j, S j)) := by
  classical
  let C : Type u := ∀ j, S j
  let e₀ : C := Pi.single i 1
  let π : C →+* S i := Pi.evalRingHom S i
  let _ : Algebra C (S i) := π.toAlgebra
  have hloc : IsLocalization.Away e₀ (S i) := by
    apply IsLocalization.away_of_isIdempotentElem
    · change e₀ * e₀ = e₀
      rw [← Pi.single_mul_left]
      simp [e₀]
    · exact RingHom.ker_evalRingHom _ _
    · exact π.surjective
  let eAlg : Localization.Away e₀ ≃ₐ[C] S i :=
    IsLocalization.algEquiv (Submonoid.powers e₀) (Localization.Away e₀) (S i)
  exact ⟨eAlg.symm.toRingEquiv, RingHom.ext eAlg.symm.commutes⟩

/-- Extension of scalars along a flat ring map is additive and exact. -/
private theorem extendScalars_exact_of_flat {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : φ.Flat) :
    (ModuleCat.extendScalars.{u, u, u} φ).Additive ∧
      PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} φ) ∧
      PreservesFiniteColimits (ModuleCat.extendScalars.{u, u, u} φ) := by
  have : PreservesColimitsOfSize.{0, 0} (ModuleCat.extendScalars.{u, u, u} φ) :=
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ).leftAdjoint_preservesColimits
  exact ⟨ModuleCat.additive_extendScalars _,
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat'.{u, u} _ hφ,
    PreservesColimitsOfSize.preservesFiniteColimits _⟩

/-- Extension of scalars along an isomorphism of rings preserves `m`-pseudo-coherence. -/
public theorem isPseudoCoherentFrom_extendScalars_of_ringEquiv {A B : Type u} [CommRing A]
    [CommRing B] (e : A ≃+* B) (K : CochainComplex (ModuleCat.{u} A) ℤ) (m : ℤ)
    (h : IsPseudoCoherentFrom (DerivedCategory.Q.obj K) m) :
    IsPseudoCoherentFrom (DerivedCategory.Q.obj
      (((ModuleCat.extendScalars.{u, u, u} e.toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K)) m := by
  let F := ModuleCat.extendScalars.{u, u, u} e.toRingHom
  obtain ⟨_, _, _⟩ := extendScalars_exact_of_flat e.toRingHom
    (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective)
  have hF : ∀ M : ModuleCat.{u} A, Module.Finite A M → Module.Free A M →
      Module.Finite B (F.obj M) ∧ Module.Free B (F.obj M) := by
    intro M _ _
    have hG := restrictScalars_finiteFree e.symm M
    let eM := (ModuleCat.extendScalarsIsoRestrictScalarsSymm e).app M
    have h1 : Module.Finite B ((ModuleCat.restrictScalars.{u} e.symm.toRingHom).obj M) := hG.1
    have h2 : Module.Free B ((ModuleCat.restrictScalars.{u} e.symm.toRingHom).obj M) := hG.2
    exact ⟨Module.Finite.equiv eM.toLinearEquiv.symm, Module.Free.of_equiv eM.toLinearEquiv.symm⟩
  exact ((exactFunctor_preserves_pseudoCoherent F hF (DerivedCategory.Q.obj K)).1 m h).of_iso
    (F.mapDerivedCategoryFactors.app K)

/-- For a commutative square of ring maps `R → S → T` and `R → S' → T`, the two iterated extensions
of scalars of a complex are isomorphic. -/
private theorem nonempty_extendScalars_iso_of_comp_eq {R S S' T : Type u} [CommRing R] [CommRing S]
    [CommRing S'] [CommRing T] (ψ : R →+* S) (α : S →+* T) (φ : R →+* S') (η : S' →+* T)
    (h : α.comp ψ = η.comp φ) (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    Nonempty (((ModuleCat.extendScalars.{u, u, u} α).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ModuleCat.extendScalars.{u, u, u} ψ).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≅
      ((ModuleCat.extendScalars.{u, u, u} η).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ModuleCat.extendScalars.{u, u, u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          M)) := by
  have (k : R →+* T) : (ModuleCat.extendScalars.{u, u, u} k).Additive :=
    ModuleCat.additive_extendScalars _
  exact ⟨(Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp ψ α).symm
      (ComplexShape.up ℤ)).app M ≪≫
    eqToIso (congrArg (fun k : R →+* T ↦
      ((ModuleCat.extendScalars.{u, u, u} k).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj M) h) ≪≫
    ((Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp φ η).symm
      (ComplexShape.up ℤ)).app M).symm⟩

/-- Let `R → S_i` be finitely many ring maps such that `R → ∏ S_i` is faithfully flat. A complex of
`R`-modules is `m`-pseudo-coherent if all its extensions of scalars to the `S_i` are. -/
@[sga "6 III 1.10" "clause b), special case"]
public theorem isPseudoCoherentFrom_of_faithfullyFlat_pi {R : Type u} [CommRing R]
    (φ : ∀ i, R →+* S i) (hff : (RingHom.pi φ).FaithfullyFlat)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) (m : ℤ)
    (h : ∀ i, IsPseudoCoherentFrom (DerivedCategory.Q.obj
      (((ModuleCat.extendScalars.{u, u, u} (φ i)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj M)) m) :
    IsPseudoCoherentFrom (DerivedCategory.Q.obj M) m := by
  classical
  let C : Type u := ∀ i, S i
  let ψ : R →+* C := RingHom.pi φ
  let _ : (ModuleCat.extendScalars.{u, u, u} ψ).Additive := ModuleCat.additive_extendScalars _
  let N := ((ModuleCat.extendScalars.{u, u, u} ψ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj M
  have key : IsPseudoCoherentFrom (DerivedCategory.Q.obj N) m := by
    refine (isPseudoCoherentFrom_and_isPseudoCoherent_of_localization.{u, u}
      (fun i : Fin n ↦ (Pi.single i (1 : S i) : C)) (Ideal.span_single_eq_top S) _ m).1 fun i ↦ ?_
    obtain ⟨η, hη⟩ := exists_ringEquiv_localizationAway_piSingle (S := S) i
    let L := Localization.Away (Pi.single i (1 : S i) : C)
    let α : C →+* L := algebraMap C L
    let _ : (ModuleCat.extendScalars.{u, u, u} (φ i)).Additive :=
      ModuleCat.additive_extendScalars _
    let _ : (ModuleCat.extendScalars.{u, u, u} η.toRingHom).Additive :=
      ModuleCat.additive_extendScalars _
    obtain ⟨_, _, _⟩ := extendScalars_exact_of_flat α (RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat L (Submonoid.powers (Pi.single i (1 : S i) : C))))
    obtain ⟨iso⟩ := nonempty_extendScalars_iso_of_comp_eq ψ α (φ i) η.toRingHom
      (RingHom.ext fun a ↦ (RingHom.congr_fun hη (ψ a)).symm) M
    exact ((isPseudoCoherentFrom_extendScalars_of_ringEquiv η _ m (h i)).of_iso
      (DerivedCategory.Q.mapIso iso).symm).of_iso
        ((ModuleCat.extendScalars.{u, u, u} α).mapDerivedCategoryFactors.app N).symm
  exact (isPseudoCoherentFrom_and_isPseudoCoherent_of_faithfullyFlat_baseChange.{u, u, u}
    ψ hff M m).1 key

/-- For a morphism `g : Z ⟶ T` of affine schemes, the map on spectra given by `Γ(T) → Γ(Z)` sends
the point of `y` to that of `g(y)`. -/
private theorem comap_appTop_isoSpec_hom {Z T : Scheme.{u}} [IsAffine Z] [IsAffine T] (g : Z ⟶ T)
    (y : Z) : PrimeSpectrum.comap g.appTop.hom (Z.isoSpec.hom y) = T.isoSpec.hom (g y) := by
  rw [← Spec.map_apply]
  exact
    congrArg (fun q : Z ⟶ Spec Γ(T, ⊤) ↦ q y) (Scheme.isoSpec_hom_naturality g)

/-- For a finite jointly surjective family of flat morphisms `Z_i ⟶ T` of affine schemes, the ring
map `Γ(T) → ∏ Γ(Z_i)` is faithfully flat. -/
@[sga "3 VIB 11.9.1" "partial"]
public theorem faithfullyFlat_pi_of_affine_cover {T : Scheme.{u}} [IsAffine T] {k : ℕ}
    (Z : Fin k → Scheme.{u}) [∀ i, IsAffine (Z i)] (g : ∀ i, Z i ⟶ T)
    (hflat : ∀ i, Flat (g i)) (hcover : ∀ x : T, ∃ i, ∃ y : Z i, g i y = x) :
    (RingHom.pi fun i ↦ (g i).appTop.hom).FaithfullyFlat := by
  classical
  let A : Type u := Γ(T, ⊤)
  let B : Fin k → Type u := fun i ↦ Γ(Z i, ⊤)
  let φi : ∀ i, A →+* B i := fun i ↦ (g i).appTop.hom
  let φ : A →+* (∀ i, B i) := RingHom.pi φi
  let _ : ∀ i, Algebra A (B i) := fun i ↦ (φi i).toAlgebra
  let _ : Algebra A (∀ i, B i) := φ.toAlgebra
  have hflatComp : ∀ i, Module.Flat A (B i) := by
    intro i
    have happ : RingHom.Flat (φi i) := by
      simpa [φi, A, B] using (g i).flat_appTop
    exact RingHom.flat_algebraMap_iff.mp happ
  have hflatPi : Module.Flat A (∀ i, B i) := by
    have _ : Module.Flat A (Π₀ i, B i) := Module.Flat.dfinsupp_iff.mpr hflatComp
    exact Module.Flat.of_linearEquiv
      (DFinsupp.linearEquivFunOnFintype (R := A) (M := B)).symm
  have hsurj : Function.Surjective (PrimeSpectrum.comap φ) := by
    intro p
    obtain ⟨i, y, hy⟩ := hcover (T.isoSpec.inv p)
    let qi : PrimeSpectrum (B i) := (Z i).isoSpec.hom y
    refine ⟨PrimeSpectrum.comap (Pi.evalRingHom B i) qi, ?_⟩
    have hcmp : (Pi.evalRingHom B i).comp φ = φi i := RingHom.ext fun _ ↦ rfl
    have hpoint : PrimeSpectrum.comap (φi i) qi = p :=
      (comap_appTop_isoSpec_hom (g i) y).trans ((congrArg T.isoSpec.hom hy).trans
        (congrArg (fun q : Spec Γ(T, ⊤) ⟶ Spec Γ(T, ⊤) ↦ q p) T.isoSpec.inv_hom_id))
    rw [← hpoint, ← hcmp]
    exact (congrFun (PrimeSpectrum.comap_comp φ (Pi.evalRingHom B i)) qi).symm
  exact (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective (f := φ)).2
    ⟨RingHom.flat_algebraMap_iff.mpr hflatPi, hsurj⟩

end Pi

/-! ### The affine case at the complex level -/

section Affine

attribute [local instance 2000] _root_.HasDerivedCategory.standard

/-- Let `R → S_i` be finitely many ring maps such that `R → ∏ S_i` is faithfully flat, and `M` a
complex of `R`-modules. If the complexes associated with `M ⊗_R S_i` are `m`-pseudo-coherent, then
so is the complex associated with `M`. -/
@[sga "6 III 1.1.3" "special case"]
public theorem isPseudoCoherentComplexFrom_tilde_of_faithfullyFlat_pi {R : CommRingCat.{u}}
    {n : ℕ} {S : Fin n → CommRingCat.{u}} (φ : ∀ i, R ⟶ S i)
    (hff : (RingHom.pi fun i ↦ (φ i).hom).FaithfullyFlat)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) (m : ℤ)
    (h : ∀ i, IsPseudoCoherentComplexFrom (X := (Spec (S i)).toRingedSpace)
      (((tilde.functor (S i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ModuleCat.extendScalars.{u, u, u} (φ i).hom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M)) m) :
    IsPseudoCoherentComplexFrom (X := (Spec R).toRingedSpace)
      (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) m :=
  (isPseudoCoherentComplexFrom_tilde_iff M m).mpr
    (isPseudoCoherentFrom_of_faithfullyFlat_pi (S := fun i ↦ (S i : Type u))
      (fun i ↦ (φ i).hom) hff M m
      fun i ↦ (isPseudoCoherentComplexFrom_tilde_iff _ m).mp (h i))

end Affine

/-! ### Derived pullback -/

section Free

variable {X Y Z W : RingedSpace.{u, u}}

/-- Derived pullback along a flat morphism of ringed spaces preserves `m`-pseudo-coherence. -/
public theorem isPseudoCoherentFrom_derivedPullback_of_isFlat (f : X ⟶ Y)
    (hf : AlgebraicGeometry.IsFlat f) (E : DerivedCategory (StrictlyPerfect.OXMod.{u, u} Y))
    (m : ℤ) (hE : IsPseudoCoherentFrom E m) :
    IsPseudoCoherentFrom ((derivedPullback f).obj E) m := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hE
  exact ⟨_, isPseudoCoherentComplexFrom_modulePullback_of_isFlat f hf K m hK,
    ⟨(derivedPullbackQIso f hf K).symm ≪≫ (derivedPullback f).mapIso e⟩⟩

/-- Derived pullback along the identity is the identity. -/
public def derivedPullbackIdIso (Y : RingedSpace.{u, u}) :
    derivedPullback (𝟙 Y) ≅ 𝟭 (DerivedCategory (StrictlyPerfect.OXMod.{u, u} Y)) :=
  have _ : PreservesFiniteLimits (modulePullback (𝟙 Y)) :=
    preservesFiniteLimits_of_natIso (RingedSpaceModuleAdjunction.modulePullbackId Y).symm
  have _ : PreservesFiniteColimits (modulePullback (𝟙 Y)) :=
    preservesFiniteColimits_modulePullback (𝟙 Y)
  AlgebraicGeometry.SpecField.derivedPullbackMapDerivedIso (𝟙 Y) ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
      (RingedSpaceModuleAdjunction.modulePullbackId Y) ≪≫
    DCAG.Homology.mapDerivedCategoryIdIso (C₁ := _)

/-- For a commutative square `p ≫ a = q ≫ b`, the isomorphism `Lp^*(La^*E) ≅ Lq^*(Lb^*E)`. -/
public def derivedPullbackCommSquareIso (p : W ⟶ Y) (q : W ⟶ Z) (a : Y ⟶ X)
    (b : Z ⟶ X) (hsq : p ≫ a = q ≫ b) (E : DerivedCategory (StrictlyPerfect.OXMod.{u, u} X)) :
    (derivedPullback p).obj ((derivedPullback a).obj E) ≅
      (derivedPullback q).obj ((derivedPullback b).obj E) :=
  (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical p a).app E ≪≫
    eqToIso (congrArg (fun k : W ⟶ X ↦ (derivedPullback k).obj E) hsq) ≪≫
    ((DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical q b).app E).symm

end Free

/-! ### Pullback along an isomorphism of schemes -/

section Iso

variable {X Y : Scheme.{u}}

/-- For an isomorphism `e` of schemes, the isomorphism `L(e⁻¹)^*(Le^*E) ≅ E`. -/
public def derivedPullbackInvHomIso (e : X ≅ Y)
    (E : DerivedCategory (StrictlyPerfect.OXMod.{u, u} Y.toRingedSpace)) :
    (derivedPullback e.inv.toLRSHom.toShHom).obj
      ((derivedPullback e.hom.toLRSHom.toShHom).obj E) ≅ E :=
  have he : e.inv.toLRSHom.toShHom ≫ e.hom.toLRSHom.toShHom = 𝟙 Y.toRingedSpace :=
    congrArg (fun q : Y ⟶ Y ↦ q.toLRSHom.toShHom) e.inv_hom_id
  (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical e.inv.toLRSHom.toShHom
      e.hom.toLRSHom.toShHom).app E ≪≫
    eqToIso (congrArg (fun q : Y.toRingedSpace ⟶ Y.toRingedSpace ↦
      (derivedPullback q).obj E) he) ≪≫ (derivedPullbackIdIso Y.toRingedSpace).app E

/-- For an isomorphism `e` of schemes, `E` is `m`-pseudo-coherent if `Le^*E` is. -/
public theorem isPseudoCoherentFrom_of_derivedPullback_iso (e : X ≅ Y)
    (E : DerivedCategory (StrictlyPerfect.OXMod.{u, u} Y.toRingedSpace)) (m : ℤ)
    (h : IsPseudoCoherentFrom ((derivedPullback e.hom.toLRSHom.toShHom).obj E) m) :
    IsPseudoCoherentFrom E m :=
  (isPseudoCoherentFrom_derivedPullback_of_isFlat e.inv.toLRSHom.toShHom
    (DCAG.Cohomology.PseudoCoherence.FlatDescent.isFlat_toShHom e.inv) _ m h).of_iso
      (derivedPullbackInvHomIso e E)

end Iso

/-! ### The affine case at the level of objects -/

section AffineObjects

/-- The functor sending a complex of `R`-modules to the associated complex of `𝒪_{Spec R}`-modules.
-/
public abbrev tildeCochainComplex (R : CommRingCat.{u}) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤
      CochainComplex (StrictlyPerfect.OXMod.{u, u} (Spec R).toRingedSpace) ℤ :=
  (tilde.functor R : ModuleCat.{u} R ⥤
      StrictlyPerfect.OXMod.{u, u} (Spec R).toRingedSpace).mapHomologicalComplex
    (ComplexShape.up ℤ)

/-- For a flat ring map `R → S`, the morphism `Spec S ⟶ Spec R` is flat as a morphism of ringed
spaces. -/
@[ega "III 1.4.15.5" "Second assertion"]
public theorem isFlat_toShHom_specMap {R S : CommRingCat.{u}} (φ : R ⟶ S) (hφ : φ.hom.Flat) :
    AlgebraicGeometry.IsFlat (Spec.map φ).toLRSHom.toShHom :=
  have _ : Flat (Spec.map φ) := AlgebraicGeometry.Flat.SpecMap_iff.mpr hφ
  DCAG.Cohomology.PseudoCoherence.FlatDescent.isFlat_toShHom (Spec.map φ)

/-- Every object of `D_QCoh(𝒪_{Spec R})` is represented by the complex associated with a complex of
`R`-modules ([Stacks, Tag 06Z0]). -/
public theorem exists_iso_Q_tildeCochainComplex (R : CommRingCat.{u})
    (E : DerivedCategory (StrictlyPerfect.OXMod.{u, u} (Spec R).toRingedSpace))
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (StrictlyPerfect.OXMod.{u, u} (Spec R).toRingedSpace) i).obj E).IsQuasicoherent) :
    ∃ M : CochainComplex (ModuleCat.{u} R) ℤ,
      Nonempty ((DerivedCategory.Q
        (C := StrictlyPerfect.OXMod.{u, u} (Spec R).toRingedSpace)).obj
          ((tildeCochainComplex R).obj M) ≅ E) := by
  obtain ⟨N, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := derivedTilde R)
    (⟨E, hE⟩ : DCAG.Duality.quasiCoherentDerivedCategory (Spec R))
  exact ⟨DerivedCategory.Q.objPreimage N, ⟨((tilde.functor R).mapDerivedCategoryFactors.app
      (DerivedCategory.Q.objPreimage N)).symm ≪≫
    (tilde.functor R).mapDerivedCategory.mapIso (DerivedCategory.Q.objObjPreimageIso N) ≪≫
    ((derivedTildeCompι R).app N).symm ≪≫
    (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).ι.mapIso e⟩⟩

/-- Let `R → S_i` be finitely many flat ring maps such that `R → ∏ S_i` is faithfully flat. An
object of `D_QCoh(𝒪_{Spec R})` is `m`-pseudo-coherent if all its derived pullbacks to `Spec S_i`
are. -/
public theorem isPseudoCoherentFrom_of_faithfullyFlat_pi_spec {R : CommRingCat.{u}} {n : ℕ}
    {S : Fin n → CommRingCat.{u}} (φ : ∀ i, R ⟶ S i)
    (hff : (RingHom.pi fun i ↦ (φ i).hom).FaithfullyFlat) (hflat : ∀ i, (φ i).hom.Flat)
    (E : DerivedCategory (StrictlyPerfect.OXMod.{u, u} (Spec R).toRingedSpace))
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (StrictlyPerfect.OXMod.{u, u} (Spec R).toRingedSpace) i).obj E).IsQuasicoherent) (m : ℤ)
    (h : ∀ i, IsPseudoCoherentFrom
      ((derivedPullback (Spec.map (φ i)).toLRSHom.toShHom).obj E) m) :
    IsPseudoCoherentFrom E m := by
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_Q_tildeCochainComplex R E hE
  refine ⟨(tildeCochainComplex R).obj M, ?_, ⟨e⟩⟩
  refine isPseudoCoherentComplexFrom_tilde_of_faithfullyFlat_pi φ hff M m fun i ↦ ?_
  exact isPseudoCoherentComplexFrom_of_isoComplex m
    ((isPseudoCoherentFrom_Q_obj_iff _ m).mp
      (((h i).of_iso ((derivedPullback (Spec.map (φ i)).toLRSHom.toShHom).mapIso e).symm).of_iso
        (derivedPullbackQIso (Spec.map (φ i)).toLRSHom.toShHom
          (isFlat_toShHom_specMap (φ i) (hflat i)) ((tildeCochainComplex R).obj M))))
    ((AlgebraicGeometry.tildePullbackComplexIso R (S i) (φ i)).app M)

end AffineObjects

/-! ### The fpqc refinement over an affine open -/

section Refinement

/-- Let `{f_i : Y_i ⟶ X}` be an fpqc covering. Every point of `X` has an affine open neighbourhood
that is the union of the images of finitely many affine opens of the `Y_i`. -/
public theorem exists_affineOpen_affine_images_cover {X : Scheme.{u}} {I : Type v}
    (Y : I → Scheme.{u}) (f : ∀ i, Y i ⟶ X)
    (hf : Presieve.ofArrows Y f ∈ Scheme.fpqcPrecoverage X) (x : X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∃ (n : ℕ) (a : Fin n → I)
      (V : ∀ j, (Y (a j)).Opens), (∀ j, IsAffineOpen (V j)) ∧
        ⋃ j, f (a j) '' (V j : Set (Y (a j))) = (U : Set X) := by
  obtain ⟨-, A, U, hUaff, hUcover, hfin⟩ :=
    (AlgebraicGeometry.mem_fpqcPrecoverage_iff_exists_affine_open_cover f).mp hf
  obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ a, (U a : Set X) by simp [hUcover])
  obtain ⟨n, i, V, hVc, hEq⟩ := hfin a
  have hcov : IsCompactOpenCovered (fun k ↦ (f k).base) (U a : Set X) :=
    IsCompactOpenCovered.of_finite i V hVc hEq
  obtain ⟨n', a', W, hWb, hWcov⟩ := hcov.exists_mem_of_isBasis
    (fun j ↦ (Y j).isBasis_affineOpens) (fun _ _ hW ↦ hW.isCompact)
  exact ⟨U a, hUaff a, hxa, n', a', W, hWb, hWcov⟩

end Refinement

/-! ### Descent -/

section Main

/-- The members of an fpqc covering are flat. -/
public theorem flat_of_mem_fpqcPrecoverage {X : Scheme.{u}} {I : Type v} (Y : I → Scheme.{u})
    (f : ∀ i, Y i ⟶ X) (hf : Presieve.ofArrows Y f ∈ Scheme.fpqcPrecoverage X) (i : I) :
    Flat (f i) :=
  (AlgebraicGeometry.mem_fpqcPrecoverage_iff_affine_finite_support f).mp hf |>.1 i

/-- Let `g_j : V_j ⟶ U` be finitely many flat morphisms of affine schemes whose images cover `U`. A
complex `E` on `U` with quasi-coherent cohomology is `m`-pseudo-coherent if all `Lg_j^*E` are. -/
private lemma isPseudoCoherentFrom_of_flat_affine_cover {U : Scheme.{u}} [IsAffine U] {n : ℕ}
    (V : Fin n → Scheme.{u}) [∀ j, IsAffine (V j)] (g : ∀ j, V j ⟶ U) [∀ j, Flat (g j)]
    (hg : ∀ y : U, ∃ j, ∃ z : V j, g j z = y)
    (E : DerivedCategory (StrictlyPerfect.OXMod.{u, u} U.toRingedSpace))
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (StrictlyPerfect.OXMod.{u, u} U.toRingedSpace) i).obj E).IsQuasicoherent) (m : ℤ)
    (h : ∀ j, IsPseudoCoherentFrom ((derivedPullback (g j).toLRSHom.toShHom).obj E) m) :
    IsPseudoCoherentFrom E m := by
  refine isPseudoCoherentFrom_of_derivedPullback_iso U.isoSpec.symm _ m ?_
  refine isPseudoCoherentFrom_of_faithfullyFlat_pi_spec (fun j ↦ (g j).appTop)
    (faithfullyFlat_pi_of_affine_cover V g (fun _ ↦ inferInstance) hg)
    (fun j ↦ Scheme.Hom.flat_appTop _) _
    (fun i ↦ DCAG.Duality.isQuasicoherent_homology_derivedPullback' U.isoSpec.inv ⟨_, hE⟩ i) m
    fun j ↦ ?_
  have hsq := congrArg (fun q : Spec Γ(V j, ⊤) ⟶ U ↦ q.toLRSHom.toShHom)
    (Scheme.isoSpec_inv_naturality (g j))
  exact (isPseudoCoherentFrom_derivedPullback_of_isFlat (V j).isoSpec.inv.toLRSHom.toShHom
    (DCAG.Cohomology.PseudoCoherence.FlatDescent.isFlat_toShHom _) _ m
    (h j)).of_iso (derivedPullbackCommSquareIso _ _ _ _ hsq _).symm

/-- The restriction to an open subscheme of an object of `D_QCoh(𝒪_X)` has quasi-coherent
cohomology. -/
private lemma isQuasicoherent_homology_derivedRestrictModules {X : Scheme.{u}} (U : X.Opens)
    (E : DCAG.Duality.quasiCoherentDerivedCategory X) (i : ℤ) :
    ((DerivedCategory.homologyFunctor
      (StrictlyPerfect.OXMod.{u, u} (X.toRingedSpace.restrict U.isOpenEmbedding)) i).obj
        ((derivedRestrictModules X.toRingedSpace U).obj E.obj)).IsQuasicoherent := by
  have hres : (((restrictModules.{u, u} X.toRingedSpace U).obj
      ((DerivedCategory.homologyFunctor
        (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace) i).obj E.obj))).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso
      ((restrictModulesIsoRestrictFunctor X U).app _).symm
      (@Scheme.Modules.isQuasicoherent_restrictFunctor U.toScheme X U.ι inferInstance
        ((DerivedCategory.homologyFunctor X.Modules i).obj E.obj) (E.property i))
  exact (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso
    ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
      (restrictModules.{u, u} X.toRingedSpace U) i).app E.obj).symm hres

/-- If `U` is the union of the images `f_j(V_j)`, then the restrictions `V_j ⟶ U` of the `f_j` are
jointly surjective. -/
private lemma exists_resLE_apply_eq {X : Scheme.{u}} {J : Type*} {Y : J → Scheme.{u}}
    (f : ∀ j, Y j ⟶ X) (U : X.Opens) (V : ∀ j, (Y j).Opens)
    (hV : ⋃ j, f j '' (V j : Set (Y j)) = (U : Set X)) (hVU : ∀ j, V j ≤ f j ⁻¹ᵁ U)
    (y : U.toScheme) : ∃ j, ∃ z : (V j).toScheme, (f j).resLE U (V j) (hVU j) z = y := by
  have hy : U.ι y ∈ ⋃ j, f j '' (V j : Set (Y j)) := hV ▸ y.2
  obtain ⟨j, z, hz, hzy⟩ := Set.mem_iUnion.mp hy
  refine ⟨j, ⟨z, hz⟩, Subtype.ext ?_⟩
  change ((f j).resLE U (V j) (hVU j) ≫ U.ι) ⟨z, hz⟩ = U.ι y
  rw [Scheme.Hom.resLE_comp_ι]
  exact hzy

/-- Let `{f_i : Y_i ⟶ X}` be an fpqc covering of schemes. An object `E` of `D_QCoh(𝒪_X)` is
`m`-pseudo-coherent if and only if all `Lf_i^*E` are. -/
@[stacks 09UE, stacks 09UF "for objects with quasi-coherent cohomology"]
public theorem isPseudoCoherentFrom_iff_forall_fpqc {X : Scheme.{u}} {I : Type v}
    (Y : I → Scheme.{u}) (f : ∀ i, Y i ⟶ X)
    (hf : Presieve.ofArrows Y f ∈ Scheme.fpqcPrecoverage X)
    (E : DCAG.Duality.quasiCoherentDerivedCategory X) (m : ℤ) :
    IsPseudoCoherentFrom E.obj m ↔
      ∀ i : I, IsPseudoCoherentFrom
        ((DCAG.Duality.quasiCoherentDerivedPullback' (f i)).obj E).obj m := by
  have hflat : ∀ i, Flat (f i) := flat_of_mem_fpqcPrecoverage Y f hf
  refine ⟨fun hE i ↦ isPseudoCoherentFrom_derivedPullback_of_isFlat (f i).toLRSHom.toShHom
    (DCAG.Cohomology.PseudoCoherence.FlatDescent.isFlat_toShHom (f i)) E.obj m hE, fun hEi ↦
    isPseudoCoherentFrom_of_local_restrict E.obj m fun x ↦ ?_⟩
  obtain ⟨U, hU, hxU, n, a, V, hV, hVcov⟩ := exists_affineOpen_affine_images_cover Y f hf x
  have : IsAffine U.toScheme := hU
  have : ∀ j, IsAffine (V j).toScheme := hV
  have hVU : ∀ j, V j ≤ f (a j) ⁻¹ᵁ U := fun j y hy ↦
    hVcov.subset (Set.mem_iUnion.mpr ⟨j, y, hy, rfl⟩)
  refine ⟨U, hxU, isPseudoCoherentFrom_of_flat_affine_cover (fun j ↦ (V j).toScheme)
    (fun j ↦ (f (a j)).resLE U (V j) (hVU j))
    (exists_resLE_apply_eq (fun j ↦ f (a j)) U V hVcov hVU) _
    (isQuasicoherent_homology_derivedRestrictModules U E) m fun j ↦ ?_⟩
  exact (isPseudoCoherentFrom_derivedRestrictModules
    ((derivedPullback (f (a j)).toLRSHom.toShHom).obj E.obj) m (hEi (a j)) (V j)).of_iso
    (derivedPullbackRestrictIso (f (a j)).toLRSHom.toShHom
      (DCAG.Cohomology.PseudoCoherence.FlatDescent.isFlat_toShHom (f (a j))) U (V j)
      ((f (a j)).resLE U (V j) (hVU j)).toLRSHom.toShHom
      (DCAG.Cohomology.PseudoCoherence.FlatDescent.isFlat_toShHom _)
      (DCAG.Cohomology.PseudoCoherence.FlatDescent.resLE_square (f (a j)) U (V j) (hVU j))
      E.obj).symm

end Main

end DCAG.Cohomology.PseudoCoherence.FpqcDescent

end
