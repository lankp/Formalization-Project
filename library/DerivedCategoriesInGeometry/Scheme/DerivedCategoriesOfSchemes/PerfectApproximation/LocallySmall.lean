/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PerfectApproximation/LocallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineConservative
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Defs
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.MoreOnAlgebra.DerivedCategory.PerfectApproximation

/-!
# Approximation by perfect complexes in the locally small derived category

Approximation by perfect complexes is defined with the standard model of `D(𝒪_X)`. This module
states it with the locally small model `AlgebraicGeometry.Scheme.Modules.hasDerivedCategory`. The
two models have the same objects, and the equivalence `DCAG.Injectives.grothendieckModelEquiv` is
the identity on them.

## Main results

* `AlgebraicGeometry.PerfectApproximation.isPerfect_standard_iff`,
  `AlgebraicGeometry.PerfectApproximation.isPseudoCoherentFrom_standard_iff`: an object is perfect,
  or `m`-pseudo-coherent, in one model if and only if it is in the other.
* `AlgebraicGeometry.PerfectApproximation.isQuasicoherent_homology_standard_iff`,
  `AlgebraicGeometry.PerfectApproximation.isZero_stalk_homology_standard_iff`: the same for
  quasi-coherent cohomology sheaves and for vanishing stalks of them.
* `AlgebraicGeometry.PerfectApproximation.hasApproximationByPerfectComplexes_iff_locallySmall`:
  approximation by perfect complexes in the locally small model.

## References

* [Stacks, Tag 08EM](https://stacks.math.columbia.edu/tag/08EM)
* [Stacks, Tag 08EN](https://stacks.math.columbia.edu/tag/08EN)
-/

-- The locally small models of the derived categories.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.PerfectApproximation

variable {X : Scheme.{u}}

/-- The standard model of `D(𝒪_X)`. -/
abbrev standardModel (X : Scheme.{u}) : HasDerivedCategory.{u + 1} X.Modules :=
  HasDerivedCategory.standard X.Modules

/-- The cohomology sheaves of an object of `D(𝒪_X)` in the two models are isomorphic. -/
def homologyStandardIso (E : DerivedCategory X.Modules) (i : ℤ) :
    (DerivedCategory.homologyFunctor X.Modules i).obj E ≅
      (@DerivedCategory.homologyFunctor X.Modules _ _ (standardModel X) i).obj E :=
  (DCAG.Duality.homologyFunctorModelIso X.Modules i).app E

/-- The isomorphism `homologyStandardIso` is natural. -/
theorem homologyStandardIso_naturality {P E : DerivedCategory X.Modules}
    (α : @Quiver.Hom (@DerivedCategory X.Modules _ _ (standardModel X)) _ P E) (i : ℤ) :
    (DerivedCategory.homologyFunctor X.Modules i).map
        ((DCAG.Injectives.grothendieckModelEquiv X.Modules).functor.map α) ≫
      (homologyStandardIso E i).hom =
      (homologyStandardIso P i).hom ≫
        (@DerivedCategory.homologyFunctor X.Modules _ _ (standardModel X) i).map α :=
  (DCAG.Duality.homologyFunctorModelIso X.Modules i).hom.naturality α

/-- The maps that a morphism induces on `Hⁱ` in the two models are isomorphic as arrows. -/
def homologyMapStandardArrowIso {P E : DerivedCategory X.Modules}
    (α : @Quiver.Hom (@DerivedCategory X.Modules _ _ (standardModel X)) _ P E) (i : ℤ) :
    Arrow.mk ((DerivedCategory.homologyFunctor X.Modules i).map
        ((DCAG.Injectives.grothendieckModelEquiv X.Modules).functor.map α)) ≅
      Arrow.mk ((@DerivedCategory.homologyFunctor X.Modules _ _ (standardModel X) i).map α) :=
  Arrow.isoMk (homologyStandardIso P i) (homologyStandardIso E i)
    (homologyStandardIso_naturality α i).symm

/-- A morphism is an isomorphism on `Hⁱ` in one model if and only if it is in the other. -/
theorem isIso_homology_map_standard_iff {P E : DerivedCategory X.Modules}
    (α : @Quiver.Hom (@DerivedCategory X.Modules _ _ (standardModel X)) _ P E) (i : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor X.Modules i).map
        ((DCAG.Injectives.grothendieckModelEquiv X.Modules).functor.map α)) ↔
      IsIso ((@DerivedCategory.homologyFunctor X.Modules _ _ (standardModel X) i).map α) :=
  (MorphismProperty.isomorphisms _).arrow_mk_iso_iff (homologyMapStandardArrowIso α i)

/-- A morphism is an epimorphism on `Hⁱ` in one model if and only if it is in the other. -/
theorem epi_homology_map_standard_iff {P E : DerivedCategory X.Modules}
    (α : @Quiver.Hom (@DerivedCategory X.Modules _ _ (standardModel X)) _ P E) (i : ℤ) :
    Epi ((DerivedCategory.homologyFunctor X.Modules i).map
        ((DCAG.Injectives.grothendieckModelEquiv X.Modules).functor.map α)) ↔
      Epi ((@DerivedCategory.homologyFunctor X.Modules _ _ (standardModel X) i).map α) :=
  (MorphismProperty.epimorphisms _).arrow_mk_iso_iff (homologyMapStandardArrowIso α i)

/-- An object is represented by a complex with the property `p` in one model if and only if it is in
the other. -/
private theorem exists_complex_standard_iff (p : CochainComplex X.Modules ℤ → Prop)
    (K : DerivedCategory X.Modules) :
    (∃ E, p E ∧ Nonempty ((@DerivedCategory.Q X.Modules _ _ (standardModel X)).obj E ≅ K)) ↔
      ∃ E, p E ∧ Nonempty (DerivedCategory.Q.obj E ≅ K) := by
  constructor
  · rintro ⟨E, hE, ⟨e⟩⟩
    exact ⟨E, hE, ⟨(DCAG.Injectives.grothendieckModelEquiv X.Modules).functor.mapIso e⟩⟩
  · rintro ⟨E, hE, ⟨e⟩⟩
    exact ⟨E, hE, ⟨(DCAG.Injectives.grothendieckModelEquiv X.Modules).inverse.mapIso e⟩⟩

/-- An object is perfect in one model if and only if it is in the other. -/
theorem isPerfect_standard_iff (K : DerivedCategory X.Modules) :
    @DCAG.Cohomology.PerfectComplexes.IsPerfect X.toRingedSpace (standardModel X) K ↔
      DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K := by
  exact exists_complex_standard_iff _ K

/-- An object is `m`-pseudo-coherent in one model if and only if it is in the other. -/
theorem isPseudoCoherentFrom_standard_iff (K : DerivedCategory X.Modules) (m : ℤ) :
    @RingedSpace.IsPseudoCoherentFrom X.toRingedSpace (standardModel X) K m ↔
      RingedSpace.IsPseudoCoherentFrom (X := X.toRingedSpace) K m := by
  exact exists_complex_standard_iff _ K

/-- An object is pseudo-coherent in one model if and only if it is in the other. -/
theorem isPseudoCoherent_standard_iff (K : DerivedCategory X.Modules) :
    @RingedSpace.IsPseudoCoherent X.toRingedSpace (standardModel X) K ↔
      RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) K := by
  exact exists_complex_standard_iff _ K

/-- The sheaf `Hⁱ(K)` is zero in one model if and only if it is in the other. -/
theorem isZero_homology_standard_iff (K : DerivedCategory X.Modules) (i : ℤ) :
    IsZero ((@DerivedCategory.homologyFunctor X.Modules _ _ (standardModel X) i).obj K) ↔
      IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj K) :=
  ⟨fun h ↦ h.of_iso (homologyStandardIso K i), fun h ↦ h.of_iso (homologyStandardIso K i).symm⟩

/-- The sheaf `Hⁱ(K)` is quasi-coherent in one model if and only if it is in the other. -/
theorem isQuasicoherent_homology_standard_iff (K : DerivedCategory X.Modules) (i : ℤ) :
    ((@DerivedCategory.homologyFunctor X.Modules _ _ (standardModel X) i).obj K).IsQuasicoherent ↔
      ((DerivedCategory.homologyFunctor X.Modules i).obj K).IsQuasicoherent :=
  ⟨fun h ↦ (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (homologyStandardIso K i).symm h,
    fun h ↦ (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (homologyStandardIso K i) h⟩

/-- The stalk of `Hⁱ(K)` at `x` is zero in one model if and only if it is in the other. -/
theorem isZero_stalk_homology_standard_iff (K : DerivedCategory X.Modules) (i : ℤ) (x : X) :
    IsZero (TopCat.Presheaf.stalk (X := X)
        (((@DerivedCategory.homologyFunctor X.Modules _ _ (standardModel X) i).obj
          K).val.presheaf) x) ↔
      IsZero (TopCat.Presheaf.stalk (X := X)
        (((DerivedCategory.homologyFunctor X.Modules i).obj K).val.presheaf) x) := by
  have e := (Scheme.Modules.toPresheaf X ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso (homologyStandardIso K i)
  exact ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Approximation holds for `(T, E, m)` if and only if there are a perfect object `P` of the locally
small model of `D(𝒪_X)` whose cohomology sheaves have zero stalks outside `T`, and a morphism
`P ⟶ E` that approximates `E` from the degree `m`. -/
theorem hasPerfectApproximation_iff_locallySmall (T : Set X) (E : DerivedCategory X.Modules)
    (m : ℤ) :
    HasPerfectApproximation X T E m ↔
      ∃ P : DerivedCategory X.Modules,
        DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) P ∧
          (∀ (i : ℤ) (x : X), x ∉ T → IsZero (TopCat.Presheaf.stalk (X := X)
            (((DerivedCategory.homologyFunctor X.Modules i).obj P).val.presheaf) x)) ∧
          ∃ α : P ⟶ E, DerivedCategory.ApproximatesFrom α m := by
  let F := (DCAG.Injectives.grothendieckModelEquiv X.Modules).functor
  let G := (DCAG.Injectives.grothendieckModelEquiv X.Modules).inverse
  have hFG : ∀ {P : DerivedCategory X.Modules} (α : P ⟶ E), F.map (G.map α) = α := fun α ↦
    Equiv.apply_symm_apply _ α
  constructor
  · rintro ⟨P, hP, hsupp, β, hiso, hepi⟩
    refine ⟨P, (isPerfect_standard_iff P).1 hP,
      fun i x hx ↦ (isZero_stalk_homology_standard_iff P i x).1 (hsupp i x hx),
      F.map β, fun i hi ↦ (isIso_homology_map_standard_iff β i).2 (hiso i hi),
      (epi_homology_map_standard_iff β m).2 hepi⟩
  · rintro ⟨P, hP, hsupp, α, hiso, hepi⟩
    refine ⟨P, (isPerfect_standard_iff P).2 hP,
      fun i x hx ↦ (isZero_stalk_homology_standard_iff P i x).2 (hsupp i x hx),
      G.map α, fun i hi ↦ (isIso_homology_map_standard_iff (G.map α) i).1 ?_,
      (epi_homology_map_standard_iff (G.map α) m).1 ?_⟩
    · rw [hFG α]
      exact hiso i hi
    · rw [hFG α]
      exact hepi

/-- Approximation by perfect complexes on `X`, stated in the locally small model of `D(𝒪_X)`. -/
theorem hasApproximationByPerfectComplexes_iff_locallySmall (X : Scheme.{u}) :
    HasApproximationByPerfectComplexes X ↔
      ∀ T : Set X, IsClosed T → IsRetrocompact Tᶜ → ∃ r : ℤ,
        ∀ (E : DerivedCategory X.Modules) (m : ℤ),
          (∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent) →
          RingedSpace.IsPseudoCoherentFrom (X := X.toRingedSpace) E (m - r) →
          (∀ (i : ℤ) (x : X), m - r ≤ i → x ∉ T →
            IsZero (TopCat.Presheaf.stalk (X := X)
              (((DerivedCategory.homologyFunctor X.Modules i).obj E).val.presheaf) x)) →
          ∃ P : DerivedCategory X.Modules,
            DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) P ∧
              (∀ (i : ℤ) (x : X), x ∉ T → IsZero (TopCat.Presheaf.stalk (X := X)
                (((DerivedCategory.homologyFunctor X.Modules i).obj P).val.presheaf) x)) ∧
              ∃ α : P ⟶ E, DerivedCategory.ApproximatesFrom α m := by
  constructor
  · intro h T hT hTc
    obtain ⟨r, hr⟩ := h T hT hTc
    exact ⟨r, fun E m hqc hpc hsupp ↦ (hasPerfectApproximation_iff_locallySmall T E m).1
      (hr E m (fun i ↦ (isQuasicoherent_homology_standard_iff E i).2 (hqc i))
        ((isPseudoCoherentFrom_standard_iff E (m - r)).2 hpc)
        fun i x hi hx ↦ (isZero_stalk_homology_standard_iff E i x).2 (hsupp i x hi hx))⟩
  · intro h T hT hTc
    obtain ⟨r, hr⟩ := h T hT hTc
    exact ⟨r, fun E m hqc hpc hsupp ↦ (hasPerfectApproximation_iff_locallySmall T E m).2
      (hr E m (fun i ↦ (isQuasicoherent_homology_standard_iff E i).1 (hqc i))
        ((isPseudoCoherentFrom_standard_iff E (m - r)).1 hpc)
        fun i x hi hx ↦ (isZero_stalk_homology_standard_iff E i x).1 (hsupp i x hi hx))⟩

end AlgebraicGeometry.PerfectApproximation
