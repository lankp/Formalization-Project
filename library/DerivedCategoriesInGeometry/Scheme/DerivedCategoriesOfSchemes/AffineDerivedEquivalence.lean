/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineDerivedEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTilde
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TildeFactorization
public import Preliminaries.DerivedCategories.AdjointsForExactFunctors
public import SchemeTheory.CohomologyOfSchemes.AffineVanishingQuasicoherentComplex

/-!
# The derived category of quasi-coherent modules on an affine scheme

Let `R` be a commutative ring. The functor `D(R) ⥤ D_QCoh(𝒪_{Spec R})` induced by `M ↦ M̃` is an
equivalence with quasi-inverse `RΓ(Spec R, -)`, and `D(QCoh(𝒪_{Spec R})) ⥤ D_QCoh(𝒪_{Spec R})` is an
equivalence [Stacks, Tag 06Z0].

## Main definitions

* `AlgebraicGeometry.derivedTildeQuasicoherentAdjunction`: the adjunction between the two functors.
* `AlgebraicGeometry.tildeMapDerivedCategoryFullyFaithful`: `D(R) ⥤ D(𝒪_{Spec R})` is fully
  faithful.

## Main results

* `AlgebraicGeometry.derivedTilde_isEquivalence`: `D(R) ⥤ D_QCoh(𝒪_{Spec R})` is an equivalence.
* `AlgebraicGeometry.isIso_derivedTildeGlobalSectionsAdjunction_unit` and
  `AlgebraicGeometry.isIso_derivedTildeGlobalSectionsAdjunction_counit_app`: unit and counit are
  invertible.
* `AlgebraicGeometry.exists_iso_tilde_mapDerivedCategory`: a complex with quasi-coherent cohomology
  comes from `D(R)`.
* `DCAG.DerivedQCoh.derivedQuasicoherentComparison_isEquivalence`:
  `D(QCoh(𝒪_{Spec R})) ⥤ D_QCoh(𝒪_{Spec R})` is an equivalence.

## References

* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 08D9](https://stacks.math.columbia.edu/tag/08D9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty AlgebraicGeometry

universe w₁ w₂ u

namespace AlgebraicGeometry

variable (R : CommRingCat.{u}) [HasDerivedCategory.{w₁} (Spec R).Modules]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} R)]

/-- The property of an object of `D(𝒪_{Spec R})` that its cohomology sheaves are quasi-coherent. -/
abbrev derivedQuasicoherent : ObjectProperty (DerivedCategory (Spec R).Modules) :=
  DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)

/-- The unit `M ⟶ RΓ(Spec R, M̃)` is an isomorphism for every object `M` of `D(R)`. -/
@[stacks 06Z0 "unit of the adjunction"]
theorem isIso_derivedTildeGlobalSectionsAdjunction_unit :
    IsIso (derivedTildeGlobalSectionsAdjunction R).val.unit :=
  have := isIso_derivedTildeGlobalSectionsAdjunction_unit_app_of_quasiIso R
    fun M _ s hI hs ↦ quasiIso_globalSectionsOver_map_tilde R M s hI hs
  NatIso.isIso_of_isIso_app _

/-- The functor `D(R) ⥤ D_QCoh(𝒪_{Spec R})` is left adjoint to derived global sections. -/
def derivedTildeQuasicoherentAdjunction :
    derivedTilde R ⊣ derivedGlobalSectionsQuasicoherent R :=
  Adjunction.restrictFullyFaithful (derivedTildeGlobalSectionsAdjunction R).val
    (Functor.FullyFaithful.id _) (derivedQuasicoherent R).fullyFaithfulι
    (Functor.leftUnitor _) (Functor.rightUnitor _).symm

/-- The functor `D(R) ⥤ D_QCoh(𝒪_{Spec R})` followed by the inclusion is fully faithful. -/
def derivedTildeCompιFullyFaithful :
    (derivedTilde R ⋙ (derivedQuasicoherent R).ι).FullyFaithful :=
  have := isIso_derivedTildeGlobalSectionsAdjunction_unit R
  Adjunction.fullyFaithfulLOfIsIsoUnit (derivedTildeGlobalSectionsAdjunction R).val

/-- The functor `D(R) ⥤ D_QCoh(𝒪_{Spec R})` is faithful. -/
instance derivedTilde_faithful : (derivedTilde R).Faithful :=
  have := (derivedTildeCompιFullyFaithful R).faithful
  Functor.Faithful.of_comp _ (derivedQuasicoherent R).ι

/-- The functor `D(R) ⥤ D_QCoh(𝒪_{Spec R})` is full. -/
instance derivedTilde_full : (derivedTilde R).Full :=
  have := (derivedTildeCompιFullyFaithful R).full
  Functor.Full.of_comp_faithful _ (derivedQuasicoherent R).ι

/-- A complex of `𝒪_{Spec R}`-modules with quasi-coherent cohomology is acyclic if its derived
global sections vanish. -/
private theorem isZero_homology_of_isZero_derivedGlobalSectionsOver_obj
    (K : CochainComplex (Spec R).Modules ℤ) (hK : ∀ n : ℤ, (K.homology n).IsQuasicoherent)
    (h : IsZero ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj (DerivedCategory.Q.obj K)))
    (n : ℤ) : IsZero (K.homology n) := by
  obtain ⟨I, s, hI, hs⟩ := Scheme.Modules.exists_quasiIso_isKInjective (Spec R) K
  have : IsIso (DerivedCategory.Q.map s) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := (Spec R).Modules) s).2 hs
  have := isIso_globalSectionsComplexComparison_of_isKInjective (𝟙 (Spec R)) hI
  refine isZero_homology_of_isZero_homology_globalSectionsOver R K hK s hI hs (fun m ↦ ?_) n
  exact (DCAG.SmallDerivedCategory.isZero_homologyFunctor_obj_of_isZero
      (h.of_iso (asIso (globalSectionsComplexComparison (𝟙 (Spec R)) I) ≪≫
        ((derivedGlobalSectionsOver (𝟙 (Spec R))).mapIso
          (asIso (DerivedCategory.Q.map s))).symm)) m).of_iso
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) m).app _).symm

/-- An object of `D_QCoh(𝒪_{Spec R})` is zero if its derived global sections vanish. -/
theorem isZero_of_isZero_derivedGlobalSectionsQuasicoherent_obj
    (Z : (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).FullSubcategory)
    (hZ : IsZero ((derivedGlobalSectionsQuasicoherent R).obj Z)) : IsZero Z := by
  obtain ⟨K, ⟨e⟩⟩ : (DerivedCategory.Q (C := (Spec R).Modules)).essImage Z.obj :=
    Functor.EssSurj.mem_essImage (F := DerivedCategory.Q) Z.obj
  have eHom (n : ℤ) : (DerivedCategory.homologyFunctor (Spec R).Modules n).obj Z.obj ≅
      K.homology n :=
    (DerivedCategory.homologyFunctor (Spec R).Modules n).mapIso e.symm ≪≫
      (DerivedCategory.homologyFunctorFactors (Spec R).Modules n).app K
  have hK := isZero_homology_of_isZero_derivedGlobalSectionsOver_obj R K
    (fun n ↦ (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso (eHom n) (Z.2 n))
    (hZ.of_iso ((derivedGlobalSectionsOver (𝟙 (Spec R))).mapIso e))
  exact IsZero.of_full_of_faithful_of_isZero (derivedQuasicoherent R).ι Z
    (DCAG.SmallDerivedCategory.isZero_of_isZero_homologyFunctor_obj Z.obj fun n ↦
      (hK n).of_iso (eHom n))

/-- The functor `D(R) ⥤ D_QCoh(𝒪_{Spec R})` induced by `M ↦ M̃` is an equivalence. -/
@[stacks 06Z0 "the functor induced by the associated sheaf"]
instance derivedTilde_isEquivalence : (derivedTilde R).IsEquivalence :=
  isEquivalence_of_fullyFaithful_of_adjunction_of_ker_eq_zero (derivedTilde R)
    (derivedGlobalSectionsQuasicoherent R) (derivedTildeQuasicoherentAdjunction R)
    (isZero_of_isZero_derivedGlobalSectionsQuasicoherent_obj R)

/-- Derived global sections `D_QCoh(𝒪_{Spec R}) ⥤ D(R)` is an equivalence. -/
@[stacks 06Z0 "derived global sections"]
theorem derivedGlobalSectionsQuasicoherent_isEquivalence :
    (derivedGlobalSectionsQuasicoherent R).IsEquivalence :=
  (derivedTildeQuasicoherentAdjunction R).isEquivalence_right_of_isEquivalence_left

/-- The counit `RΓ(Spec R, E)~ ⟶ E` is an isomorphism for every object `E` of
`D_QCoh(𝒪_{Spec R})`. -/
@[stacks 06Z0 "counit of the adjunction"]
theorem isIso_derivedTildeGlobalSectionsAdjunction_counit_app
    (E : (derivedQuasicoherent R).FullSubcategory) :
    IsIso ((derivedTildeGlobalSectionsAdjunction R).val.counit.app
      ((derivedQuasicoherent R).ι.obj E)) := by
  have := (derivedTildeCompιFullyFaithful R).full
  have := (derivedTildeCompιFullyFaithful R).faithful
  exact Adjunction.isIso_counit_app_of_iso _
    ((derivedQuasicoherent R).ι.mapIso ((derivedTilde R).objObjPreimageIso E).symm)

/-- The functor `D(R) ⥤ D(𝒪_{Spec R})` induced by `M ↦ M̃` is fully faithful. -/
def tildeMapDerivedCategoryFullyFaithful : (tilde.functor R).mapDerivedCategory.FullyFaithful :=
  (derivedTildeCompιFullyFaithful R).ofIso (derivedTildeCompι R)

/-- Morphisms `M̃ ⟶ Ñ` in `D(𝒪_{Spec R})` are morphisms `M ⟶ N` in `D(R)`. -/
def tildeDerivedHomEquiv (M N : DerivedCategory (ModuleCat.{u} R)) :
    ((tilde.functor R).mapDerivedCategory.obj M ⟶
      (tilde.functor R).mapDerivedCategory.obj N) ≃ (M ⟶ N) :=
  (tildeMapDerivedCategoryFullyFaithful R).homEquiv.symm

/-- An object of `D(𝒪_{Spec R})` with quasi-coherent cohomology sheaves is isomorphic to `M̃` for
an object `M` of `D(R)`. -/
theorem exists_iso_tilde_mapDerivedCategory (E : DerivedCategory (Spec R).Modules)
    (hE : ∀ n : ℤ,
      ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj E).IsQuasicoherent) :
    ∃ M : DerivedCategory (ModuleCat.{u} R),
      Nonempty ((tilde.functor R).mapDerivedCategory.obj M ≅ E) := by
  let F : (derivedQuasicoherent R).FullSubcategory := ⟨E, hE⟩
  exact ⟨(derivedTilde R).objPreimage F, ⟨((derivedTildeCompι R).app _).symm ≪≫
    (derivedQuasicoherent R).ι.mapIso ((derivedTilde R).objObjPreimageIso F)⟩⟩

end AlgebraicGeometry

namespace DCAG.DerivedQCoh

open DCAG.AlgebraicGeometry.QuasicoherentDerived

-- The locally small models of `D(R)` and of `D(𝒪_X)`, for sheaves on a site and for schemes, not
-- global instances.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

/-- The comparison functor `D(QCoh(𝒪_{Spec R})) ⥤ D_QCoh(𝒪_{Spec R})` is an equivalence. -/
@[stacks 06Z0 "the comparison functor"]
theorem derivedQuasicoherentComparison_isEquivalence (R : CommRingCat.{u}) :
    (derivedQuasicoherentComparison.{u} (Spec R)).IsEquivalence :=
  (derivedTilde_isEquivalence_iff_comparison R).mp
    (AlgebraicGeometry.derivedTilde_isEquivalence R)

end DCAG.DerivedQCoh

end
