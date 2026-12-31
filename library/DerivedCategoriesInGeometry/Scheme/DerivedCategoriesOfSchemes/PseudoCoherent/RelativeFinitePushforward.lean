/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/RelativeFinitePushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCohomologicalDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffineSectionsComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UnboundedDerivedDirectImage.QuasiCoherence
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Preliminaries.DerivedCategories.DerivedCategory.KInjectiveRepresentative
public import Preliminaries.DerivedCategories.Duality.DerivedAmplitude.UpperBounds
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Finite
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# Relative pseudo-coherence and finite pushforward

Let `π : X ⟶ Y` be a finite morphism of schemes locally of finite type over `S`, and `E` an object
of `D_QCoh(𝒪_X)`. Then `E` is `m`-pseudo-coherent relative to `S` if and only if `Rπ_*E` is. On
affine opens this is the corresponding result for a finite map of algebras.

## Main results

* `AlgebraicGeometry.derivedSectionsPseudoCoherentOn'_preimage_iff`
* `AlgebraicGeometry.Scheme.Hom.isPseudoCoherentFrom_iff_derivedPushforward`

## Implementation notes

The standard derived category has a raised priority as a local instance: an imported module declares
the locally small one with the same priority.

## References

* [Stacks Project, Tag 0673](https://stacks.math.columbia.edu/tag/0673)
* [Stacks Project, Tag 09UK](https://stacks.math.columbia.edu/tag/09UK)
* [Stacks Project, Tag 09VF](https://stacks.math.columbia.edu/tag/09VF)
* [Stacks Project, Tag 0D5W](https://stacks.math.columbia.edu/tag/0D5W)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedSectionsLeray

namespace AlgebraicGeometry

universe u

attribute [local instance 2000] HasDerivedCategory.standard

/-! ### Derived sections of a derived pushforward -/

/-- Derived sections over `π⁻¹(U)` as `Γ(Y, U)`-modules are the restriction of scalars of
`RΓ(π⁻¹(U), E)`. -/
public lemma nonempty_derivedPreimageSectionsIso {X Y : Scheme.{u}} (π : X ⟶ Y) (U : Y.Opens)
    (E : DerivedCategory X.Modules) :
    Nonempty ((derivedPreimageSections π.toLRSHom.toShHom U).obj E ≅
      (ModuleCat.restrictScalars.{u} (π.app U).hom).mapDerivedCategory.obj
        ((derivedSectionsUnbounded X (π ⁻¹ᵁ U)).obj E)) := by
  have hres := DCAG.Cohomology.Localization.enoughKInjectives (C := X.Modules)
  obtain ⟨I, hI, ⟨e⟩⟩ := exists_isKInjective_representative hres E
  let F := DCAG.Cohomology.sectionsFunctor X (π ⁻¹ᵁ U)
  let R := ModuleCat.restrictScalars.{u} (π.app U).hom
  let D := derivedSectionsUnbounded X (π ⁻¹ᵁ U)
  let G := (F ⋙ R).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
  let D' := G.totalRightDerived DerivedCategory.Qh (HomotopyCategory.quasiIso X.Modules (.up ℤ))
  let eD := rightDerivedObjIso hres F inferInstance D
    (derivedSectionsUnboundedUnit X (π ⁻¹ᵁ U)) inferInstance I hI
  let eD' := rightDerivedObjIso hres (F ⋙ R) inferInstance D'
    (G.totalRightDerivedUnit DerivedCategory.Qh (HomotopyCategory.quasiIso X.Modules (.up ℤ)))
    inferInstance I hI
  exact ⟨D'.mapIso e.symm ≪≫ eD'.symm ≪≫
    DerivedCategory.Q.mapIso
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ R)) (.up ℤ)).symm.app I) ≪≫
    (R.mapDerivedCategoryFactors.app _).symm ≪≫
    R.mapDerivedCategory.mapIso (eD ≪≫ D.mapIso e)⟩

/-- As complexes of `Γ(Y, U)`-modules, `RΓ(π⁻¹(U), E) ≅ RΓ(U, Rπ_*E)`. -/
public lemma nonempty_derivedSectionsPushforwardIso {X Y : Scheme.{u}} (π : X ⟶ Y)
    (U : Y.Opens) (E : DerivedCategory X.Modules) :
    Nonempty ((ModuleCat.restrictScalars.{u} (π.app U).hom).mapDerivedCategory.obj
        ((derivedSectionsUnbounded X (π ⁻¹ᵁ U)).obj E) ≅
      (derivedSectionsUnbounded Y U).obj
        ((RingedSpace.derivedPushforward π.toLRSHom.toShHom).obj E)) :=
  ⟨(nonempty_derivedPreimageSectionsIso π U E).some.symm ≪≫
    ((derivedSectionsPushforwardIso π.toLRSHom.toShHom U).app E).symm⟩

/-! ### Affine opens -/

/-- Let `π ≫ g = f` and `U ⊆ g⁻¹(V)`. Then `π⁻¹(U) ⊆ f⁻¹(V)`. -/
public lemma preimage_le_of_comp {X Y S : Scheme.{u}} (π : X ⟶ Y) (f : X ⟶ S) (g : Y ⟶ S)
    (hπ : π ≫ g = f) (U : Y.Opens) (V : S.Opens) (hUV : U ≤ g ⁻¹ᵁ V) :
    π ⁻¹ᵁ U ≤ f ⁻¹ᵁ V := by
  subst f
  exact fun x hx ↦ hUV hx

open PseudoCoherence in
/-- Let `π : X ⟶ Y` be a finite morphism of schemes locally of finite type over `S`, and
`U ⊆ g⁻¹(V)` affine opens of `Y` and `S`. Then `RΓ(π⁻¹(U), E)` is `m`-pseudo-coherent relative to
`Γ(S, V)` if and only if `RΓ(U, Rπ_*E)` is. -/
public theorem derivedSectionsPseudoCoherentOn'_preimage_iff {X Y S : Scheme.{u}} (π : X ⟶ Y)
    (f : X ⟶ S) (g : Y ⟶ S) (hπ : π ≫ g = f) [IsFinite π] [LocallyOfFiniteType f]
    [LocallyOfFiniteType g] (E : DerivedCategory X.Modules) (m : ℤ)
    {U : Y.Opens} (hU : IsAffineOpen U) {V : S.Opens} (hV : IsAffineOpen V)
    (hUV : U ≤ g ⁻¹ᵁ V) :
    f.DerivedSectionsPseudoCoherentOn' E m (hU.preimage π) hV
        (preimage_le_of_comp π f g hπ U V hUV) ↔
      g.DerivedSectionsPseudoCoherentOn'
        ((RingedSpace.derivedPushforward π.toLRSHom.toShHom).obj E) m hU hV hUV := by
  have hXV := preimage_le_of_comp π f g hπ U V hUV
  let : Algebra Γ(S, V) Γ(Y, U) := (g.appLE V U hUV).hom.toAlgebra
  let : Algebra Γ(S, V) Γ(X, π ⁻¹ᵁ U) := (f.appLE V (π ⁻¹ᵁ U) hXV).hom.toAlgebra
  let : Algebra Γ(Y, U) Γ(X, π ⁻¹ᵁ U) := (π.app U).hom.toAlgebra
  have : Algebra.FiniteType Γ(S, V) Γ(Y, U) := g.finiteType_appLE hV hU hUV
  have : Algebra.FiniteType Γ(S, V) Γ(X, π ⁻¹ᵁ U) :=
    f.finiteType_appLE hV (hU.preimage π) hXV
  have : Module.Finite Γ(Y, U) Γ(X, π ⁻¹ᵁ U) := π.finite_app U hU
  have : IsScalarTower Γ(S, V) Γ(Y, U) Γ(X, π ⁻¹ᵁ U) := by
    subst f
    exact .of_algebraMap_eq' (by
      simp only [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp,
        Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE])
  refine (isRelativelyPseudoCoherentFrom_and_isRelativelyPseudoCoherent_iff_restrictScalars
    (R := Γ(S, V)) (A := Γ(Y, U)) ((derivedSectionsUnbounded X (π ⁻¹ᵁ U)).obj E) m).1.trans ?_
  obtain ⟨e⟩ := nonempty_derivedSectionsPushforwardIso π U E
  exact ⟨PseudoCoherence.IsRelativelyPseudoCoherentFrom.of_iso (R := Γ(S, V)) e m,
    PseudoCoherence.IsRelativelyPseudoCoherentFrom.of_iso (R := Γ(S, V)) e.symm m⟩

/-! ### Finite pushforward -/

/-- Let `π : X ⟶ Y` be a finite morphism of schemes locally of finite type over `S`, and `E` an
object of `D_QCoh(𝒪_X)`. Then `E` is `m`-pseudo-coherent relative to `S` if and only if `Rπ_*E` is.
-/
@[stacks 09UK,
  sga "6 III 2.1" "finite morphism, QCoh",
  sga "6 III 2.2" "special case",
  sga "6 IV 3.3.2" "3.3.2.3"]
public theorem Scheme.Hom.isPseudoCoherentFrom_iff_derivedPushforward
    {X Y S : Scheme.{u}} (π : X ⟶ Y) (f : X ⟶ S) (g : Y ⟶ S)
    (hπ : π ≫ g = f) [IsFinite π] [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    (E : DerivedCategory X.Modules)
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent)
    (m : ℤ) :
    Scheme.Hom.IsPseudoCoherentFrom f E m ↔
      Scheme.Hom.IsPseudoCoherentFrom g
        ((RingedSpace.derivedPushforward π.toLRSHom.toShHom).obj E) m := by
  have hF : ∀ i : ℤ, ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((RingedSpace.derivedPushforward π.toLRSHom.toShHom).obj E)).IsQuasicoherent :=
    isQuasicoherent_derivedPushforward π
      ⟨E, hE⟩
  constructor
  · intro h
    have h3 := ((derivedSectionsPseudoCoherentComparison' f E hE m).out 1 3).1 h
    refine ((derivedSectionsPseudoCoherentComparison' g _ hF m).out 1 3).2 fun U hU V hV e ↦ ?_
    exact (derivedSectionsPseudoCoherentOn'_preimage_iff π f g hπ E m hU hV e).1
      (h3 _ (hU.preimage π) _ hV _)
  · intro h
    obtain ⟨ι, V, hVtop, hV⟩ := ((derivedSectionsPseudoCoherentComparison' g _ hF m).out 1 2).1 h
    apply ((derivedSectionsPseudoCoherentComparison' f E hE m).out 1 2).2
    refine ⟨ι, V, hVtop, fun i ↦ ?_⟩
    obtain ⟨κ, W, hWcover, hW⟩ := hV i
    refine ⟨κ, fun j ↦ ⟨π ⁻¹ᵁ (W j).1, (W j).2.preimage π⟩, ?_, fun j ↦ ?_⟩
    · change (⨆ j, π ⁻¹ᵁ (W j).1) = f ⁻¹ᵁ (V i).1
      rw [← π.preimage_iSup, hWcover, ← hπ, Scheme.Hom.comp_preimage]
    · obtain ⟨hWV, hsec⟩ := hW j
      exact ⟨preimage_le_of_comp π f g hπ (W j).1 (V i).1 hWV,
        (derivedSectionsPseudoCoherentOn'_preimage_iff π f g hπ E m (W j).2 (V i).2 hWV).2 hsec⟩

end AlgebraicGeometry

end
