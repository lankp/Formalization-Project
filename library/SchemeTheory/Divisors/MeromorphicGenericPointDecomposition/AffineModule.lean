/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MeromorphicGenericPointDecomposition/AffineModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.LocalModule
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.ModuleValued
public import SchemeTheory.Schemes.AffineOpenSectionsBaseChange.Basic

/-!
# Meromorphic sections over an affine open and generic points

Let `X` be a scheme whose weakly associated points are generic points of irreducible components and
whose quasi-compact opens have finitely many irreducible components, `F` a quasi-coherent module
and `U` an affine open.

## Main definitions

* `AlgebraicGeometry.toGenericPointStalkSections`: the map from `Γ(F, U)` to the sections of the
  pushforward of the restriction of `F` to `Spec 𝒪_{X, η}`.

## Main results

* `AlgebraicGeometry.isLocalizedModule_toGenericPointStalkSections`: for `η ∈ U` it is the
  localization at the prime of `η`.
* `AlgebraicGeometry.isLocalizedModule_pi_toGenericPointStalkSections`: the product over the
  generic points `η` is the localization at the nonzerodivisors of `Γ(X, U)`.

## References

* [Stacks Project, Tag 0EMF](https://stacks.math.columbia.edu/tag/0EMF)
* [Stacks Project, Tag 02LX](https://stacks.math.columbia.edu/tag/02LX)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite TensorProduct
open DCAG.AlgebraicGeometry.GenericPointGluing (fromSpecStalk_preimage_eq_top
  fromSpecStalk_preimage_eq_bot)
open DCAG.AlgebraicGeometry.GenericPointDecomposition (genericPointStalkModuleOf)

universe u v w

noncomputable section

/-- The projection of a product of modules to a subfamily of the factors is a linear equivalence if
all other factors are trivial. -/
def piSubtypeLinearEquivOfSubsingleton {A : Type u} [CommRing A] {ι : Type v}
    (P : ι → Prop) (C : ι → Type w) [∀ i, AddCommGroup (C i)] [∀ i, Module A (C i)]
    (h : ∀ i, ¬ P i → Subsingleton (C i)) :
    (∀ i, C i) ≃ₗ[A] (∀ i : {i // P i}, C i.1) := by
  classical
  refine LinearEquiv.ofBijective
    (LinearMap.pi fun i : {i // P i} ↦ LinearMap.proj (R := A) (φ := C) i.1) ⟨?_, ?_⟩
  · intro f g hfg
    funext i
    by_cases hi : P i
    · exact congrFun hfg ⟨i, hi⟩
    · exact (h i hi).elim _ _
  · intro g
    refine ⟨fun i ↦ if hi : P i then g ⟨i, hi⟩ else 0, ?_⟩
    funext i
    change (if hi : P i.1 then g ⟨i.1, hi⟩ else 0) = g i
    rw [dite_eq_left_of_eq_true (by simp [i.2])]

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-! ### The canonical map on sections at one generic point -/

/-- The canonical `Γ(X, U)`-linear map `Γ(F, U) ⟶ Γ(j_{η, *} j_η^* F, U)`: the unit of
`j_η^* ⊣ j_{η, *}` evaluated on sections over `U`. -/
def toGenericPointStalkSections (F : X.Modules) (η : genericPoints X) (U : X.Opens) :
    Γ(F, U) →ₗ[Γ(X, U)] Γ(genericPointStalkModuleOf X F η, U) :=
  (((Scheme.Modules.pullbackPushforwardAdjunction (X.fromSpecStalk η.1)).unit.app F).val.app
    (op U)).hom

/-- The canonical map on sections is the pullback of a section, in the sense of
`AlgebraicGeometry.Scheme.Modules.pullbackSection`, over the full preimage of `U`. -/
lemma toGenericPointStalkSections_eq_pullbackSection
    (F : X.Modules) (η : genericPoints X) (U : X.Opens) (a : Γ(F, U)) :
    toGenericPointStalkSections F η U a =
      Scheme.Modules.pullbackSection (X.fromSpecStalk η.1) F U
        (X.fromSpecStalk η.1 ⁻¹ᵁ U) le_rfl a := by
  let N := (Scheme.Modules.pullback (X.fromSpecStalk η.1)).obj F
  have hid : (homOfLE (le_refl (X.fromSpecStalk η.1 ⁻¹ᵁ U))).op = 𝟙 _ := Subsingleton.elim _ _
  exact (ConcreteCategory.congr_hom
    ((congrArg N.presheaf.map hid).trans (N.presheaf.map_id _)) _).symm

/-- The `Γ(Spec 𝒪_{X, η}, j_η^{-1} U)`-module structure on the sections of `j_{η, *} j_η^* F` over
`U`. -/
@[instance_reducible]
def specStalkSectionsModule (F : X.Modules) (η : genericPoints X) (U : X.Opens) :
    Module Γ(Spec (X.presheaf.stalk η.1), X.fromSpecStalk η.1 ⁻¹ᵁ U)
      Γ(genericPointStalkModuleOf X F η, U) :=
  inferInstanceAs (Module Γ(Spec (X.presheaf.stalk η.1), X.fromSpecStalk η.1 ⁻¹ᵁ U)
    Γ((Scheme.Modules.pullback (X.fromSpecStalk η.1)).obj F, X.fromSpecStalk η.1 ⁻¹ᵁ U))

/-- The two module structures on the sections of `j_{η, *} j_η^* F` over `U` form a scalar tower
over the structure map of `j_η` on sections. -/
lemma specStalkSectionsIsScalarTower (F : X.Modules) (η : genericPoints X) (U : X.Opens) :
    letI := specStalkSectionsModule F η U
    IsScalarTower Γ(X, U) Γ(Spec (X.presheaf.stalk η.1), X.fromSpecStalk η.1 ⁻¹ᵁ U)
      Γ(genericPointStalkModuleOf X F η, U) := by
  let _inst := specStalkSectionsModule F η U
  constructor
  intro r b n
  exact mul_smul (((X.fromSpecStalk η.1).app U).hom r) b n

/-- The preimage of an open containing a generic point, under the canonical morphism from the
spectrum of the local ring there, is an affine open: it is the whole of a spectrum. -/
lemma isAffineOpen_fromSpecStalk_preimage (η : genericPoints X) {U : X.Opens}
    (hηU : (η : X) ∈ U) : IsAffineOpen (X.fromSpecStalk η.1 ⁻¹ᵁ U) := by
  rw [fromSpecStalk_preimage_eq_top η.2 hηU]
  exact isAffineOpen_top _

/-- On an affine open containing a generic point, the sections of the pushed-forward structure
sheaf of the spectrum of the local ring there are the localization of the ring of sections at the
corresponding minimal prime. -/
lemma isLocalization_specStalkSections (η : genericPoints X) {U : X.Opens}
    (hU : IsAffineOpen U) (hηU : (η : X) ∈ U) :
    IsLocalization (hU.primeIdealOf ⟨(η : X), hηU⟩).asIdeal.primeCompl
      Γ(Spec (X.presheaf.stalk η.1), X.fromSpecStalk η.1 ⁻¹ᵁ U) := by
  let _ : Algebra Γ(X, U) (X.presheaf.stalk η.1) :=
    X.presheaf.algebra_section_stalk ⟨η.1, hηU⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk η.1)
      (hU.primeIdealOf ⟨(η : X), hηU⟩).asIdeal := hU.isLocalization_stalk ⟨(η : X), hηU⟩
  exact IsLocalization.isLocalization_of_algEquiv _ (specStalkSectionsAlgEquiv η hηU).symm

/-- For a quasi-coherent module `F` and a generic point `η` of an irreducible component lying in an
affine open `U`, the sections of `j_{η, *} j_η^* F` over `U` are the localization of `Γ(F, U)` at
the minimal prime of `Γ(X, U)` corresponding to `η`. -/
lemma isLocalizedModule_toGenericPointStalkSections
    (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U)
    (η : genericPoints X) (hηU : (η : X) ∈ U) :
    IsLocalizedModule (hU.primeIdealOf ⟨(η : X), hηU⟩).asIdeal.primeCompl
      (toGenericPointStalkSections F η U) := by
  have hloc := isLocalization_specStalkSections η hU hηU
  let hmod := specStalkSectionsModule F η U
  let htow := specStalkSectionsIsScalarTower F η U
  refine (@isLocalizedModule_iff_isBaseChange _ _
    (hU.primeIdealOf ⟨(η : X), hηU⟩).asIdeal.primeCompl
    Γ(Spec (X.presheaf.stalk η.1), X.fromSpecStalk η.1 ⁻¹ᵁ U) _ _ hloc
    _ _ _ _ _ _ hmod htow
    (toGenericPointStalkSections F η U)).mpr ?_
  refine @ModuleCat.isBaseChange_of_extendScalarsIso
    Γ(X, U) Γ(Spec (X.presheaf.stalk η.1), X.fromSpecStalk η.1 ⁻¹ᵁ U)
    Γ(F, U) Γ(genericPointStalkModuleOf X F η, U)
    _ _ _ _ _ _ hmod _ htow
    ((X.fromSpecStalk η.1).appLE U (X.fromSpecStalk η.1 ⁻¹ᵁ U) le_rfl).hom
    (congrArg (fun φ : Γ(X, U) ⟶ _ ↦ (CommRingCat.Hom.hom φ).toAlgebra)
      (Scheme.Hom.appLE_eq_app (X.fromSpecStalk η.1)).symm)
    (affinePullbackSectionsBaseChangeIso (X.fromSpecStalk η.1) F hU
      (isAffineOpen_fromSpecStalk_preimage η hηU) le_rfl)
    (toGenericPointStalkSections F η U) (fun a ↦ ?_)
  exact (affinePullbackSectionsBaseChangeIso_one_tmul (X.fromSpecStalk η.1) F hU
    (isAffineOpen_fromSpecStalk_preimage η hηU) le_rfl a).trans
    (toGenericPointStalkSections_eq_pullbackSection F η U a).symm

/-! ### The product over all the generic points -/

/-- A generic point of an irreducible component outside an open set contributes no sections
there. -/
lemma subsingleton_genericPointStalkSections (F : X.Modules) (η : genericPoints X)
    {U : X.Opens} (hηU : (η : X) ∉ U) :
    Subsingleton Γ(genericPointStalkModuleOf X F η, U) :=
  subsingleton_sections_of_eq_bot ((Scheme.Modules.pullback (X.fromSpecStalk η.1)).obj F)
    (fromSpecStalk_preimage_eq_bot η.2 hηU)

/-- The product over the generic points in `U` of the sections of `j_{η, *} j_η^* F` over `U` is the
localization of `Γ(F, U)` at the nonzerodivisors of `Γ(X, U)`. -/
private theorem isLocalizedModule_pi_toGenericPointStalkSections_of_mem
    (hass : DCAG.Divisors.schemeWeaklyAssociatedPoints X ⊆ genericPoints X)
    (hfinite : ∀ V : X.Opens, IsCompact (V : Set X) → (irreducibleComponents V).Finite)
    (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) :
    IsLocalizedModule (nonZeroDivisors Γ(X, U))
      (LinearMap.pi fun η : {η : genericPoints X // (η : X) ∈ U} ↦
        toGenericPointStalkSections F η.1 U) := by
  let E := genericPointsInOpenEquivMinimalPrimes hU
  let q : {η : genericPoints X // (η : X) ∈ U} → Ideal Γ(X, U) :=
    fun η ↦ (hU.primeIdealOf ⟨η.1.1, η.2⟩).asIdeal
  have hqE : ∀ η, q η = ((E η : minimalPrimes Γ(X, U)) : Ideal Γ(X, U)) := fun η ↦
    (genericPointsInOpenEquivMinimalPrimes_asIdeal hU η).symm
  have hinj : Function.Injective q := fun a b hab ↦
    E.injective (Subtype.ext ((hqE a).symm.trans (hab.trans (hqE b))))
  exact @isLocalizedModule_pi_of_bijOn_minimalPrimes Γ(X, U) _
    {η : genericPoints X // (η : X) ∈ U}
    (fun η ↦ Γ(Spec (X.presheaf.stalk η.1.1), X.fromSpecStalk η.1.1 ⁻¹ᵁ U)) _ _
    Γ(F, U) _ _
    (fun η ↦ Γ(genericPointStalkModuleOf X F η.1, U)) _ _
    (fun η ↦ specStalkSectionsModule F η.1 U)
    (fun η ↦ specStalkSectionsIsScalarTower F η.1 U)
    (fun _ hx ↦ exists_minimalPrimes_mem_of_notMem_nonZeroDivisors hass hU hx)
    (finite_genericPoints_mem_of_isCompact X U hU.isCompact hfinite) q _
    (fun η ↦ hqE η ▸ (E η).2) hinj
    (fun p hp ↦ ⟨E.symm ⟨p, hp⟩, by rw [hqE, E.apply_symm_apply]⟩)
    (fun η ↦ isLocalization_specStalkSections η.1 hU η.2)
    (fun η ↦ toGenericPointStalkSections F η.1 U)
    (fun η ↦ isLocalizedModule_toGenericPointStalkSections F hU η.1 η.2)

/-- Let `X` be a scheme whose weakly associated points are generic points of irreducible components
and whose quasi-compact opens have finitely many irreducible components, `F` a quasi-coherent module
and `U` an affine open. Then the product over all generic points `η` of the sections of `j_{η, *}
j_η^* F` over `U` is the localization of `Γ(F, U)` at the nonzerodivisors of `Γ(X, U)` ([Stacks, Tag
0EMF, (2)]). -/
theorem isLocalizedModule_pi_toGenericPointStalkSections
    (hass : DCAG.Divisors.schemeWeaklyAssociatedPoints X ⊆ genericPoints X)
    (hfinite : ∀ V : X.Opens, IsCompact (V : Set X) → (irreducibleComponents V).Finite)
    (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) :
    IsLocalizedModule (nonZeroDivisors Γ(X, U))
      (LinearMap.pi fun η : genericPoints X ↦ toGenericPointStalkSections F η U) := by
  let e := piSubtypeLinearEquivOfSubsingleton (A := Γ(X, U))
    (fun η : genericPoints X ↦ (η : X) ∈ U)
    (fun η : genericPoints X ↦ Γ(genericPointStalkModuleOf X F η, U))
    fun η hη ↦ subsingleton_genericPointStalkSections F η hη
  have hsub := isLocalizedModule_pi_toGenericPointStalkSections_of_mem hass hfinite F hU
  have hcomp : (e.symm : _ →ₗ[Γ(X, U)] _) ∘ₗ
      (LinearMap.pi fun η : {η : genericPoints X // (η : X) ∈ U} ↦
        toGenericPointStalkSections F η.1 U) =
      LinearMap.pi fun η : genericPoints X ↦ toGenericPointStalkSections F η U :=
    LinearMap.ext fun a ↦ e.injective (e.apply_symm_apply _)
  exact hcomp ▸ IsLocalizedModule.of_linearEquiv _ _ e.symm

end AlgebraicGeometry

end

end
