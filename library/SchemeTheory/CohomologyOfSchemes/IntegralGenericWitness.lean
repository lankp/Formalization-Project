/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentDevissage/IntegralGenericWitness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme
public import SchemeTheory.CohomologyOfSchemes.GenericStalkCriterion
public import SchemeTheory.CohomologyOfSchemes.HigherRank.Basic
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.ReflexiveExtensionGate.Basic
public import SchemeTheory.Divisors.TwistedSheaf.PushforwardTwist
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# Dévissage on an integral scheme

Let `X` be an integral Noetherian scheme and `P` a property of coherent modules such that, if two
modules of a short exact sequence have `P`, then so does the third.  If the structure sheaf and all
modules with support in a proper closed subset have `P`, then every coherent module has `P`.

## Main results

* `property_of_isCoherent_of_isIntegral`: this statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01YI
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.CoherentDevissage

/-! ### The local ring at the generic point of an integral scheme -/

/-- The local ring of an integral scheme at its generic point has maximal ideal zero. -/
private theorem maximalIdeal_stalk_eq_bot {X : Scheme.{u}} [IsIntegral X] (ξ : X)
    (hξ : IsGenericPoint ξ (Set.univ : Set X)) :
    IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) = ⊥ := by
  have hfield : IsField (X.presheaf.stalk ξ) := by
    have hξ' : ξ = genericPoint X := hξ.eq (genericPoint_spec X)
    rw [hξ']
    exact Field.toIsField X.functionField
  exact IsLocalRing.isField_iff_maximalIdeal_eq.mp hfield

/-- A local ring with maximal ideal zero is a simple module over itself. -/
private theorem isSimpleModule_self_of_maximalIdeal_eq_bot (R : Type u) [CommRing R]
    [IsLocalRing R] (h : IsLocalRing.maximalIdeal R = ⊥) : IsSimpleModule R R := by
  have hnt : (⊥ : Submodule R R) ≠ (⊤ : Submodule R R) := fun hbt ↦
    one_ne_zero ((Submodule.mem_bot R).mp (hbt ▸ Submodule.mem_top (x := (1 : R))))
  have : Nontrivial (Submodule R R) := ⟨⊥, ⊤, hnt⟩
  refine (isSimpleModule_iff R R).mpr (IsSimpleOrder.of_forall_eq_top fun I hI ↦ ?_)
  by_contra htop
  exact hI (le_bot_iff.mp (h ▸ IsLocalRing.le_maximalIdeal htop))

/-! ### The structure sheaf at the generic point -/

/-- The maximal ideal kills the stalk of `𝒪_X` at the generic point of an integral scheme. -/
private theorem stalkKilledByMaximalIdeal_unit {X : Scheme.{u}} [IsIntegral X] (ξ : X)
    (hξ : IsGenericPoint ξ (Set.univ : Set X)) :
    DCAG.ClosedImmersion.StalkKilledByMaximalIdeal (SheafOfModules.unit X.ringCatSheaf) ξ := by
  let : Module (X.presheaf.stalk ξ)
      (TopCat.Presheaf.stalk (C := Ab.{u})
        (SheafOfModules.unit X.ringCatSheaf).val.presheaf ξ) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) (SheafOfModules.unit X.ringCatSheaf).val ξ
  intro a ha s
  have ha0 : a = 0 := (Submodule.mem_bot _).mp (maximalIdeal_stalk_eq_bot ξ hξ ▸ ha)
  rw [ha0, zero_smul]

/-- The stalk of `𝒪_X` at the generic point of an integral scheme has length one. -/
private theorem length_stalk_unit_eq_one {X : Scheme.{u}} [IsIntegral X] (ξ : X)
    (hξ : IsGenericPoint ξ (Set.univ : Set X)) :
    letI : Module (X.presheaf.stalk ξ)
        (TopCat.Presheaf.stalk (C := Ab.{u})
          (SheafOfModules.unit X.ringCatSheaf).val.presheaf ξ) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) (SheafOfModules.unit X.ringCatSheaf).val ξ
    Module.length (X.presheaf.stalk ξ)
        (TopCat.Presheaf.stalk (C := Ab.{u})
          (SheafOfModules.unit X.ringCatSheaf).val.presheaf ξ) = 1 := by
  have : IsSimpleModule (X.presheaf.stalk ξ) (X.presheaf.stalk ξ) :=
    isSimpleModule_self_of_maximalIdeal_eq_bot _ (maximalIdeal_stalk_eq_bot ξ hξ)
  exact (AlgebraicGeometry.structureSheafStalkLinearEquiv X ξ).length_eq.trans
    (Module.length_eq_one _ _)

/-- The support of `𝒪_X` is `X`. -/
private theorem supp_unit_eq_univ (X : Scheme.{u}) :
    SheafOfModules.supp (SheafOfModules.unit X.ringCatSheaf) = (Set.univ : Set X) :=
  Set.eq_univ_of_forall (AlgebraicGeometry.mem_supp_structureSheaf X)

/-! ### The structure sheaf of an integral closed subscheme -/

/-- For an integral closed subscheme, the kernel of the homomorphism of local rings at the generic
point is the maximal ideal. -/
private theorem ker_stalkMap_eq_maximalIdeal {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] [IsIntegral Z] (z : Z)
    (hz : IsGenericPoint z (Set.univ : Set Z)) :
    RingHom.ker (i.stalkMap z).hom = IsLocalRing.maximalIdeal (X.presheaf.stalk (i z)) := by
  have hbot : (⊥ : Ideal (Z.presheaf.stalk z)).IsMaximal := by
    rw [← maximalIdeal_stalk_eq_bot z hz]
    exact IsLocalRing.maximalIdeal.isMaximal _
  have hkerMax : (RingHom.ker (i.stalkMap z).hom).IsMaximal := by
    change (Ideal.comap (i.stalkMap z).hom (⊥ : Ideal (Z.presheaf.stalk z))).IsMaximal
    exact Ideal.comap_isMaximal_of_surjective _ (i.stalkMap_surjective z) (K := ⊥) (H := hbot)
  exact IsLocalRing.eq_maximalIdeal hkerMax

/-- The maximal ideal kills the stalk of `i_* 𝒪_Z` at the generic point of an integral closed
subscheme `Z`. -/
private theorem stalkKilledByMaximalIdeal_pushforward_unit {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] [IsIntegral Z] (z : Z)
    (hz : IsGenericPoint z (Set.univ : Set Z)) :
    DCAG.ClosedImmersion.StalkKilledByMaximalIdeal
      ((Scheme.Modules.pushforward i).obj (DCAG.Ample.unitModule Z)) (i z) := by
  have hi : Topology.IsInducing (ConcreteCategory.hom i.base) :=
    (IsClosedImmersion.isClosedEmbedding i).isInducing
  intro a ha s
  have ha0 : (i.stalkMap z).hom a = 0 := by
    rw [← RingHom.mem_ker, ker_stalkMap_eq_maximalIdeal i z hz]
    exact ha
  have hzero : DCAG.Chow.structureSheafStalkComparison i z 0 = 0 := by
    let : Module (X.presheaf.stalk (i z)) (Z.presheaf.stalk z) :=
      Module.compHom (Z.presheaf.stalk z) (i.stalkMap z).hom
    exact (DCAG.Chow.stalkPushforwardStructureSheafLinearEquiv i z hi).map_zero
  exact (DCAG.Chow.bijective_structureSheafStalkComparison i z hi).1
    ((DCAG.Chow.structureSheafStalkComparison_smul i z a s).trans
      ((mul_eq_zero_of_left ha0 _).trans hzero.symm))

/-- The stalk of `i_* 𝒪_Z` at the generic point of an integral closed subscheme `Z` has length one.
-/
private theorem length_stalk_pushforward_unit_eq_one {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] [IsIntegral Z] (z : Z)
    (hz : IsGenericPoint z (Set.univ : Set Z)) :
    letI : Module (X.presheaf.stalk (i z))
        (TopCat.Presheaf.stalk (C := Ab.{u})
          ((Scheme.Modules.pushforward i).obj (DCAG.Ample.unitModule Z)).val.presheaf (i z)) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf)
        ((Scheme.Modules.pushforward i).obj (DCAG.Ample.unitModule Z)).val (i z)
    Module.length (X.presheaf.stalk (i z))
        (TopCat.Presheaf.stalk (C := Ab.{u})
          ((Scheme.Modules.pushforward i).obj (DCAG.Ample.unitModule Z)).val.presheaf (i z))
      = 1 := by
  have hi : Topology.IsInducing (ConcreteCategory.hom i.base) :=
    (IsClosedImmersion.isClosedEmbedding i).isInducing
  let : Module (X.presheaf.stalk (i z)) (Z.presheaf.stalk z) :=
    Module.compHom (Z.presheaf.stalk z) (i.stalkMap z).hom
  have : IsSimpleModule (Z.presheaf.stalk z) (Z.presheaf.stalk z) :=
    isSimpleModule_self_of_maximalIdeal_eq_bot _ (maximalIdeal_stalk_eq_bot z hz)
  have : RingHomSurjective (i.stalkMap z).hom := ⟨i.stalkMap_surjective z⟩
  have : IsSimpleModule (X.presheaf.stalk (i z)) (Z.presheaf.stalk z) :=
    (LinearMap.isSimpleModule_iff_of_bijective
      (σ := (i.stalkMap z).hom)
      (l := { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl })
      Function.bijective_id).mpr inferInstance
  exact (DCAG.Chow.length_stalk_pushforwardStructureSheaf i z hi).trans
    (Module.length_eq_one _ _)

/-! ### Dévissage -/

/-- Let `X` be an integral Noetherian scheme and `P` a property of coherent modules such that, if
two modules of a short exact sequence have `P`, then so does the third.  If `𝒪_X` and all coherent
modules with support in a proper closed subset have `P`, then every coherent module has `P`. -/
theorem property_of_isCoherent_of_isIntegral (X : Scheme.{u}) [IsNoetherian X]
    [IsIntegral X] (P : X.Modules → Prop)
    (hexact : ∀ S : ShortComplex X.Modules, S.ShortExact →
      _root_.SheafOfModules.IsCoherent S.X₁ → _root_.SheafOfModules.IsCoherent S.X₂ →
      _root_.SheafOfModules.IsCoherent S.X₃ →
      ((P S.X₁ ∧ P S.X₂ → P S.X₃) ∧
        (P S.X₁ ∧ P S.X₃ → P S.X₂) ∧
        (P S.X₂ ∧ P S.X₃ → P S.X₁)))
    (hproper : ∀ (G : X.Modules) (Z : Set X), IsClosed Z → Z ≠ Set.univ →
      _root_.SheafOfModules.supp G ⊆ Z → P G)
    (hunit : P (SheafOfModules.unit X.ringCatSheaf)) :
    ∀ F : X.Modules, _root_.SheafOfModules.IsCoherent F → P F := by
  refine property_of_isCoherent_of_generic_stalk_of_nonempty X IsIntegral.nonempty P hexact ?_
  intro Z i hci hint ξ hξ
  have hclosed : IsClosed (Set.range i.base) := i.isClosedEmbedding.isClosed_range
  by_cases hrange : Set.range i.base = (Set.univ : Set X)
  · have hξ' : IsGenericPoint ξ (Set.univ : Set X) := hrange ▸ hξ
    exact ⟨SheafOfModules.unit X.ringCatSheaf,
      DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent _,
      (supp_unit_eq_univ X).trans hrange.symm,
      stalkKilledByMaximalIdeal_unit ξ hξ',
      length_stalk_unit_eq_one ξ hξ', hunit⟩
  · have hz : IsGenericPoint (i (genericPoint Z)) (Set.range i.base) := by
      have h := (genericPoint_spec Z).image i.continuous
      rwa [Set.image_univ, hclosed.closure_eq] at h
    obtain rfl : ξ = i (genericPoint Z) := hξ.eq hz
    have hsupp : SheafOfModules.supp
        ((Scheme.Modules.pushforward i).obj (DCAG.Ample.unitModule Z)) =
        Set.range i.base := DCAG.Chow.supp_pushforwardStructureSheaf i
    exact ⟨(Scheme.Modules.pushforward i).obj (DCAG.Ample.unitModule Z), inferInstance, hsupp,
      stalkKilledByMaximalIdeal_pushforward_unit i (genericPoint Z) (genericPoint_spec Z),
      length_stalk_pushforward_unit_eq_one i (genericPoint Z) (genericPoint_spec Z),
      hproper _ (Set.range i.base) hclosed hrange hsupp.le⟩

end DCAG.AlgebraicGeometry.CoherentDevissage

end
