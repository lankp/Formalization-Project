/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentDevissage/IdealFiltration/GenericStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.TensorDualEndomorphism
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.ClosedPushforward.GenericAnnihilator
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealPowerAnnihilation
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.FiltrationData
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport
public import SchemeTheory.Divisors.Immersion
public import SchemeTheory.MorphismsOfSchemes.DevissageNoetherian.Support

/-!
# The ideal of a closed subscheme at the generic point

Let `i : Z ⟶ X` be a closed immersion of an integral scheme with generic point `η`.

## Main results

* `CoherentDevissage.stalkKilledByMaximalIdeal_of_definingIdeal_kills_sections`: the stalk at `i η`
  of a module annihilated by the ideal of `Z` is annihilated by the maximal ideal.

## References

* [Stacks Project, Tag 01YF](https://stacks.math.columbia.edu/tag/01YF)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AlgebraicGeometry.DevissageNoetherian (isClosed_supp_of_isCoherent
  isZero_of_supp_eq_empty)
open DCAG.AlgebraicGeometry.RegularIdealSheaf (kernelSubmodule definingIdealOfHom
  mem_definingIdealOfHom)
open DCAG.SheafOfModules.OnSpace (sheafHom)

universe u

namespace DCAG.AlgebraicGeometry.CoherentDevissage

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

/-! ### The defining ideal of a closed immersion kills the generic stalk -/

/-- A germ which the homomorphism of stalks of a closed immersion maps to zero is the germ of a
section of its ideal. -/
private theorem exists_definingIdeal_section_germ_of_stalkMap_eq_zero
    {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (z : Z) (a : X.presheaf.stalk (i z))
    (ha : (i.stalkMap z).hom a = 0) :
    ∃ (U : X.Opens) (hx : i z ∈ U) (s : Γ(X, U)),
    s ∈ (definingIdealOfHom i).obj (op U) ∧
        X.presheaf.germ U (i z) hx s = a := by
  obtain ⟨U, hxU, s, rfl⟩ := X.presheaf.exists_germ_eq a
  have hxpre : z ∈ i ⁻¹ᵁ U := hxU
  have hzero : Z.presheaf.germ (i ⁻¹ᵁ U) z hxpre (i.app U s) = 0 := by
    simpa [Scheme.Hom.germ_stalkMap_apply] using ha
  obtain ⟨W, w, hzW, hw⟩ :=
    Z.toRingedSpace.exists_res_eq_zero_of_germ_eq_zero (i ⁻¹ᵁ U)
      (i.app U s) ⟨z, hxpre⟩ hzero
  obtain ⟨T, hT, hTW⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp W.2
  let V : X.Opens := U ⊓ ⟨T, hT⟩
  have hxV : i z ∈ V := ⟨hxU, by
    change z ∈ i.base ⁻¹' T
    rw [hTW]
    exact hzW⟩
  have hVW : i ⁻¹ᵁ V ≤ W := fun z' hz' => by
    change z' ∈ W.1
    rw [← hTW]
    exact hz'.2
  refine ⟨V, hxV, X.presheaf.map (homOfLE inf_le_left).op s, ?_, by simp⟩
  refine (mem_definingIdealOfHom i V _).2 ?_
  have h := ConcreteCategory.congr_hom (i.naturality (homOfLE (inf_le_left : V ≤ U)).op) s
  rw [show ((TopologicalSpace.Opens.map i.base).map (homOfLE (inf_le_left : V ≤ U)).op.unop) =
    homOfLE hVW ≫ w from Subsingleton.elim _ _, op_comp, Functor.map_comp] at h
  simp only [ConcreteCategory.comp_apply, hw, map_zero] at h
  exact h

/-- At the generic point of an integral closed subscheme the kernel of the homomorphism of stalks is
the maximal ideal. -/
private theorem ker_stalkMap_eq_maximalIdeal
    {X Z : Scheme.{u}} [IsIntegral Z] (i : Z ⟶ X) [IsClosedImmersion i]
    (η : Z) (hη : IsGenericPoint η (Set.univ : Set Z)) :
    RingHom.ker (i.stalkMap η).hom =
      IsLocalRing.maximalIdeal (X.presheaf.stalk (i η)) := by
  let f : X.presheaf.stalk (i η) →+* Z.presheaf.stalk η := (i.stalkMap η).hom
  have hηfield : IsField (Z.presheaf.stalk η) := by
    let : IrreducibleSpace Z := irreducibleSpace_of_isIntegral Z
    rw [hη.eq (genericPoint_spec Z)]
    exact Field.toIsField Z.functionField
  have hbot : (⊥ : Ideal (Z.presheaf.stalk η)).IsMaximal := by
    rw [← IsLocalRing.isField_iff_maximalIdeal_eq.mp hηfield]
    exact IsLocalRing.maximalIdeal.isMaximal _
  have hker : (RingHom.ker f).IsMaximal := by
    change (Ideal.comap f (⊥ : Ideal (Z.presheaf.stalk η))).IsMaximal
    exact Ideal.comap_isMaximal_of_surjective f (i.stalkMap_surjective η) (K := ⊥) (H := hbot)
  exact IsLocalRing.eq_maximalIdeal hker

/-- If the ideal of an integral closed subscheme annihilates a module, then the maximal ideal
annihilates its stalk at the generic point of the subscheme. -/
theorem stalkKilledByMaximalIdeal_of_definingIdeal_kills_sections
    {X Z : Scheme.{u}} [IsIntegral Z] (i : Z ⟶ X) [IsClosedImmersion i]
    (η : Z) (hη : IsGenericPoint η (Set.univ : Set Z)) (F : X.Modules)
    (hkill : ∀ (U : X.Opens) (_hx : i η ∈ U)
      (r : Γ(X, U)) (s : Γ(F, U)),
      r ∈ (definingIdealOfHom i).obj (op U) → r • s = 0) :
    DCAG.ClosedImmersion.StalkKilledByMaximalIdeal F (i η) := by
  let : Module (X.presheaf.stalk (i η))
      (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf (i η)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val (i η)
  intro a ha s
  have ha0 : (i.stalkMap η).hom a = 0 := by
    rwa [← RingHom.mem_ker, ker_stalkMap_eq_maximalIdeal i η hη]
  obtain ⟨U, hxU, r, hrJ, hr⟩ :=
    exists_definingIdeal_section_germ_of_stalkMap_eq_zero i η a ha0
  obtain ⟨V, hxV, t, ht⟩ := TopCat.Presheaf.exists_germ_eq F.val.presheaf s
  have hxW : i η ∈ U ⊓ V := ⟨hxU, hxV⟩
  let rW : Γ(X, U ⊓ V) := X.presheaf.map (homOfLE inf_le_left).op r
  let tW : Γ(F, U ⊓ V) := F.val.presheaf.map (homOfLE inf_le_right).op t
  have hrW : X.presheaf.germ (U ⊓ V) (i η) hxW rW = a :=
    (TopCat.Presheaf.germ_res_apply X.presheaf _ (i η) hxW r).trans hr
  have htW : TopCat.Presheaf.germ F.val.presheaf (U ⊓ V) (i η) hxW tW = s :=
    (TopCat.Presheaf.germ_res_apply F.val.presheaf _ (i η) hxW t).trans ht
  have h := congrArg (TopCat.Presheaf.germ F.val.presheaf (U ⊓ V) (i η) hxW)
    (hkill _ hxW rW tW ((definingIdealOfHom i).map _ hrJ))
  rw [← hrW, ← htW]
  exact (PresheafOfModules.germ_smul F.val (i η) (U ⊓ V) hxW rW tW).symm.trans
    (h.trans (map_zero _))

end DCAG.AlgebraicGeometry.CoherentDevissage

end

end
