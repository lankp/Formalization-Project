/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.GenericFibre
public import StacksFrontier.AlgebraicGeometry.Curves.NodeStalkCharacterization
public import StacksFrontier.AlgebraicGeometry.CurveLocalRing.Basic
public import StacksFrontier.AlgebraicGeometry.Flatness.FlatteningFunctor.NonFlatLocusFibreDimension
public import StacksFrontier.AlgebraicGeometry.HQuasiProjectiveDimensionOne.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.IntegralSchemes
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionDominant
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.SchemeTheoreticImage
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization
public import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk
public import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Variety

/-!
# Proper flat models of curves

Let `S` be a regular integral scheme of dimension one with generic point `η`, and let `C` be a
proper integral curve over `κ(η)`.  The closure of `C` in a projective space over `S` is a proper
flat `S`-scheme with generic fibre `C`.

## Main results

* `AlgebraicGeometry.IsRegular.isPrincipalIdealRing_stalk`: the local rings of a regular integral
  scheme of dimension at most one are principal ideal domains.
* `AlgebraicGeometry.flat_of_isDominant_of_isPrincipalIdealRing_stalk`: a dominant morphism of
  integral schemes to such a scheme is flat.
* `AlgebraicGeometry.topologicalKrullDim_eq_add_of_isPullback_fromSpecResidueField`: the dimension
  of the source is the sum of the dimensions of the base and of the generic fibre.
* `AlgebraicGeometry.exists_isProper_flat_isPullback_fromSpecResidueField`: the model.

## References

* [Stacks Project, Tags 02JX, 081I, 0A26]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits
open Stacks.HQuasiProjectiveDimensionOne
  (isProjectiveMorphism_of_isProper_of_topologicalKrullDim_le_one)

namespace AlgebraicGeometry

universe u

/-- The local rings of a regular integral scheme of dimension at most one are principal ideal
domains: fields and discrete valuation rings. -/
theorem IsRegular.isPrincipalIdealRing_stalk {S : Scheme.{u}} [IsIntegral S] (hS : IsRegular S)
    (hd : topologicalKrullDim S ≤ 1) (s : S) : IsPrincipalIdealRing (S.presheaf.stalk s) := by
  have hreg : IsLocallyNoetherian S ∧ ∀ x : S, IsRegularLocalRing (S.presheaf.stalk x) :=
    ((isRegular_tfae S).out 1 2).1 hS
  have := hreg.1
  have h : ringKrullDim (S.presheaf.stalk s) ≤ 1 :=
    (ringKrullDim_stalk_le_topologicalKrullDim s).trans hd
  by_cases hf : IsField (S.presheaf.stalk s)
  · let := hf.toField
    infer_instance
  · have h₁ : ringKrullDim (S.presheaf.stalk s) = 1 := by
      have h₀ : ¬ ringKrullDim (S.presheaf.stalk s) ≤ 0 := fun h₀ ↦ by
        have : Ring.KrullDimLE 0 (S.presheaf.stalk s) := Ring.krullDimLE_iff.2 h₀
        exact hf Ring.KrullDimLE.isField_of_isDomain
      exact le_antisymm h (Order.succ_le_of_lt (lt_of_not_ge h₀))
    have : IsDiscreteValuationRing (S.presheaf.stalk s) :=
      ((isDiscreteValuationRing_tfae_of_ringKrullDim_eq_one _ h₁).out 1 3).1
      (hreg.2 s)
    infer_instance

/-- A dominant morphism from an integral scheme to an integral scheme all of whose local rings
are principal ideal domains is flat: the local rings of the source are torsion-free. -/
theorem flat_of_isDominant_of_isPrincipalIdealRing_stalk {Y S : Scheme.{u}} (f : Y ⟶ S)
    [IsIntegral Y] [IsIntegral S] [IsDominant f]
    (h : ∀ s : S, IsPrincipalIdealRing (S.presheaf.stalk s)) : Flat f := by
  refine Flat.of_stalkMap f fun y ↦ ?_
  have hall : ∀ y : Y, Function.Injective (f.stalkMap y) :=
    ((tfae_isDominant_of_isIntegral f).out 1 6).1 ‹_›
  have hinj := hall y
  have := h (f y)
  let : Algebra (S.presheaf.stalk (f y)) (Y.presheaf.stalk y) := (f.stalkMap y).hom.toAlgebra
  have : FaithfulSMul (S.presheaf.stalk (f y)) (Y.presheaf.stalk y) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  exact (inferInstance : Module.Flat (S.presheaf.stalk (f y)) (Y.presheaf.stalk y))

/-- Let `q : C ⟶ P` be a closed immersion and `a : P ⟶ Q` a flat quasi-compact monomorphism.
Then `C` is the inverse image along `a` of its scheme-theoretic image in `Q` (Stacks 081I). -/
theorem isPullback_toImage_of_flat_of_mono {C P Q : Scheme.{u}} (q : C ⟶ P) (a : P ⟶ Q)
    [IsClosedImmersion q] [Flat a] [Mono a] [QuasiCompact a] :
    IsPullback q (q ≫ a).toImage a (q ≫ a).imageι := by
  have hsnd : pullback.fst (q ≫ a) a ≫ q = pullback.snd (q ≫ a) a :=
    (cancel_mono a).1 ((Category.assoc _ _ _).trans pullback.condition)
  have : IsSplitEpi (pullback.fst (q ≫ a) a) :=
    .mk' ⟨pullback.lift (𝟙 C) q (Category.id_comp _), pullback.lift_fst _ _ _⟩
  have : IsIso (pullback.fst (q ≫ a) a) := isIso_of_mono_of_isSplitEpi _
  refine isPullback_of_isClosedImmersion _ _ _ _ (Scheme.Hom.toImage_imageι _).symm ?_
  rw [Scheme.IdealSheafData.ker_subschemeι, ← ker_pullback_snd_eq_comap, ← hsnd,
    Scheme.Hom.ker_comp_of_isIso]

/-- The dimension of the source of a closed dominant morphism of integral schemes, locally of
finite type over a locally Noetherian base, is the sum of the dimensions of the base and of the
generic fibre (Stacks 02JX). -/
theorem topologicalKrullDim_eq_add_of_isPullback_fromSpecResidueField {Y S C : Scheme.{u}}
    (f : Y ⟶ S) [IsIntegral Y] [IsIntegral S] [IsLocallyNoetherian S] [IsDominant f]
    [LocallyOfFiniteType f] (hf : IsClosedMap f) {s : S} (hs : f (genericPoint Y) = s)
    {q : C ⟶ Y} {c : C ⟶ Spec (S.residueField s)}
    (sq : IsPullback q c f (S.fromSpecResidueField s)) :
    topologicalKrullDim Y = topologicalKrullDim S + topologicalKrullDim C := by
  subst hs
  rw [topologicalKrullDim_eq_add_trdeg_of_isClosedMap f hf]
  congr 1
  let : Algebra S.functionField Y.functionField := (functionFieldMap f).toAlgebra
  let : Algebra (S.residueField (f (genericPoint Y))) (Y.residueField (genericPoint Y)) :=
    (f.residueFieldMap (genericPoint Y)).hom.toAlgebra
  have h : Algebra.trdeg S.functionField Y.functionField =
      Algebra.trdeg (S.residueField (f (genericPoint Y))) (Y.residueField (genericPoint Y)) :=
    Algebra.trdeg_eq_of_ringEquiv (genericResidueEquivOfDominant f) (genericResidueEquiv Y)
      fun a ↦ (DFunLike.congr_fun (residueFieldMap_comp_genericResidueEquivOfDominant f) a).symm
  refine (congrArg (fun t ↦ (Cardinal.toENat t : WithBot ℕ∞)) h).trans
    ((toENat_trdeg_eq_topologicalKrullDim_fiber f _
      f.isGenericPoint_asFiber_genericPoint).trans ?_)
  exact ((Scheme.homeoOfIso sq.isoPullback).isHomeomorph.topologicalKrullDim_eq _).symm

/-- **Models of curves.**  Let `S` be an integral locally Noetherian scheme all of whose local
rings are principal ideal domains, `η` its generic point, and `C` an integral proper scheme of
dimension at most one over `κ(η)`.  Then there are an integral scheme `Y` of dimension
`dim S + dim C` and a proper flat morphism `f : Y ⟶ S` with generic fibre `C`: the
scheme-theoretic closure of `C` in a projective space over `S`. -/
theorem exists_isProper_flat_isPullback_fromSpecResidueField {S : Scheme.{u}} [IsIntegral S]
    [IsLocallyNoetherian S] (hS : ∀ s : S, IsPrincipalIdealRing (S.presheaf.stalk s))
    {C : Scheme.{u}} (c : C ⟶ Spec (S.residueField (genericPoint S))) [IsProper c] [IsIntegral C]
    (hC : topologicalKrullDim C ≤ 1) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ S) (q : C ⟶ Y), IsIntegral Y ∧ IsProper f ∧ Flat f ∧
      topologicalKrullDim Y = topologicalKrullDim S + topologicalKrullDim C ∧
        IsPullback q c f (S.fromSpecResidueField (genericPoint S)) := by
  obtain ⟨n, i, _, hi⟩ := isProjectiveMorphism_of_isProper_of_topologicalKrullDim_le_one
    (k := S.residueField (genericPoint S)) c hC
  let j := S.fromSpecResidueField (genericPoint S)
  let a := projectiveSpaceOverMap n j
  have sqP : IsPullback a (projectiveSpaceOver n _ ↘ _) (projectiveSpaceOver n S ↘ S) j :=
    isPullback_projectiveSpaceOverMap n j
  have : Flat a := MorphismProperty.of_isPullback (P := @Flat) sqP.flip inferInstance
  have : QuasiCompact a :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) sqP.flip inferInstance
  have : Mono a := MorphismProperty.of_isPullback (P := .monomorphisms _) sqP.flip
    (inferInstanceAs (Mono j))
  have := isProper_projectiveSpaceOver n S
  let f : (i ≫ a).image ⟶ S := (i ≫ a).imageι ≫ (projectiveSpaceOver n S ↘ S)
  have sq : IsPullback (i ≫ a).toImage c f j :=
    hi ▸ (isPullback_toImage_of_flat_of_mono i a).flip.paste_vert sqP
  have : IsDominant f := by
    let x := genericPoint C
    have hx : f ((i ≫ a).toImage x) = genericPoint S := by
      rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
      exact Set.mem_singleton_iff.1
        ((S.range_fromSpecResidueField (genericPoint S)).subset (Set.mem_range_self (c x)))
    exact ⟨dense_iff_closure_eq.2 (Set.eq_univ_of_univ_subset ((genericPoint_spec S).def ▸
      closure_mono (Set.singleton_subset_iff.2 ⟨_, hx⟩)))⟩
  have hη : f (genericPoint (i ≫ a).image) = genericPoint S :=
    ((tfae_isDominant_of_isIntegral f).out 1 2).1 ‹_›
  refine ⟨_, f, (i ≫ a).toImage, inferInstance, inferInstance,
    flat_of_isDominant_of_isPrincipalIdealRing_stalk f hS,
    topologicalKrullDim_eq_add_of_isPullback_fromSpecResidueField f f.isClosedMap hη sq, sq⟩

end AlgebraicGeometry
