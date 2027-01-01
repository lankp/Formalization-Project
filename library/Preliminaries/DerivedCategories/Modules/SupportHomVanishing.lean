/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Perfect.Support

/-!
# Vanishing of tensor products and of derived homomorphisms

Let `R` be a Noetherian ring and let `E` be an object of `D(R)` whose support, the set of the primes
`p` with `κ(p) ⊗ E ≠ 0`, is a union of closed subsets of `Spec R`.  Then `E ⊗ F = 0` if and only if
`RHom(E, F) = 0`, for every `F ∈ D(R)`.

## Main definitions

* `DerivedCategory.derivedHomKernel`: the objects `C` with `RHom(C, F) = 0`.

## Main results

* `DerivedCategory.prop_iff_forall_residueFieldObj`: an object lies in a localizing subcategory if
  and only if the residue fields of its support do ([ILN15, Proposition A.2]).
* `DerivedCategory.isZero_tensorObj_iff_isZero_rightAdjoint_obj`: if the support of `E` is a union
  of closed subsets, then `E ⊗ F = 0` if and only if `RHom(E, F) = 0` ([ILN15, Proposition A.3
  (i)]).

## References

* [ILN15] S. B. Iyengar, J. Lipman, A. Neeman, *Relation between two twisted inverse image
  pseudofunctors in duality theory*, Compos. Math. 151 (2015), Appendix A.
* [Nee92] A. Neeman, *The chromatic tower for `D(R)`*, Topology 31 (1992), Section 2.

## Tags

derived category, support, localizing subcategory, derived Hom
-/

@[expose] public section

universe u

open CategoryTheory Limits Pretriangulated MonoidalCategory DCAG.Perfect
  ZeroObject
open scoped DerivedCategory.DerivedTensor

namespace DerivedCategory

variable {R : Type u} [CommRing R]

attribute [local instance] HasDerivedCategory.standard

/-- The objects `C` of `D(R)` with `RHom(C, F) = 0`, that is, such that every morphism `G ⊗ C ⟶ F`
is zero. -/
def derivedHomKernel (F : DerivedCategory (ModuleCat.{u} R)) :
    ObjectProperty (DerivedCategory (ModuleCat.{u} R)) :=
  fun C ↦ ∀ (G : DerivedCategory (ModuleCat.{u} R)) (x : G ⊗ C ⟶ F), x = 0

section

variable (F : DerivedCategory (ModuleCat.{u} R))

/-- A right adjoint of `- ⊗ C`, that is, `RHom(C, -)`, vanishes at `F` if and only if every morphism
`G ⊗ C ⟶ F` is zero. -/
theorem isZero_rightAdjoint_obj_iff {C : DerivedCategory (ModuleCat.{u} R)}
    {H : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R)}
    (adj : tensorRight C ⊣ H) : IsZero (H.obj F) ↔ derivedHomKernel F C := by
  refine ⟨fun h G x ↦ (adj.homEquiv G F).injective (h.eq_of_tgt _ _), fun h ↦ ?_⟩
  rw [IsZero.iff_id_eq_zero]
  exact (adj.homEquiv _ F).symm.injective ((h _ _).trans (h _ _).symm)

instance : (derivedHomKernel F).IsClosedUnderIsomorphisms where
  of_iso e h G x := by
    rw [← cancel_epi (G ◁ e.hom), comp_zero]
    exact h G _

/-- The objects `C` with `RHom(C, F) = 0` are closed under direct sums. -/
instance (J : Type u) : (derivedHomKernel F).IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := by
    rintro X ⟨h⟩ G x
    exact (isColimitOfPreserves (tensorLeft G) h.isColimit).hom_ext fun j ↦
      (h.prop_diag_obj j G _).trans comp_zero.symm

instance : (derivedHomKernel F).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun G _ ↦
    ((tensorLeft G).map_isZero (isZero_zero _)).eq_of_src _ _⟩
  isStableUnderShiftBy n := ⟨fun C h G x ↦ by
    let e : G⟦n⟧ ⊗ C ≅ G ⊗ C⟦n⟧ := β_ _ _ ≪≫ ((tensorLeft C).commShiftIso n).app G ≪≫
      (shiftFunctor _ n).mapIso (β_ _ _) ≪≫ (((tensorLeft G).commShiftIso n).app C).symm
    rw [← cancel_epi e.hom, comp_zero]
    exact h _ _⟩
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ fun G x ↦ by
    obtain ⟨y, hy⟩ := Triangle.yoneda_exact₂ _ ((tensorLeft G).map_distinguished T hT) x (h₁ G _)
    rw [hy]
    exact (congrArg _ (h₃ G y)).trans comp_zero

/-- For dual objects `C` and `C'`, `RHom(C, F) = 0` if and only if `F ⊗ C' = 0`. -/
theorem derivedHomKernel_iff_of_exactPairing (C C' : DerivedCategory (ModuleCat.{u} R))
    [ExactPairing C C'] : derivedHomKernel F C ↔ IsZero (F ⊗ C') :=
  (isZero_rightAdjoint_obj_iff F (tensorRightAdjunction C C')).symm

end

/-- If `κ(p) ⊗ C ≠ 0` and `C'` is a dual of `C`, then `κ(p) ⊗ C' ≠ 0`. -/
theorem not_isZero_residueFieldObj_tensorObj_of_exactPairing (p : PrimeSpectrum R)
    (C C' : DerivedCategory (ModuleCat.{u} R)) [ExactPairing C C']
    (h : ¬ IsZero (residueFieldObj p ⊗ C)) : ¬ IsZero (residueFieldObj p ⊗ C') := fun h' ↦ h <| by
  let P := (tensorLeft (residueFieldObj p)).kernel
  have h₁ : P ((C ⊗ C') ⊗ C) :=
    P.prop_of_iso (whiskerRightIso (β_ C C') C ≪≫ α_ _ _ _).symm (prop_tensorObj P h' (C ⊗ C))
  exact P.prop_of_retract
    { i := (λ_ C).inv ≫ η_ C C' ▷ C
      r := (α_ _ _ _).hom ≫ C ◁ ε_ C C' ≫ (ρ_ C).hom
      retract := by
        rw [Category.assoc, ExactPairing.evaluation_coevaluation_assoc]
        simp } h₁

variable [IsNoetherianRing R]

/-- **[ILN15, Proposition A.2]**: an object `E` of `D(R)` lies in a localizing subcategory if and
only if the residue fields of its support do. -/
theorem prop_iff_forall_residueFieldObj (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    [∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J)]
    (E : DerivedCategory (ModuleCat.{u} R)) :
    P E ↔ ∀ p, ¬ IsZero (residueFieldObj p ⊗ E) → P (residueFieldObj p) :=
  ⟨fun hE _ hp ↦ prop_residueFieldObj_of_not_isZero P hE hp,
    prop_of_residueFieldObj_of_not_isZero P E⟩

/-- Let `P` and `P'` be localizing subcategories of `D(R)` such that `P'` contains the dual of every
dualizable object of `P`.  If the support of `E` is a union of closed subsets of `Spec R` and `E`
lies in `P`, then `E` lies in `P'`. -/
theorem prop_of_forall_exactPairing (P P' : ObjectProperty (DerivedCategory (ModuleCat.{u} R)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    [∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J)]
    [P'.IsTriangulated] [P'.IsClosedUnderIsomorphisms]
    [∀ J : Type u, P'.IsClosedUnderColimitsOfShape (Discrete J)]
    (hP : ∀ (C C' : DerivedCategory (ModuleCat.{u} R)) [ExactPairing C C'], P C → P' C')
    {E : DerivedCategory (ModuleCat.{u} R)}
    (hE : StableUnderSpecialization {p : PrimeSpectrum R | ¬ IsZero (residueFieldObj p ⊗ E)})
    (h : P E) : P' E := by
  refine (prop_iff_forall_residueFieldObj P' E).2 fun p hp ↦ ?_
  obtain ⟨S, hS⟩ := (isNoetherianRing_iff_ideal_fg R).1 inferInstance p.asIdeal
  let C := DCAG.PseudoCoherence.iteratedSmulCone S.toList
  have hC : DCAG.Perfect.IsPerfect C :=
    DCAG.PseudoCoherence.isPerfect_iteratedSmulCone S.toList
  have hCp (q : PrimeSpectrum R) : IsZero (residueFieldObj q ⊗ C) ↔ ¬ p ≤ q := by
    rw [isZero_residueFieldObj_tensorObj_iteratedSmulCone_iff, ← PrimeSpectrum.asIdeal_le_asIdeal,
      ← hS, Ideal.span_le]
    simp [Set.subset_def]
  obtain ⟨C', ⟨_⟩⟩ := exists_exactPairing_of_isPerfect hC
  have h₁ : P C := (prop_iff_forall_residueFieldObj P C).2 fun q hq ↦
    (prop_iff_forall_residueFieldObj P E).1 h q (hE ((PrimeSpectrum.le_iff_specializes _ _).1
      (not_not.1 fun h' ↦ hq ((hCp q).2 h'))) hp)
  exact (prop_iff_forall_residueFieldObj P' C').1 (hP C C' h₁) p
    (not_isZero_residueFieldObj_tensorObj_of_exactPairing p C C' fun h' ↦ (hCp p).1 h' le_rfl)

/-- **[ILN15, Proposition A.3 (i)]**, over a ring: let the support of `E ∈ D(R)`, the set of the
primes `p` with `κ(p) ⊗ E ≠ 0`, be a union of closed subsets of `Spec R`.  Then `E ⊗ F = 0` if and
only if every morphism `G ⊗ E ⟶ F` is zero, that is, `RHom(E, F) = 0`. -/
theorem isZero_tensorObj_iff_derivedHomKernel {E : DerivedCategory (ModuleCat.{u} R)}
    (hE : StableUnderSpecialization {p : PrimeSpectrum R | ¬ IsZero (residueFieldObj p ⊗ E)})
    (F : DerivedCategory (ModuleCat.{u} R)) : IsZero (E ⊗ F) ↔ derivedHomKernel F E := by
  rw [(β_ E F).isZero_iff]
  refine ⟨prop_of_forall_exactPairing (tensorLeft F).kernel (derivedHomKernel F) ?_ hE,
    prop_of_forall_exactPairing (derivedHomKernel F) (tensorLeft F).kernel ?_ hE⟩
  · intro C C' _ hC
    have := BraidedCategory.exactPairing_swap C C'
    exact (derivedHomKernel_iff_of_exactPairing F C' C).2 hC
  · intro C C' _ hC
    exact (derivedHomKernel_iff_of_exactPairing F C C').1 hC

/-- **[ILN15, Proposition A.3 (i)]**, over a ring, for a right adjoint `H = RHom(E, -)` of `- ⊗ E`:
if the support of `E` is a union of closed subsets of `Spec R`, then `E ⊗ F = 0` if and only if
`H F = 0`. -/
theorem isZero_tensorObj_iff_isZero_rightAdjoint_obj {E : DerivedCategory (ModuleCat.{u} R)}
    (hE : StableUnderSpecialization {p : PrimeSpectrum R | ¬ IsZero (residueFieldObj p ⊗ E)})
    {H : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R)}
    (adj : tensorRight E ⊣ H) (F : DerivedCategory (ModuleCat.{u} R)) :
    IsZero (E ⊗ F) ↔ IsZero (H.obj F) :=
  (isZero_tensorObj_iff_derivedHomKernel hE F).trans (isZero_rightAdjoint_obj_iff F adj).symm

end DerivedCategory
