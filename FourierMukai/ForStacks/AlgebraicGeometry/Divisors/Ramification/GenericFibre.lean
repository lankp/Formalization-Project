/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Ramification.GenericStalks
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Sections

/-!
# The generic fibre of a finite morphism

## Main definitions

* `AlgebraicGeometry.preimageGerms`: the functions on an inverse image as rational functions.

## Main results

* `AlgebraicGeometry.isLocalization_preimageGerms`: the rational functions on `V` are the
  localization of the functions on the inverse image of an affine open subset.
* `AlgebraicGeometry.finite_functionFieldPullback`: they are finite over the function field of `W`.
-/

public section

open TopologicalSpace AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry

variable {W V : Scheme.{u}} (g : V ⟶ W) [IsFinite g] [IsIntegral W] [IsNormal W]
  [IsLocallyNoetherian W] [IsNoetherian V] [IsNormal V]
  (hg : IsMaximallyDominating g) {U : W.Opens}

omit [IsFinite g] [IsNormal W] [IsLocallyNoetherian W] [IsNoetherian V] [IsNormal V] in
variable (U) in
/-- The functions on $g^{-1}U$ as rational functions on `V`. -/
@[expose] noncomputable def preimageGerms [Nonempty U] : Γ(V, g ⁻¹ᵁ U) →+* V.GenericFunctions :=
  RingHom.pi fun ζ ↦ (V.presheaf.germ _ ζ.1 (genericPoints_mem_preimage g hg ζ)).hom

omit [IsFinite g] [IsNormal W] [IsLocallyNoetherian W] [IsNoetherian V] [IsNormal V] in
/-- The definition of `preimageGerms`. -/
theorem preimageGerms_apply [Nonempty U] (c : Γ(V, g ⁻¹ᵁ U)) (ζ : genericPoints V) :
    preimageGerms g hg U c ζ =
      V.presheaf.germ _ ζ.1 (genericPoints_mem_preimage g hg ζ) c := rfl

omit [IsFinite g] [IsNormal W] [IsLocallyNoetherian W] [IsNoetherian V] [IsNormal V] in
/-- `preimageGerms` is compatible with the pullback of the function field of `W`. -/
theorem preimageGerms_app [Nonempty U] (hη : genericPoint W ∈ U) (b : Γ(W, U)) :
    preimageGerms g hg U (g.app U b) =
      g.functionFieldPullback hg (W.presheaf.germ U _ hη b) :=
  funext fun ζ ↦ (functionFieldPullback_germ g hg hη b ζ).symm

omit [IsFinite g] [IsNormal W] [IsLocallyNoetherian W] [IsNoetherian V] in
/-- A function on $g^{-1}U$ is determined by its germs at the generic points of `V`. -/
theorem preimageGerms_injective [Nonempty U] : Function.Injective (preimageGerms g hg U) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  exact eq_of_forall_germ_genericPoints_eq fun ζ _ ↦ (congrFun hc ζ).trans (map_zero _).symm

/-- The ring of rational functions on `V` is the localization of the functions on $g^{-1}U$ at the
nonzero functions on the affine open subset `U`. -/
theorem isLocalization_preimageGerms (hU : IsAffineOpen U) [Nonempty U] :
    letI : Algebra Γ(W, U) Γ(V, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
    letI : Algebra Γ(V, g ⁻¹ᵁ U) V.GenericFunctions := (preimageGerms g hg U).toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid Γ(V, g ⁻¹ᵁ U) (nonZeroDivisors Γ(W, U)))
      V.GenericFunctions := by
  let : Algebra Γ(W, U) Γ(V, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  let : Algebra Γ(V, g ⁻¹ᵁ U) V.GenericFunctions := (preimageGerms g hg U).toAlgebra
  have hη : genericPoint W ∈ U := (genericPoint_spec W).mem_open_set_iff U.2 |>.2 (by
    simpa [Set.nonempty_iff_ne_empty] using (Set.nonempty_coe_sort.1 ‹Nonempty U›))
  refine (isLocalization_iff _ _).2 ⟨?_, fun l ↦ ?_, fun h ↦ ?_⟩
  · rintro ⟨_, b, hb, rfl⟩
    change IsUnit (preimageGerms g hg U (g.app U b))
    rw [preimageGerms_app g hg hη]
    exact (germ_genericPoint_ne_zero hη (nonZeroDivisors.ne_zero hb)).isUnit.map
      (g.functionFieldPullback hg).hom
  · obtain ⟨b, hb, c, hc⟩ := exists_app_mul_eq_germ g hg hU l
    exact ⟨⟨c, _, b, mem_nonZeroDivisors_of_ne_zero hb, rfl⟩,
      (mul_comm _ _).trans (funext hc)⟩
  · exact ⟨1, congrArg _ (preimageGerms_injective g hg h)⟩

/-- The ring of rational functions on `V` is finite over the function field of `W`. -/
theorem finite_functionFieldPullback : (g.functionFieldPullback hg).hom.Finite := by
  obtain ⟨U, hU, hη, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := genericPoint W) (U := ⊤) trivial
  have : Nonempty U := ⟨⟨_, hη⟩⟩
  let : Algebra Γ(W, U) Γ(V, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  have := (IsFinite.finite_app (f := g) U hU)
  have : Module.Finite Γ(W, U) Γ(V, g ⁻¹ᵁ U) := this
  let : Algebra Γ(V, g ⁻¹ᵁ U) V.GenericFunctions := (preimageGerms g hg U).toAlgebra
  have := isLocalization_preimageGerms g hg hU
  let : Algebra Γ(W, U) W.functionField := (W.presheaf.germ U _ hη).hom.toAlgebra
  have : IsFractionRing Γ(W, U) W.functionField :=
    functionField_isFractionRing_of_isAffineOpen W U hU
  let : Algebra W.functionField V.GenericFunctions := (g.functionFieldPullback hg).hom.toAlgebra
  let : Algebra Γ(W, U) V.GenericFunctions := ((g.functionFieldPullback hg).hom.comp
    (W.presheaf.germ U _ hη).hom).toAlgebra
  have : IsScalarTower Γ(W, U) W.functionField V.GenericFunctions := .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(W, U) Γ(V, g ⁻¹ᵁ U) V.GenericFunctions :=
    .of_algebraMap_eq fun b ↦ (preimageGerms_app g hg hη b).symm
  exact Module.Finite.of_isLocalization Γ(W, U) Γ(V, g ⁻¹ᵁ U) (nonZeroDivisors Γ(W, U))

end AlgebraicGeometry
