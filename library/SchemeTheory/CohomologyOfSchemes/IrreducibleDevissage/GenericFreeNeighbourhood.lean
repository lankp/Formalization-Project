/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IrreducibleDevissage/GenericFreeNeighbourhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import SchemeTheory.CohomologyOfSchemes.ClosedPushforward.GenericAnnihilator
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Freeness at the generic point of an integral scheme

Let `Z` be an integral scheme with generic point `ξ`.

## Main definitions

* `DCAG.AlgebraicGeometry.IrreducibleDevissage.restrictFunctorIsoOfOverIso`,
  `DCAG.AlgebraicGeometry.IrreducibleDevissage.overIsoOfRestrictIso`: an isomorphism of `G.over U`
  with a free module gives one of the restriction of `G` to `U`, and conversely.
* `DCAG.AlgebraicGeometry.IrreducibleDevissage.freeCoproductIso`: the direct sum of `r` copies of
  the structure sheaf is free.

## Main results

* `exists_isIso_restrictFunctor_free_near_genericPoint_of_isFinitePresentation`: a module of finite
  presentation on `Z` is free on a neighbourhood of `ξ`.
* `IrreducibleDevissage.exists_isIso_restrictFunctor_free_near_genericPoint`: the case of a coherent
  module on a locally Noetherian scheme.

## References

* [Stacks Project, Tag 0B8J](https://stacks.math.columbia.edu/tag/0B8J)
* [Stacks Project, Tag 01YE](https://stacks.math.columbia.edu/tag/01YE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SheafOfModules TopologicalSpace
open Opposite

universe u

namespace DCAG.AlgebraicGeometry.IrreducibleDevissage

variable {Z : Scheme.{u}}

/-! ### Transporting finiteness and a basis along a ring equivalence -/

/-- Let `e : K ≃+* L` be an isomorphism of rings and `M` a module over both with `e a • m = a • m`.
If `M` is finite over `L`, then it is finite over `K`. -/
theorem module_finite_of_ringEquiv {K L M : Type*} [Ring K] [Ring L] [AddCommGroup M]
    [Module K M] [Module L M] (e : K ≃+* L) (he : ∀ (a : K) (m : M), e a • m = a • m)
    (h : Module.Finite L M) : Module.Finite K M := by
  obtain ⟨S, hS⟩ := h.1
  refine ⟨⟨S, le_antisymm le_top fun m _ => ?_⟩⟩
  have key : ∀ y : M, y ∈ Submodule.span L (↑S : Set M) → y ∈ Submodule.span K (↑S : Set M) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span hz
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul l z _ hz =>
      rw [show l • z = e.symm l • z by rw [← he (e.symm l) z, e.apply_symm_apply]]
      exact Submodule.smul_mem _ _ hz
  exact key m (hS ▸ Submodule.mem_top)

/-- A finite module over a ring which is a field is free on a finite set. -/
theorem nonempty_linearEquiv_finsupp_of_isField {K V : Type u} [Ring K] [AddCommGroup V]
    [Module K V] (hK : IsField K) (hV : Module.Finite K V) :
    ∃ r : ℕ, Nonempty (V ≃ₗ[K] (ULift.{u} (Fin r) →₀ K)) :=
  let : Field K := hK.toField
  ⟨Module.finrank K V, ⟨((Module.finBasis K V).reindex Equiv.ulift.symm).repr⟩⟩

/-! ### The stalk at the generic point of an integral scheme -/

/-- The stalk of a module of finite type at the generic point of an integral scheme is free on a
finite set over the local ring. -/
theorem exists_nonempty_stalk_linearEquiv_finsupp_of_isGenericPoint [IsIntegral Z]
    (G : Z.Modules) [G.IsFiniteType] (ξ : Z) (hξ : IsGenericPoint ξ (Set.univ : Set Z)) :
    ∃ r : ℕ, Nonempty (ToType (TopCat.Presheaf.stalk G.val.presheaf ξ)
      ≃ₗ[ToType (TopCat.Presheaf.stalk Z.ringCatSheaf.obj ξ)]
        (ULift.{u} (Fin r) →₀ ToType (TopCat.Presheaf.stalk Z.ringCatSheaf.obj ξ))) := by
  let _ : Module (ToType (Z.presheaf.stalk ξ))
      (ToType (TopCat.Presheaf.stalk G.val.presheaf ξ)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := Z.presheaf) G.val ξ
  have hfin : Module.Finite (ToType (TopCat.Presheaf.stalk Z.ringCatSheaf.obj ξ))
      (ToType (TopCat.Presheaf.stalk G.val.presheaf ξ)) :=
    module_finite_of_ringEquiv (SemilinearStalk.commStalkRingEquiv Z.presheaf ξ)
      (fun a m => SemilinearStalk.comm_smul_eq Z.presheaf ξ G.val a m)
      (_root_.SheafOfModules.finite_stalk Z.sheaf G ξ)
  exact nonempty_linearEquiv_finsupp_of_isField
    ((SemilinearStalk.commStalkRingEquiv Z.presheaf ξ).toMulEquiv.isField
      (DCAG.ClosedImmersion.isField_stalk_of_isGenericPoint ξ hξ)) hfin

/-- A module of finite presentation on an integral scheme is free on a neighbourhood of the generic
point, as a module over the site of opens of the neighbourhood. -/
theorem exists_nonempty_over_iso_free_near_genericPoint_of_isFinitePresentation [IsIntegral Z]
    (G : Z.Modules) [G.IsFinitePresentation] (ξ : Z) (hξ : IsGenericPoint ξ (Set.univ : Set Z)) :
    ∃ (r : ℕ) (U : Z.Opens), ξ ∈ U ∧
      Nonempty (G.over U ≅ SheafOfModules.free.{u} (ULift.{u} (Fin r))) := by
  have : G.IsFiniteType :=
    (CoherentTFAE.isQuasicoherent_isFiniteType_of_isFinitePresentation G inferInstance).2
  obtain ⟨r, he⟩ := exists_nonempty_stalk_linearEquiv_finsupp_of_isGenericPoint G ξ hξ
  obtain ⟨U, hU, e⟩ :=
    DCAG.SheafOfModules.exists_iso_free_over_of_stalk_iso_free G inferInstance ξ r he
  exact ⟨r, U, hU, e⟩

/-! ### From `over U` to `restrictFunctor U.ι` -/

/-- The isomorphism of the restriction of `G` to `U` with that of a free module, for an isomorphism
of `G.over U` with a free module. -/
def restrictFunctorIsoOfOverIso (U : Z.Opens) (I : Type u) (G : Z.Modules)
    (eG : G.over U ≅ SheafOfModules.free.{u} (R := Z.ringCatSheaf.over U) I) :
    (Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.free.{u} (R := Z.ringCatSheaf) I) ≅
      (Scheme.Modules.restrictFunctor U.ι).obj G :=
  _root_.AlgebraicGeometry.Scheme.Modules.restrictFunctorObjFreeIso U.ι I ≪≫
    CoherenceCriteria.overEquivFreeIso Z U I ≪≫
    (Scheme.Modules.overEquiv U).functor.mapIso eG.symm ≪≫
      (Scheme.Modules.overFunctorEquiv U).app G

/-- The isomorphism of `G.over U` with a free module, for an isomorphism of the restriction of `G`
to `U` with a free module. -/
def overIsoOfRestrictIso (U : Z.Opens) (I : Type u) (G : Z.Modules)
    (eG : (Scheme.Modules.restrictFunctor U.ι).obj G ≅
      SheafOfModules.free.{u} (R := (U : Scheme.{u}).ringCatSheaf) I) :
    G.over U ≅ SheafOfModules.free.{u} (R := Z.ringCatSheaf.over U) I :=
  (Scheme.Modules.overEquiv U).functor.preimageIso
    ((Scheme.Modules.overFunctorEquiv U).app G ≪≫ eG ≪≫ CoherenceCriteria.overEquivFreeIso Z U I)

/-- The restriction of a module of finite presentation on an integral scheme to a neighbourhood of
the generic point is free. -/
theorem exists_isIso_restrictFunctor_free_near_genericPoint_of_isFinitePresentation
    [IsIntegral Z] (G : Z.Modules) [G.IsFinitePresentation]
    (ξ : Z) (hξ : IsGenericPoint ξ (Set.univ : Set Z)) :
    ∃ (r : ℕ) (U : Z.Opens), ξ ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj
          (SheafOfModules.free.{u} (R := Z.ringCatSheaf) (ULift.{u} (Fin r))) ≅
        (Scheme.Modules.restrictFunctor U.ι).obj G) := by
  obtain ⟨r, U, hU, ⟨eG⟩⟩ :=
    exists_nonempty_over_iso_free_near_genericPoint_of_isFinitePresentation G ξ hξ
  exact ⟨r, U, hU, ⟨restrictFunctorIsoOfOverIso U (ULift.{u} (Fin r)) G eG⟩⟩

/-- The restriction of a coherent module on an integral locally Noetherian scheme to a neighbourhood
of the generic point is free. -/
theorem exists_isIso_restrictFunctor_free_near_genericPoint
    [IsIntegral Z] [IsLocallyNoetherian Z] (G : Z.Modules) [G.IsCoherent]
    (ξ : Z) (hξ : IsGenericPoint ξ (Set.univ : Set Z)) :
    ∃ (r : ℕ) (U : Z.Opens), ξ ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj
          (SheafOfModules.free.{u} (R := Z.ringCatSheaf) (ULift.{u} (Fin r))) ≅
        (Scheme.Modules.restrictFunctor U.ι).obj G) := by
  have htfae := (CoherenceCriteria.coherent_tfae Z G).out 1 3
  have : G.IsFinitePresentation := htfae.mp inferInstance
  exact exists_isIso_restrictFunctor_free_near_genericPoint_of_isFinitePresentation G ξ hξ

/-! ### The free module on `ULift (Fin r)` as a finite coproduct -/

/-- The isomorphism of the direct sum of `r` copies of the structure sheaf with the free module on a
set with `r` elements. -/
def freeCoproductIso (Z : Scheme.{u}) (r : ℕ) :
    (∐ fun _ : Fin r => SheafOfModules.unit Z.ringCatSheaf) ≅
      SheafOfModules.free.{u} (R := Z.ringCatSheaf) (ULift.{u} (Fin r)) :=
  Sigma.whiskerEquiv (f := fun _ : Fin r => SheafOfModules.unit Z.ringCatSheaf)
    (g := fun _ : ULift.{u} (Fin r) => SheafOfModules.unit Z.ringCatSheaf)
    Equiv.ulift.symm fun _ => Iso.refl _

/-- A finite free module on a locally Noetherian scheme is coherent. -/
theorem isCoherent_free_ulift [IsLocallyNoetherian Z] (r : ℕ) :
    (SheafOfModules.free.{u} (R := Z.ringCatSheaf) (ULift.{u} (Fin r))).IsCoherent :=
  DCAG.SheafOfModules.isCoherent_sigma _ fun _ =>
    CoherenceCriteria.structureSheaf_isCoherent Z

end DCAG.AlgebraicGeometry.IrreducibleDevissage

end
