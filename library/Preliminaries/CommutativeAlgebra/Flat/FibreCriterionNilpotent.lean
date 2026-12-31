/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/FibreCriterionNilpotent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.Ideal
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriterionNonNoetherian
public import Preliminaries.CommutativeAlgebra.Flat.FibrewiseCriterionEssFPBase
public import Preliminaries.CommutativeAlgebra.Flat.FibrewiseCriterionEssFP
public import Preliminaries.CommutativeAlgebra.Jacobson.Ideal

/-!
# Two lemmas on flatness and essentially finite presentation

## Main results

* `Module.Flat.quotient_smul_top`: if `P` is flat over `A`, then `P/KP` is flat over `A/K`.
* `RingHom.EssentiallyOfFinitePresentation.comp_ringEquiv`: a ring map essentially of finite
  presentation, followed by an isomorphism of rings, is essentially of finite presentation.
-/

@[expose] public section

open TensorProduct

/-! ### Flatness of fibres -/

/-- If `P` is flat over `A`, then `P/KP` is flat over `A/K`. -/
theorem Module.Flat.quotient_smul_top {A P : Type*} [CommRing A] [AddCommGroup P] [Module A P]
    [Module.Flat A P] (K : Ideal A) : Module.Flat (A ⧸ K) (P ⧸ (K • ⊤ : Submodule A P)) := by
  exact Module.Flat.of_linearEquiv ((TensorProduct.quotTensorEquivQuotSMul P K)
    |>.extendScalarsOfSurjective (S := A ⧸ K) Ideal.Quotient.mk_surjective).symm

/-! ### Essential finite presentation -/

/-- Composing a ring map essentially of finite presentation with a ring isomorphism gives a ring
map essentially of finite presentation. -/
theorem RingHom.EssentiallyOfFinitePresentation.comp_ringEquiv {R S S₂ : Type*} [CommRing R]
    [CommRing S] [CommRing S₂] {f : R →+* S} (hf : f.EssentiallyOfFinitePresentation)
    (e : S ≃+* S₂) : ((e : S →+* S₂).comp f).EssentiallyOfFinitePresentation := by
  let := f.toAlgebra
  obtain ⟨A, _, _, _, _, _, T, hloc⟩ := hf
  have h := IsScalarTower.algebraMap_eq R A S
  let := ((e : S →+* S₂).comp f).toAlgebra
  let : Algebra A S₂ := ((e : S →+* S₂).comp (algebraMap A S)).toAlgebra
  have : IsScalarTower R A S₂ :=
    IsScalarTower.of_algebraMap_eq' (congrArg (e : S →+* S₂).comp h)
  have : IsLocalization T S₂ := (IsLocalization.isLocalization_iff_of_ringEquiv T e).mp hloc
  exact RingHom.EssentiallyOfFinitePresentation.of_isLocalization (C := A) T
