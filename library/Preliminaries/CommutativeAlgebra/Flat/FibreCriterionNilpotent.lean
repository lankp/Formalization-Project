/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/FibreCriterionNilpotent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Support
public import Preliminaries.CommutativeAlgebra.Flat.FibrewiseCriterionEssFPBase
public import Preliminaries.CommutativeAlgebra.Localization.Ideal
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Critère de platitude par fibres: locally nilpotent ideals

Let `R → S → S'` be ring maps, let `I ⊆ R` be a locally nilpotent ideal and let `M` be an
`S'`-module. Assume that `R → S` is of finite type, that `R → S'` is of finite presentation, that
`M` is a finitely presented `S'`-module, that `M/IM` is flat over `S/IS` and that `M` is flat over
`R`. Then `M` is flat over `S`, and `S_q` is flat and essentially of finite presentation over `R`
at every prime `q ⊆ S` with `M ⊗_S κ(q) ≠ 0`. Here `IM` is written `IS • ⊤` inside `M` viewed as an
`S`-module, "locally nilpotent" means that every element of `I` is nilpotent, and `S_q` is any
localization of `S` at `q` which is an `R`-algebra compatibly with `R → S`.

## References

* [Stacks Project, Tag 0CEL](https://stacks.math.columbia.edu/tag/0CEL)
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

/-- A localization of a finitely presented `R`-algebra is essentially of finite presentation
over `R`. -/
theorem RingHom.EssentiallyOfFinitePresentation.of_isLocalization {R C S : Type*} [CommRing R]
    [CommRing C] [CommRing S] [Algebra R C] [Algebra C S] [Algebra R S] [IsScalarTower R C S]
    [Algebra.FinitePresentation R C] (U : Submonoid C) [IsLocalization U S] :
    (algebraMap R S).EssentiallyOfFinitePresentation := by
  obtain ⟨A, _, _, _, _, _, U', _⟩ := essFP_reuniverse (R := R) (T := S) C U
  have h := IsScalarTower.algebraMap_eq R A S
  let := (algebraMap R S).toAlgebra
  refine ⟨A, inferInstance, inferInstance, inferInstance, ?_, inferInstance, U', inferInstance⟩
  exact IsScalarTower.of_algebraMap_eq' h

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
  have : IsScalarTower R A S₂ := IsScalarTower.of_algebraMap_eq' <| by
    change (e : S →+* S₂).comp f = ((e : S →+* S₂).comp (algebraMap A S)).comp (algebraMap R A)
    rw [RingHom.comp_assoc, ← h]
    rfl
  have : IsLocalization T S₂ := (IsLocalization.isLocalization_iff_of_ringEquiv T e).mp hloc
  exact RingHom.EssentiallyOfFinitePresentation.of_isLocalization (C := A) T

end
