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
# The fibrewise criterion for flatness for a locally nilpotent ideal

Let `R → S → S'` be ring maps with `S` of finite type and `S'` of finite presentation over `R`, let
`I` be an ideal of `R` whose elements are nilpotent and let `M` be an `S'`-module of finite
presentation, flat over `R`, with `M/IM` flat over `S/IS`. Then `M` is flat over `S`, and `S_q` is
flat and essentially of finite presentation over `R` at every prime `q` of `S` with
`M ⊗_S κ(q) ≠ 0`.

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
