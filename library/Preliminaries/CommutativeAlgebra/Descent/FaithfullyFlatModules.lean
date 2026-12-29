/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Descent/FaithfullyFlatModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import Mathlib.RingTheory.Finiteness.Descent
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Descent of modules along a flat ring map

Let `R → S` be a ring map and let `N` be an `S`-module. A *descent datum* on `N` is an `S`-linear
coaction `N →ₗ[S] S ⊗[R] N` which is counital and coassociative, i.e. precisely a coalgebra over
the comonad on `S`-modules induced by the adjunction between extension and restriction of scalars
along `R → S`. It is the normalised form of the more familiar gluing isomorphism
`N ⊗[R] S ≅ S ⊗[R] N` together with its cocycle condition.

Two further consequences of flatness are recorded here because they are the ring-level content of
quasi-coherence statements: flat base change commutes with kernels, and membership in the image of
a map is detected by a faithfully flat base change.

Given such a datum, the *descended module* is the `R`-submodule
`{n : N | coaction n = 1 ⊗ₜ n}` of `N`. The main theorem is that for `S` flat over `R` the
inclusion of the descended module exhibits `N` as the base change of an `R`-module: descent data
along a flat ring map are effective.

When `S` is moreover faithfully flat over `R`, the construction is inverse to base change: for an
`R`-module `M` the module `S ⊗[R] M` carries a canonical descent datum whose descended module is
exactly the image of `M`. Equivalently, the Amitsur (descent) complex
`M → S ⊗[R] M → S ⊗[R] S ⊗[R] M` is exact, which in the mirror-image spelling says that
`M ⊗[R] S` is the equalizer of the two coaction maps into `M ⊗[R] (S ⊗[R] S)`. The case `M = R`
of this is Mathlib's `Algebra.IsEffective.of_faithfullyFlat`.

## Main definitions

* `Module.Descent.counit`: for an `S`-module `N`, the `S`-linear map `S ⊗[R] N →ₗ[S] N`
  given by `s ⊗ₜ n ↦ s • n`.
* `Module.Descent.Datum`: a descent datum on an `S`-module relative to `R → S`.
* `Module.Descent.Datum.descended`: the `R`-submodule of `N` cut out by a descent datum.
* `Module.Descent.baseChange`: the canonical descent datum on a base-changed module.

## Main results

* `Module.Descent.Datum.isBaseChange`: for `S` flat over `R`, the inclusion of the descended
  module exhibits `N` as the base change of the descended module. This is effectivity of descent.
* `Module.Descent.Datum.equivBaseChange`: the same statement as an `S`-linear equivalence
  `S ⊗[R] descended ≃ₗ[S] N`.
* `Module.Descent.descended_baseChange`: exactness of the Amitsur complex, in the form that the
  equalizer of the two coactions on `S ⊗[R] M` is the image of `M`.
* `Module.Descent.exact_mk_one` and `Module.Descent.exact_lTensor_includeLeftSubRight`: exactness
  of the Amitsur complex `M → M ⊗[R] S → M ⊗[R] (S ⊗[R] S)`, in the two mirror-image spellings.
  The latter generalises `Algebra.IsEffective.of_faithfullyFlat` from the module `R` to an
  arbitrary module `M`.
* `Module.Descent.mem_range_of_one_tmul_mem_range` and
  `Module.Descent.surjective_of_forall_one_tmul_mem_range`: membership in the image of a map, and
  hence its surjectivity, is detected by a faithfully flat base change.

## References

* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open TensorProduct

namespace Module.Descent

variable (R : Type*) [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
variable (N : Type*) [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

/-- For an `S`-module `N`, the `S`-linear map `S ⊗[R] N →ₗ[S] N` given by `s ⊗ₜ n ↦ s • n`.
This is the counit at `N` of the comonad on `S`-modules induced by extension and restriction of
scalars along `R → S`. -/
noncomputable def counit : S ⊗[R] N →ₗ[S] N :=
  AlgebraTensorModule.lift (LinearMap.restrictScalarsₗ R S N N S ∘ₗ LinearMap.lsmul S N)

/-- `Module.Descent.counit` on a pure tensor. -/
@[simp]
lemma counit_tmul (s : S) (n : N) : counit R S N (s ⊗ₜ[R] n) = s • n := rfl

omit [Module S N] [IsScalarTower R S N] in
/-- The counit of the comonad is a retraction of its comultiplication. -/
lemma counit_comp_lTensor_mk_one :
    counit R S (S ⊗[R] N) ∘ₗ AlgebraTensorModule.lTensor S S (TensorProduct.mk R S N 1) =
      LinearMap.id := by
  ext; simp

variable {R S N}

/-- A descent datum on the `S`-module `N` relative to a ring map `R → S`: an `S`-linear coaction
`N →ₗ[S] S ⊗[R] N` which is counital and coassociative. This is exactly a coalgebra over the
comonad on `S`-modules induced by extension and restriction of scalars along `R → S`, and is the
normalised form of a gluing isomorphism `N ⊗[R] S ≅ S ⊗[R] N` satisfying the cocycle condition. -/
structure Datum (R S N : Type*) [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup N]
    [Module R N] [Module S N] [IsScalarTower R S N] where
  /-- The coaction of the descent datum. -/
  coaction : N →ₗ[S] S ⊗[R] N
  /-- Counitality: composing the coaction with `s ⊗ₜ n ↦ s • n` is the identity. -/
  counit_coaction (n : N) : counit R S N (coaction n) = n
  /-- Coassociativity, the normalised form of the cocycle condition. -/
  coassoc (n : N) :
    AlgebraTensorModule.lTensor S S (coaction.restrictScalars R) (coaction n) =
      AlgebraTensorModule.lTensor S S (TensorProduct.mk R S N 1) (coaction n)

namespace Datum

variable (d : Datum R S N)

/-- The `S`-submodule of `S ⊗[R] N` on which the two coactions
`S ⊗[R] N → S ⊗[R] (S ⊗[R] N)` agree. It is the base change of `Datum.descended`. -/
noncomputable def eqSubmodule : Submodule S (S ⊗[R] N) :=
  LinearMap.eqLocus (AlgebraTensorModule.lTensor S S (d.coaction.restrictScalars R))
    (AlgebraTensorModule.lTensor S S (TensorProduct.mk R S N 1))

/-- Membership in `Module.Descent.Datum.eqSubmodule` unfolded. -/
lemma mem_eqSubmodule_iff {x : S ⊗[R] N} :
    x ∈ d.eqSubmodule ↔
      AlgebraTensorModule.lTensor S S (d.coaction.restrictScalars R) x =
        AlgebraTensorModule.lTensor S S (TensorProduct.mk R S N 1) x := Iff.rfl

/-- Coassociativity says exactly that the coaction lands in `Datum.eqSubmodule`. -/
lemma coaction_mem (n : N) : d.coaction n ∈ d.eqSubmodule := d.coassoc n

/-- Base changing the coaction and then applying the counit is the same as applying the counit
and then the coaction. -/
lemma counit_comp_lTensor_coaction :
    counit R S (S ⊗[R] N) ∘ₗ AlgebraTensorModule.lTensor S S (d.coaction.restrictScalars R) =
      d.coaction ∘ₗ counit R S N := by
  ext; simp

/-- On `Datum.eqSubmodule` the counit is a left inverse of the coaction. -/
lemma coaction_counit {x : S ⊗[R] N} (hx : x ∈ d.eqSubmodule) :
    d.coaction (counit R S N x) = x := by
  have h₁ := congr($(d.counit_comp_lTensor_coaction) x)
  have h₂ := congr($(counit_comp_lTensor_mk_one R S N) x)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq] at h₁ h₂
  rw [← h₁, d.mem_eqSubmodule_iff.1 hx, h₂]

/-- The counit identifies `Datum.eqSubmodule` with `N`. -/
noncomputable def eqSubmoduleEquiv : d.eqSubmodule ≃ₗ[S] N :=
  LinearEquiv.ofLinearMap (counit R S N ∘ₗ d.eqSubmodule.subtype)
    (LinearMap.codRestrict _ d.coaction d.coaction_mem)
    (by ext n; exact d.counit_coaction n)
    (by ext x; simpa using d.coaction_counit x.2)

/-- `Module.Descent.Datum.eqSubmoduleEquiv` is induced by the counit. -/
@[simp]
lemma eqSubmoduleEquiv_apply (x : d.eqSubmodule) :
    d.eqSubmoduleEquiv x = counit R S N (x : S ⊗[R] N) := rfl

/-- The `R`-module descended from a descent datum: the `R`-submodule of `N` on which the coaction
agrees with `n ↦ 1 ⊗ₜ n`. -/
noncomputable def descended : Submodule R N :=
  LinearMap.eqLocus (d.coaction.restrictScalars R) (TensorProduct.mk R S N 1)

/-- Membership in `Module.Descent.Datum.descended` is the coaction equation: the descended
module is cut out as the locus where the coaction agrees with `n ↦ 1 ⊗ₜ n`. -/
lemma mem_descended_iff {n : N} : n ∈ d.descended ↔ d.coaction n = (1 : S) ⊗ₜ[R] n :=
  LinearMap.mem_eqLocus

section Flat

variable [Module.Flat R S]

/-- **Effectivity of flat descent for modules**, as an explicit isomorphism: for `S` flat over `R`,
base changing the descended module of a descent datum recovers `N`. -/
noncomputable def equivBaseChange : S ⊗[R] d.descended ≃ₗ[S] N :=
  LinearMap.tensorEqLocusEquiv S S (d.coaction.restrictScalars R) (TensorProduct.mk R S N 1) ≪≫ₗ
    d.eqSubmoduleEquiv

/-- `Module.Descent.Datum.equivBaseChange` on a pure tensor. -/
@[simp]
lemma equivBaseChange_tmul (s : S) (m : d.descended) :
    d.equivBaseChange (s ⊗ₜ[R] m) = s • (m : N) := by
  change counit R S N ((LinearMap.tensorEqLocus S S (d.coaction.restrictScalars R)
      (TensorProduct.mk R S N 1) (s ⊗ₜ[R] m) : S ⊗[R] N)) = s • (m : N)
  rw [LinearMap.tensorEqLocus_coe]
  rfl

/-- **Effectivity of flat descent for modules.** For `S` flat over `R`, the inclusion of the
module descended from a descent datum on an `S`-module `N` exhibits `N` as the base change of
that `R`-module along `R → S`. -/
theorem isBaseChange : IsBaseChange S d.descended.subtype :=
  IsBaseChange.of_equiv d.equivBaseChange (by simp)

end Flat

end Datum

section BaseChange

variable (R S) (M : Type*) [AddCommGroup M] [Module R M]

/-- The two base-changed coactions out of `S ⊗[R] (S ⊗[R] M)` agree after composing with
`s ⊗ₜ m ↦ s ⊗ₜ 1 ⊗ₜ m`. This is coassociativity of the canonical descent datum on a base
change. -/
lemma lTensor_mk_one_comp_lTensor_mk_one :
    AlgebraTensorModule.lTensor S S
        ((AlgebraTensorModule.lTensor S S (TensorProduct.mk R S M 1)).restrictScalars R) ∘ₗ
      AlgebraTensorModule.lTensor S S (TensorProduct.mk R S M 1) =
    AlgebraTensorModule.lTensor S S (TensorProduct.mk R S (S ⊗[R] M) 1) ∘ₗ
      AlgebraTensorModule.lTensor S S (TensorProduct.mk R S M 1) := by
  ext; simp

/-- The canonical descent datum on a base-changed module `S ⊗[R] M`, with coaction
`s ⊗ₜ m ↦ s ⊗ₜ 1 ⊗ₜ m`. Under the comonadic description of descent data this is the image of `M`
under the comparison functor. -/
noncomputable def baseChange : Datum R S (S ⊗[R] M) where
  coaction := AlgebraTensorModule.lTensor S S (TensorProduct.mk R S M 1)
  counit_coaction n := congr($(counit_comp_lTensor_mk_one R S M) n)
  coassoc n := congr($(lTensor_mk_one_comp_lTensor_mk_one R S M) n)

/-- The coaction of the canonical descent datum on a pure tensor. -/
@[simp]
lemma baseChange_coaction_tmul (s : S) (m : M) :
    (baseChange R S M).coaction (s ⊗ₜ[R] m) = s ⊗ₜ[R] ((1 : S) ⊗ₜ[R] m) := rfl

/-- The image of `M` in `S ⊗[R] M` lies in the module descended from the canonical datum. -/
lemma mk_one_mem_descended_baseChange (m : M) :
    (1 : S) ⊗ₜ[R] m ∈ (baseChange R S M).descended := by
  rw [Datum.mem_descended_iff, baseChange_coaction_tmul]

/-- The canonical `R`-linear map from `M` to the module descended from the canonical descent datum
on `S ⊗[R] M`. -/
noncomputable def toDescendedBaseChange : M →ₗ[R] (baseChange R S M).descended :=
  LinearMap.codRestrict _ (TensorProduct.mk R S M 1) (mk_one_mem_descended_baseChange R S M)

/-- `Module.Descent.toDescendedBaseChange` followed by the inclusion into `S ⊗[R] M`. -/
@[simp]
lemma coe_toDescendedBaseChange (m : M) :
    (toDescendedBaseChange R S M m : S ⊗[R] M) = (1 : S) ⊗ₜ[R] m := rfl

section Flat

variable [Module.Flat R S]

/-- Base changing `Module.Descent.toDescendedBaseChange` and then identifying the base change of
the descended module with `S ⊗[R] M` is the identity. -/
lemma equivBaseChange_lTensor_toDescendedBaseChange (x : S ⊗[R] M) :
    (baseChange R S M).equivBaseChange
      (LinearMap.lTensor S (toDescendedBaseChange R S M) x) = x := by
  have h : ((baseChange R S M).equivBaseChange.toLinearMap.restrictScalars R) ∘ₗ
      LinearMap.lTensor S (toDescendedBaseChange R S M) = LinearMap.id := by
    ext; simp [TensorProduct.smul_tmul']
  simpa using congr($h x)

end Flat

section FaithfullyFlat

variable [Module.FaithfullyFlat R S]

/-- For `S` faithfully flat over `R`, the canonical map from `M` to the module descended from the
canonical descent datum on `S ⊗[R] M` is bijective. -/
theorem bijective_toDescendedBaseChange :
    Function.Bijective (toDescendedBaseChange R S M) := by
  rw [← Module.FaithfullyFlat.lTensor_bijective_iff_bijective R S]
  have h : ((LinearMap.lTensor S (toDescendedBaseChange R S M)) :
      S ⊗[R] M → S ⊗[R] (baseChange R S M).descended) =
      (baseChange R S M).equivBaseChange.symm := by
    funext x
    exact ((baseChange R S M).equivBaseChange.symm_apply_eq.2
      (equivBaseChange_lTensor_toDescendedBaseChange R S M x).symm).symm
  rw [h]
  exact (baseChange R S M).equivBaseChange.symm.bijective

/-- **Exactness of the Amitsur complex**, in equalizer form: for `S` faithfully flat over `R`, the
submodule of `S ⊗[R] M` on which the two coactions into `S ⊗[R] (S ⊗[R] M)` agree is the image of
`M`. -/
theorem descended_baseChange :
    (baseChange R S M).descended = LinearMap.range (TensorProduct.mk R S M 1) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨m, hm⟩ := (bijective_toDescendedBaseChange R S M).surjective ⟨x, hx⟩
    exact ⟨m, congrArg Subtype.val hm⟩
  · rintro x ⟨m, rfl⟩
    exact mk_one_mem_descended_baseChange R S M m

/-- **Exactness of the Amitsur complex** `M → S ⊗[R] M → S ⊗[R] (S ⊗[R] M)`, for `S` faithfully
flat over `R`. The two maps out of `S ⊗[R] M` are `s ⊗ₜ m ↦ s ⊗ₜ 1 ⊗ₜ m` and `x ↦ 1 ⊗ₜ x`. -/
theorem exact_mk_one :
    Function.Exact (TensorProduct.mk R S M 1)
      ((AlgebraTensorModule.lTensor S S (TensorProduct.mk R S M 1)).restrictScalars R -
        TensorProduct.mk R S (S ⊗[R] M) 1) := by
  intro x
  rw [LinearMap.sub_apply, sub_eq_zero]
  exact (SetLike.ext_iff.1 (descended_baseChange R S M) x).trans LinearMap.mem_range

end FaithfullyFlat

end BaseChange

section Image

variable (R S) [Module.FaithfullyFlat R S]
variable {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- Membership in the image of an `R`-linear map is detected by a faithfully flat base change: if
`1 ⊗ₜ m'` lies in the image of the base change of `f`, then `m'` lies in the image of `f`.

Over an affine base this is the ring-level content of surjectivity on global sections of a locally
surjective map of quasi-coherent modules: local liftability of a single section forces that
section to be globally a value. -/
theorem mem_range_of_one_tmul_mem_range (f : M →ₗ[R] M') {m' : M'}
    (h : (1 : S) ⊗ₜ[R] m' ∈ LinearMap.range (LinearMap.lTensor S f)) :
    m' ∈ LinearMap.range f := by
  obtain ⟨y, hy⟩ := h
  have key : LinearMap.lTensor S (LinearMap.range f).mkQ ((1 : S) ⊗ₜ[R] m') = 0 := by
    rw [← hy, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      show (LinearMap.range f).mkQ ∘ₗ f = 0 from
        LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩]
    simp
  rw [LinearMap.lTensor_tmul] at key
  exact (Submodule.Quotient.mk_eq_zero _).1
    ((Module.FaithfullyFlat.one_tmul_eq_zero_iff R (M' ⧸ LinearMap.range f) (A := S) _).1 key)

end Image

end Module.Descent
