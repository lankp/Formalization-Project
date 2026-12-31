/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjEulerSequence/ZeroTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.ReduceModChar
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.Module.Localization.Exactness
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Topology
public import SchemeTheory.ConstructionsOfSchemes.ProjTrivialization.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.Twist
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.Unit

/-!
# The zeroth twist is the structure sheaf

Let `S` be a graded ring and `X = Proj S`. A section of `𝒪_X(0)` is a family of fractions `m / s`
with `m` and `s` homogeneous of the same degree, that is, a section of `𝒪_X`. This gives an
isomorphism `𝒪_X(0) ≅ 𝒪_X` of sheaves of modules.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjEulerSequence.zeroTwistEquiv`: the linear isomorphism on the sections
  over an open.
* `DCAG.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit`: the isomorphism
  `𝒪_X(0) ≅ 𝒪_X`.

## Main results

* `DCAG.AlgebraicGeometry.ProjEulerSequence.isIso_twistUnitMap`: the unit `𝒪_X ⟶ 𝒪_X(0)` of the
  graded algebra of twists is an isomorphism.

## References

* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
* [Stacks Project, Tag 0FMH](https://stacks.math.columbia.edu/tag/0FMH)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjTrivialization

namespace DCAG.AlgebraicGeometry.ProjEulerSequence

universe u w

variable {S : Type u} [CommRing S] {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- The underlying ideal of a point of `Proj 𝒮` is prime. -/
local instance (x : ProjectiveSpectrum.top 𝒮) : x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

omit [GradedRing 𝒮] in
/-- The piece of degree `k` of the zeroth twist is the piece of degree `k` of the grading. -/
lemma mem_of_mem_twistGrading_zero {k : ℕ} {m : S}
    (hm : m ∈ twistGrading (S := S) 𝒮 0 (k : ℤ)) : m ∈ 𝒮 k := by
  simpa using hm

/-- The values of a section of the structure sheaf form a section of `𝒪_X(0)`. -/
lemma val_mem_moduleSections (U : Opens (ProjectiveSpectrum.top 𝒮))
    (r : (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj.obj (op U)) :
    (fun x : U ↦ HomogeneousLocalization.val (r.1 x)) ∈
      moduleSections 𝒮 (twistGrading (S := S) 𝒮 0) U := by
  intro x
  obtain ⟨V, hxV, iV, k, num, den, hden, hw⟩ := r.2 x
  refine ⟨V, hxV, iV, k, num.1, den.1,
    mem_integerGrading_natCast 𝒮 num.2, den.2, hden, fun y ↦ ?_⟩
  have hwy : r.1 (iV y) = HomogeneousLocalization.mk ⟨k, num, den, hden y⟩ := hw y
  exact congrArg HomogeneousLocalization.val hwy

/-- The linear map from the sections of `𝒪_X` to those of `𝒪_X(0)` given by
`HomogeneousLocalization.val` at every point. -/
def zeroTwistHom (U : Opens (ProjectiveSpectrum.top 𝒮)) :
    (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj.obj (op U) →ₗ[
        (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj.obj (op U)]
      moduleSections 𝒮 (twistGrading (S := S) 𝒮 0) U where
  toFun r := ⟨fun x ↦ HomogeneousLocalization.val (r.1 x), val_mem_moduleSections 𝒮 U r⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ HomogeneousLocalization.val_add _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ HomogeneousLocalization.val_mul _ _)

/-- The map `zeroTwistHom` is `HomogeneousLocalization.val` at every point. -/
@[simp]
lemma zeroTwistHom_apply (U : Opens (ProjectiveSpectrum.top 𝒮))
    (r : (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj.obj (op U)) (x : U) :
    (zeroTwistHom 𝒮 U r).1 x = HomogeneousLocalization.val (r.1 x) := rfl

/-- At each point, a section of `𝒪_X(0)` is the value of a homogeneous fraction. -/
lemma exists_val_eq (U : Opens (ProjectiveSpectrum.top 𝒮))
    (a : moduleSections 𝒮 (twistGrading (S := S) 𝒮 0) U) (x : U) :
    ∃ ρ : HomogeneousLocalization.AtPrime 𝒮 x.1.asHomogeneousIdeal.toIdeal,
      HomogeneousLocalization.val ρ = a.1 x := by
  obtain ⟨V, hxV, i, k, m, s, hm, hs, hnin, heq⟩ := a.2 x
  refine ⟨HomogeneousLocalization.mk
    ⟨k, ⟨m, mem_of_mem_twistGrading_zero 𝒮 hm⟩, ⟨s, hs⟩, hnin ⟨x.1, hxV⟩⟩, ?_⟩
  rw [HomogeneousLocalization.val_mk]
  exact (heq ⟨x.1, hxV⟩).symm

/-- The homogeneous fraction at a point whose value is a given section of `𝒪_X(0)`. -/
def zeroTwistInvFun (U : Opens (ProjectiveSpectrum.top 𝒮))
    (a : moduleSections 𝒮 (twistGrading (S := S) 𝒮 0) U) (x : U) :
    HomogeneousLocalization.AtPrime 𝒮 x.1.asHomogeneousIdeal.toIdeal :=
  (exists_val_eq 𝒮 U a x).choose

/-- The pointwise homogeneous fraction of a section of `𝒪_X(0)` has that section's value. -/
lemma zeroTwistInvFun_spec (U : Opens (ProjectiveSpectrum.top 𝒮))
    (a : moduleSections 𝒮 (twistGrading (S := S) 𝒮 0) U) (x : U) :
    HomogeneousLocalization.val (zeroTwistInvFun 𝒮 U a x) = a.1 x :=
  (exists_val_eq 𝒮 U a x).choose_spec

/-- The homogeneous fractions of a section of `𝒪_X(0)` form a section of the structure sheaf. -/
lemma zeroTwistInvFun_mem (U : Opens (ProjectiveSpectrum.top 𝒮))
    (a : moduleSections 𝒮 (twistGrading (S := S) 𝒮 0) U) :
    (ProjectiveSpectrum.StructureSheaf.isLocallyFraction 𝒮).pred
      (zeroTwistInvFun 𝒮 U a) := by
  intro x
  obtain ⟨V, hxV, i, k, m, s, hm, hs, hnin, heq⟩ := a.2 x
  refine ⟨V, hxV, i, k, ⟨m, mem_of_mem_twistGrading_zero 𝒮 hm⟩, ⟨s, hs⟩, hnin, fun y ↦ ?_⟩
  refine HomogeneousLocalization.val_injective _ ?_
  rw [zeroTwistInvFun_spec, HomogeneousLocalization.val_mk]
  exact heq y

/-- On every open, `HomogeneousLocalization.val` is a bijection from the sections of `𝒪_X` to those
of `𝒪_X(0)`. -/
lemma bijective_zeroTwistHom (U : Opens (ProjectiveSpectrum.top 𝒮)) :
    Function.Bijective (zeroTwistHom 𝒮 U) :=
  ⟨fun _ _ h ↦ Subtype.ext (funext fun x ↦
      HomogeneousLocalization.val_injective _ (congrFun (congrArg Subtype.val h) x)),
    fun a ↦ ⟨⟨zeroTwistInvFun 𝒮 U a, zeroTwistInvFun_mem 𝒮 U a⟩,
      Subtype.ext (funext fun x ↦ zeroTwistInvFun_spec 𝒮 U a x)⟩⟩

/-- The linear isomorphism from the sections of `𝒪_X` over an open to those of `𝒪_X(0)`. -/
def zeroTwistEquiv (U : Opens (ProjectiveSpectrum.top 𝒮)) :
    (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj.obj (op U) ≃ₗ[
        (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj.obj (op U)]
      moduleSections 𝒮 (twistGrading (S := S) 𝒮 0) U :=
  LinearEquiv.ofBijective _ (bijective_zeroTwistHom 𝒮 U)

/-- The isomorphism of `𝒪_X` with `𝒪_X(0)`, as presheaves of modules. -/
def unitValIsoTwistingSheafZeroVal :
    (SheafOfModules.unit (projRingSheaf 𝒮)).val ≅ (twistingSheaf 𝒮 0).val :=
  PresheafOfModules.isoMk (fun U ↦ (zeroTwistEquiv 𝒮 U.unop).toModuleIso)
    (fun {_ _} _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦
      Subtype.ext (funext fun _ ↦ rfl)))

/-- The isomorphism `𝒪_X(0) ≅ 𝒪_X` of sheaves of modules on `X = Proj S`. -/
def twistingSheafZeroIsoUnit :
    twistingSheaf 𝒮 0 ≅ SheafOfModules.unit (projRingSheaf 𝒮) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (unitValIsoTwistingSheafZeroVal 𝒮).symm

/-- The inverse of the isomorphism is `HomogeneousLocalization.val` at every point. -/
@[simp]
lemma twistingSheafZeroIsoUnit_inv_apply (U : Opens (ProjectiveSpectrum.top 𝒮))
    (r : (SheafOfModules.unit (projRingSheaf 𝒮)).val.obj (op U)) (x : U) :
    (((twistingSheafZeroIsoUnit 𝒮).inv.val.app (op U) r).1 x) =
      HomogeneousLocalization.val (r.1 x) := rfl

/-- The inverse of the isomorphism `𝒪_X(0) ≅ 𝒪_X` is the unit of the graded algebra of twists. -/
lemma twistUnitMap_eq_twistingSheafZeroIsoUnit_inv :
    ProjTwistCompare.twistUnitMap 𝒮 = (twistingSheafZeroIsoUnit 𝒮).inv :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ ↦
    ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)))

/-- The unit `𝒪_X ⟶ 𝒪_X(0)` of the graded algebra of twists is an isomorphism. -/
theorem isIso_twistUnitMap : IsIso (ProjTwistCompare.twistUnitMap 𝒮) := by
  rw [twistUnitMap_eq_twistingSheafZeroIsoUnit_inv]
  exact (twistingSheafZeroIsoUnit 𝒮).isIso_inv

end DCAG.AlgebraicGeometry.ProjEulerSequence

end
