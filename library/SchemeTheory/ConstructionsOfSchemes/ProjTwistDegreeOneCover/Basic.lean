/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistDegreeOneCover/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ProjTwistPowers.Basic
public import SchemeTheory.ConstructionsOfSchemes.ModuleTwistIso.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Locality
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Absolute
public import SchemeTheory.Schemes.QuasiCoherent.TildeTensorSections

/-!
# Twists on a `Proj` covered by the standard opens of degree one

Let `S` be a graded ring such that the opens `D₊(f)` with `f ∈ S₁` cover `X = Proj S`.  Then
the sheaves `𝒪_X(n)` are invertible, and the canonical maps `𝒪_X(n) ⊗ 𝒪_X(m) ⟶ 𝒪_X(n + m)` and
`M~ ⊗ 𝒪_X(n) ⟶ M(n)~` are isomorphisms.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.DegreeOneCover`: the hypothesis that the opens
  `D₊(f)` with `f ∈ S₁` cover `Proj S`.
* `DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso`: the isomorphism
  `𝒪_X(n) ⊗ 𝒪_X(m) ≅ 𝒪_X(n + m)`.

## Main results

* `DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertible_twistingSheaf`: the sheaves `𝒪_X(n)`
  are invertible.
* `DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.isIso_twistMultiplicationMap`: the map
  `𝒪_X(n) ⊗ 𝒪_X(m) ⟶ 𝒪_X(n + m)` is an isomorphism.
* `DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.isIso_moduleTwistMap`: the map
  `M~ ⊗ 𝒪_X(n) ⟶ M(n)~` is an isomorphism.

## References

* [Stacks Project, Tag 01MT](https://stacks.math.columbia.edu/tag/01MT)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
open DCAG.GradedLocalization
open DCAG.GradedModule (shiftedGrading)

namespace DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover

universe u w t

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- The hypothesis of [Stacks, Tag 01MT]: the standard opens `D₊(f)` with `f` of degree one cover
`Proj S`. -/
abbrev DegreeOneCover : Prop :=
  (⨆ f : 𝒮 1, AlgebraicGeometry.Proj.basicOpen 𝒮 (f : S)) = ⊤

/-- If the standard opens of degree one cover `Proj S`, the open `W₁`, the union of the `D₊(fg)`
with `deg f = deg g + 1`, is all of `Proj S`. -/
theorem ratioLocus_one_eq_top (hcover : DegreeOneCover 𝒮) :
    ProjShared.ratioLocus 𝒮 1 = ⊤ :=
  ProjShared.ratioLocus_eq_top_of_iSup_basicOpen_eq_top 𝒮 hcover

/-- If the standard opens of degree one cover `X = Proj S`, the sheaves `𝒪_X(n)` are invertible. -/
@[stacks 01MT "the sheaves 𝒪_X(n) are invertible", ega "II 3.2.5" "Second assertion"]
theorem isInvertible_twistingSheaf (hcover : DegreeOneCover 𝒮) (n : ℤ) :
    _root_.DCAG.SheafOfModules.IsInvertible (AlgebraicGeometry.Proj 𝒮).presheaf
      (AlgebraicGeometry.Proj 𝒮).ringCatSheaf.2 (twistingSheaf 𝒮 n) := by
  have h := isInvertible_twistingSheaf_of_ratioLocus_eq_top 𝒮 (ratioLocus_one_eq_top 𝒮 hcover) n
  rwa [Nat.cast_one, one_mul] at h

/-- If the standard opens of degree one cover `X = Proj S`, the map `𝒪_X(n) ⊗ 𝒪_X(m) ⟶ 𝒪_X(n + m)`
is an isomorphism. -/
@[stacks 01MT "equation 01MO is an isomorphism"]
theorem isIso_twistMultiplicationMap (hcover : DegreeOneCover 𝒮) (n m : ℤ) :
    IsIso (twistMultiplicationMap 𝒮 n m) := by
  have key := TwistTensor.isIso_twistMultiplicationMap_of_ratioLocus_eq_top 𝒮 (k := 1)
    (ratioLocus_one_eq_top 𝒮 hcover) n m
  revert key
  rw [Nat.cast_one, one_mul, one_mul]
  exact id

/-- The isomorphism `𝒪_X(n) ⊗ 𝒪_X(m) ≅ 𝒪_X(n + m)`. -/
def twistMultiplicationIso (hcover : DegreeOneCover 𝒮) (n m : ℤ) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨(((AlgebraicGeometry.Proj 𝒮).toRingedSpace)).presheaf,
          (((AlgebraicGeometry.Proj 𝒮).toRingedSpace)).IsSheaf⟩).obj
        ((twistingSheaf 𝒮 n))).obj ((twistingSheaf 𝒮 m))) ≅
      twistingSheaf 𝒮 (n + m) :=
  @asIso _ _ _ _ (twistMultiplicationMap 𝒮 n m) (isIso_twistMultiplicationMap 𝒮 hcover n m)

/-- The sheaves `𝒪_X(n)` are invertible in the sense of `DCAG.Ample.IsInvertibleModule`. -/
@[ega "II 2.5.8" "special case", ega "II 2.6.1" "more general", ega "II 8.7.8" "special case"]
theorem isInvertibleModule_twistingSheaf (hcover : DegreeOneCover 𝒮) (n : ℤ) :
    DCAG.Ample.IsInvertibleModule (AlgebraicGeometry.Proj 𝒮) (twistingSheaf 𝒮 n) :=
  TwistMapsInvertible.isInvertibleModule_of_forall_exists_restrict_isoUnit _
    fun x ↦ TwistMapsInvertible.exists_mem_restrict_isoUnit_twistingSheaf 𝒮 (d := 1)
      (n := n) (c := n) (by simp)
      ((ratioLocus_one_eq_top 𝒮 hcover).ge (TopologicalSpace.Opens.mem_top x))

variable {M : Type u} [AddCommGroup M] [Module S M] {τ : Type t} [SetLike τ M]
  [AddSubgroupClass τ M] (ℳ : ℤ → τ) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒮 ℳ]

/-- If the open `W_d`, the union of the `D₊(fg)` with `deg f = deg g + d`, is all of `Proj S`, the
map `M~ ⊗ 𝒪(dn) ⟶ M(dn)~` is an isomorphism. -/
theorem isIso_moduleTwistMap_of_ratioLocus_eq_top {d : ℕ}
    (hd : ProjShared.ratioLocus 𝒮 d = ⊤) (n : ℤ) :
    IsIso (ProjShifted.moduleTwistMap 𝒮 ℳ ((d : ℤ) * n)) := by
  have hstalk : ∀ x : ↑↑(AlgebraicGeometry.Proj 𝒮).toRingedSpace.toPresheafedSpace,
      IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((SheafOfModules.toSheaf (structureSheafRing
          (AlgebraicGeometry.Proj 𝒮).toRingedSpace)).map
          (ProjShifted.moduleTwistMap 𝒮 ℳ ((d : ℤ) * n))).hom) := by
    intro x
    have hx : x ∈ ProjShared.ratioLocus 𝒮 d := by rw [hd]; trivial
    obtain ⟨e, f, g, hf, hg, hfx, hgx⟩ := (ProjShared.mem_ratioLocus_iff 𝒮 d x).mp hx
    have hx' : x ∈ ProjectiveSpectrum.basicOpen 𝒮 (f * g) := fun hmul ↦
      (x.isPrime.mem_or_mem hmul).elim hfx hgx
    exact ModuleTwistIso.isIso_stalkFunctor_map_moduleTwist 𝒮 ℳ hf hg
      (mul_comm (n : ℤ) (d : ℤ)) hx'
  have h := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso
    ((SheafOfModules.toSheaf (structureSheafRing
      (AlgebraicGeometry.Proj 𝒮).toRingedSpace)).map
      (ProjShifted.moduleTwistMap 𝒮 ℳ ((d : ℤ) * n)))
  exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (SheafOfModules.toSheaf
    (structureSheafRing (AlgebraicGeometry.Proj
      𝒮).toRingedSpace)) h
    (PresheafOfModules.instReflectsIsomorphismsSheafOfModulesSheafAddCommGrpCatToSheaf_1
      (R := structureSheafRing (AlgebraicGeometry.Proj 𝒮).toRingedSpace))

/-- If the standard opens of degree one cover `X = Proj S`, the map `M~ ⊗ 𝒪_X(n) ⟶ M(n)~` is an
isomorphism for every graded `S`-module `M`. -/
@[stacks 01MT "equation 01MQ is an isomorphism", ega "II 2.5.15", ega "II 3.2.8"]
theorem isIso_moduleTwistMap (hcover : DegreeOneCover 𝒮) (n : ℤ) :
    IsIso (ProjShifted.moduleTwistMap 𝒮 ℳ n) := by
  have key := isIso_moduleTwistMap_of_ratioLocus_eq_top 𝒮 ℳ (d := 1)
    (ratioLocus_one_eq_top 𝒮 hcover) n
  revert key
  rw [Nat.cast_one, one_mul]
  exact id

end DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover
