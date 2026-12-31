/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjStalkGlobalSections/TwistTrivialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.Exactness
public import SchemeTheory.ConstructionsOfSchemes.ProjTrivialization.Basic
public import SchemeTheory.Divisors.ProjClosedSubschemeKernel
public import SchemeTheory.PropertiesOfSchemes.ProjPolyChart.Cover

/-!
# Multiplication by a degree-one element on the stalks of the twists

Let `S` be a nonnegatively graded ring, `x` a point of `Proj(S)` with homogeneous prime `p`, and `f
∈ S₁` with `f ∉ p`. Multiplication by `f ^ k` maps the degree-zero part `S(d)₍p₎` onto `S(d +
k)₍p₎`, with inverse the multiplication by `1 / f ^ k`; and `S(0)₍p₎` is the local ring `S₍p₎`.

## Main definitions

* `mulFiber`: multiplication by an element of the localization of `S` at the homogeneous prime of
  `x`, as an endomorphism of the fibre at `x` that is linear over the degree-zero subring `S₍ₓ₎`.
* `powFiber`: the image `f ^ k / 1` of `f ^ k` in the localization of `S` at the homogeneous prime
  of `x`.
* `powFiberInv`: the inverse `1 / f ^ k` of `f ^ k` in the localization of `S` at the homogeneous
  prime of `x`, for `f` outside that prime.
* `toFiber`: the local ring `S₍ₓ₎`, mapped into the fibre at `x` as the `S₍ₓ₎`-multiples of the
  fraction `1 / 1`.
* `degreeZeroModuleAtZeroEquiv`: the degree-zero part of the untwisted module at `x` is the local
  ring `S₍p₎`; an element `r` corresponds to `r · (1 / 1)`.

## Main results

* `degreeZeroModuleAt_twistGrading_eq_span`: the degree-zero part of the localization of the twist
  `S(d)` at `x` is spanned by the single fractions `m / s` with `s` homogeneous of some degree `j`
  and `m` of degree `j + d`.
* `powFiber_smul_mem_degreeZeroModuleAt`: for `f` of degree one, multiplication by `f ^ k` maps
  `S(d)₍p₎` into `S(d + k)₍p₎`.
* `powFiberInv_smul_mem_degreeZeroModuleAt`: for `f` of degree one outside the prime of `x`,
  multiplication by `1 / f ^ k` maps `S(d + k)₍p₎` into `S(d)₍p₎`.
* `range_toFiber`: the degree-zero part of the untwisted module at `x` is the set of
  `S₍p₎`-multiples of `1 / 1`.
* `exists_X_notMem_asHomogeneousIdeal`: at every point of `Proj R[T₀, …, Tₙ]` some variable lies
  outside the homogeneous prime.

## References

* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
* [Stacks Project, Tag 0FMH](https://stacks.math.columbia.edu/tag/0FMH)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace DCAG.AlgebraicGeometry.ProjStalkGlobalSections

universe u w

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- The homogeneous ideal of a point of `Proj 𝒮` is prime as an ideal of `S`. -/
local instance (x : ProjectiveSpectrum.top 𝒮) : x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

/-- The local ring `S₍p₎` acts on the fibre at `x` through its inclusion into the localization of
`S` at `p`. -/
local instance fiberModule (x : ProjectiveSpectrum.top 𝒮) :
    Module (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
      (ProjectiveSpectrum.Proj.ModuleFiber (M := S) 𝒮 x) :=
  Module.compHom _ (algebraMap
    (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
    (Localization x.asHomogeneousIdeal.toIdeal.primeCompl))

/-- The degree-zero part of the localization of the twist `S(d)` at `x` is spanned by the single
fractions `m / s` with `s` homogeneous of some degree `j` and `m` of degree `j + d`. -/
theorem degreeZeroModuleAt_twistGrading_eq_span (d : ℤ) (x : ProjectiveSpectrum.top 𝒮) :
    degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 d) x =
      Submodule.span (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
        {z | ∃ (j : ℕ) (m : S) (s : x.asHomogeneousIdeal.toIdeal.primeCompl),
          m ∈ integerGrading 𝒮 ((j : ℤ) + d) ∧ (s : S) ∈ 𝒮 j ∧
            z = LocalizedModule.mk m s} := rfl

/-- Multiplication by an element of the localization of `S` at the homogeneous prime of `x`, as an
endomorphism of the fibre at `x` that is linear over the degree-zero subring `S₍ₓ₎`. -/
noncomputable def mulFiber (x : ProjectiveSpectrum.top 𝒮)
    (u : Localization x.asHomogeneousIdeal.toIdeal.primeCompl) :
    ProjectiveSpectrum.Proj.ModuleFiber (M := S) 𝒮 x
      →ₗ[HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal]
        ProjectiveSpectrum.Proj.ModuleFiber (M := S) 𝒮 x where
  toFun z := u • z
  map_add' _ _ := smul_add u _ _
  map_smul' r z := by
    change u • (HomogeneousLocalization.val r • z) =
      HomogeneousLocalization.val r • (u • z)
    rw [smul_smul, smul_smul, mul_comm]

/-- Multiplication by `a / b` sends the fraction `m / s` to `a m / b s`. -/
theorem mulFiber_mk (x : ProjectiveSpectrum.top 𝒮) (a : S)
    (b : x.asHomogeneousIdeal.toIdeal.primeCompl) (m : S)
    (s : x.asHomogeneousIdeal.toIdeal.primeCompl) :
    mulFiber 𝒮 x (Localization.mk a b) (LocalizedModule.mk m s) =
      LocalizedModule.mk (a * m) (b * s) :=
  LocalizedModule.mk_smul_mk _ _ _ _

/-- Multiplying by `v` and then by `u` is multiplying by `u * v`. -/
theorem mulFiber_mulFiber (x : ProjectiveSpectrum.top 𝒮)
    (u v : Localization x.asHomogeneousIdeal.toIdeal.primeCompl)
    (z : ProjectiveSpectrum.Proj.ModuleFiber (M := S) 𝒮 x) :
    mulFiber 𝒮 x u (mulFiber 𝒮 x v z) = mulFiber 𝒮 x (u * v) z :=
  smul_smul u v z

/-- Multiplication by `1` is the identity. -/
theorem mulFiber_one (x : ProjectiveSpectrum.top 𝒮)
    (z : ProjectiveSpectrum.Proj.ModuleFiber (M := S) 𝒮 x) :
    mulFiber 𝒮 x 1 z = z :=
  one_smul _ z

variable {f : S}

/-- The image `f ^ k / 1` of `f ^ k` in the localization of `S` at the homogeneous prime of `x`. -/
noncomputable def powFiber (f : S) (k : ℕ) (x : ProjectiveSpectrum.top 𝒮) :
    Localization x.asHomogeneousIdeal.toIdeal.primeCompl :=
  Localization.mk (f ^ k) 1

/-- The inverse `1 / f ^ k` of `f ^ k` in the localization of `S` at the homogeneous prime of `x`,
for `f` outside that prime. -/
noncomputable def powFiberInv (f : S) (k : ℕ) {x : ProjectiveSpectrum.top 𝒮}
    (hx : f ∉ x.asHomogeneousIdeal) :
    Localization x.asHomogeneousIdeal.toIdeal.primeCompl :=
  Localization.mk 1 ⟨f ^ k, x.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem hx k⟩

/-- `f ^ k` and `1 / f ^ k` are inverse in the localization at `x`. -/
theorem powFiber_mul_powFiberInv (k : ℕ) {x : ProjectiveSpectrum.top 𝒮}
    (hx : f ∉ x.asHomogeneousIdeal) :
    powFiber 𝒮 f k x * powFiberInv 𝒮 f k hx = 1 := by
  rw [powFiber, powFiberInv, Localization.mk_mul, ← Localization.mk_one]
  exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp [mul_comm]))

/-- `1 / f ^ k` and `f ^ k` are inverse in the localization at `x`. -/
theorem powFiberInv_mul_powFiber (k : ℕ) {x : ProjectiveSpectrum.top 𝒮}
    (hx : f ∉ x.asHomogeneousIdeal) :
    powFiberInv 𝒮 f k hx * powFiber 𝒮 f k x = 1 := by
  rw [mul_comm]; exact powFiber_mul_powFiberInv 𝒮 k hx

/-- To show multiplication by `u` sends the degree-zero part of `S(d)` into that of `S(d')`, it
suffices to check it on the spanning fractions. -/
private theorem mulFiber_mem_of_forall (d d' : ℤ) (x : ProjectiveSpectrum.top 𝒮)
    (u : Localization x.asHomogeneousIdeal.toIdeal.primeCompl)
    (h : ∀ (j : ℕ) (m : S) (s : x.asHomogeneousIdeal.toIdeal.primeCompl),
      m ∈ integerGrading 𝒮 ((j : ℤ) + d) → (s : S) ∈ 𝒮 j →
        mulFiber 𝒮 x u (LocalizedModule.mk m s) ∈
          degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 d') x)
    {z : ProjectiveSpectrum.Proj.ModuleFiber (M := S) 𝒮 x}
    (hz : z ∈ degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 d) x) :
    mulFiber 𝒮 x u z ∈ degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 d') x := by
  rw [degreeZeroModuleAt_twistGrading_eq_span] at hz
  exact (Submodule.map_span_le _ _ _).mpr
    (by rintro _ ⟨j, m, s, hm, hs, rfl⟩; exact h j m s hm hs) ⟨z, hz, rfl⟩

/-- For `f` of degree one, multiplication by `f ^ k` maps `S(d)₍p₎` into `S(d + k)₍p₎`. -/
theorem powFiber_smul_mem_degreeZeroModuleAt (hf : f ∈ 𝒮 1) (k : ℕ) (d : ℤ)
    (x : ProjectiveSpectrum.top 𝒮)
    {z : ProjectiveSpectrum.Proj.ModuleFiber (M := S) 𝒮 x}
    (hz : z ∈ degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 d) x) :
    mulFiber 𝒮 x (powFiber 𝒮 f k x) z ∈
      degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 (d + k)) x := by
  have hfk : f ^ k ∈ 𝒮 k := by
    simpa using ProjTrivialization.pow_toNat_mem 𝒮 hf k
  refine mulFiber_mem_of_forall 𝒮 d (d + k) x _ ?_ hz
  intro j m s hm hs
  rw [powFiber, mulFiber_mk, one_mul, degreeZeroModuleAt_twistGrading_eq_span]
  refine Submodule.subset_span ⟨j, f ^ k * m, s, ?_, hs, rfl⟩
  have h := mul_mem_integerGrading 𝒮 hfk hm
  rwa [show (k : ℤ) + ((j : ℤ) + d) = (j : ℤ) + (d + k) by ring] at h

/-- For `f` of degree one outside the prime of `x`, multiplication by `1 / f ^ k` maps `S(d + k)₍p₎`
into `S(d)₍p₎`. -/
theorem powFiberInv_smul_mem_degreeZeroModuleAt (hf : f ∈ 𝒮 1) (k : ℕ) (d : ℤ)
    {x : ProjectiveSpectrum.top 𝒮} (hx : f ∉ x.asHomogeneousIdeal)
    {z : ProjectiveSpectrum.Proj.ModuleFiber (M := S) 𝒮 x}
    (hz : z ∈ degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 (d + k)) x) :
    mulFiber 𝒮 x (powFiberInv 𝒮 f k hx) z ∈
      degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 d) x := by
  have hfk : f ^ k ∈ 𝒮 k := by
    simpa using ProjTrivialization.pow_toNat_mem 𝒮 hf k
  refine mulFiber_mem_of_forall 𝒮 (d + k) d x _ ?_ hz
  intro j m s hm hs
  rw [powFiberInv, mulFiber_mk, one_mul, degreeZeroModuleAt_twistGrading_eq_span]
  refine Submodule.subset_span ⟨j + k, m,
    ⟨f ^ k, x.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem hx k⟩ * s, ?_, ?_, rfl⟩
  · rwa [show ((j + k : ℕ) : ℤ) + d = (j : ℤ) + (d + k) by push_cast; ring]
  · have h := SetLike.mul_mem_graded hfk hs
    rwa [show k + j = j + k by lia] at h

/-- The local ring `S₍ₓ₎`, mapped into the fibre at `x` as the `S₍ₓ₎`-multiples of the fraction `1 /
1`. -/
noncomputable def toFiber (x : ProjectiveSpectrum.top 𝒮) :
    HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal
      →ₗ[HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal]
        ProjectiveSpectrum.Proj.ModuleFiber (M := S) 𝒮 x :=
  LinearMap.toSpanSingleton _ _ (LocalizedModule.mk 1 1)

/-- The map into the fibre is the inclusion of a homogeneous fraction into the full localization. -/
theorem toFiber_apply (x : ProjectiveSpectrum.top 𝒮)
    (r : HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal) :
    toFiber 𝒮 x r = HomogeneousLocalization.val r := by
  change HomogeneousLocalization.val r * Localization.mk (1 : S) 1 = _
  rw [Localization.mk_one, mul_one]

/-- The map of `S₍p₎` into the fibre is injective. -/
theorem injective_toFiber (x : ProjectiveSpectrum.top 𝒮) :
    Function.Injective (toFiber 𝒮 x) := fun r r' h ↦
  HomogeneousLocalization.val_injective _
    ((toFiber_apply 𝒮 x r).symm.trans (h.trans (toFiber_apply 𝒮 x r')))

/-- The degree-zero part of the untwisted module at `x` is the set of `S₍p₎`-multiples of `1 / 1`.
-/
theorem range_toFiber (x : ProjectiveSpectrum.top 𝒮) :
    LinearMap.range (toFiber 𝒮 x) = degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 0) x := by
  rw [toFiber, ← LinearMap.span_singleton_eq_range,
    degreeZeroModuleAt_twistGrading_eq_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro w hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    refine Submodule.subset_span ⟨0, 1, 1, ?_, by simpa using SetLike.one_mem_graded 𝒮, rfl⟩
    simpa using ProjTrivialization.mem_integerGrading_natCast 𝒮
      (SetLike.one_mem_graded 𝒮)
  · rintro w ⟨j, m, s, hm, hs, rfl⟩
    have hmS : m ∈ 𝒮 j := by
      rw [show (j : ℤ) + 0 = ((j : ℕ) : ℤ) by ring, integerGrading_natCast] at hm
      simpa only [mem_homogeneousSubmodule] using hm
    refine Submodule.mem_span_singleton.mpr
      ⟨HomogeneousLocalization.mk ⟨j, ⟨m, hmS⟩, ⟨(s : S), hs⟩, s.2⟩, ?_⟩
    change mulFiber 𝒮 x
      (HomogeneousLocalization.val
        (HomogeneousLocalization.mk ⟨j, ⟨m, hmS⟩, ⟨(s : S), hs⟩, s.2⟩))
      (LocalizedModule.mk 1 1) = _
    rw [HomogeneousLocalization.val_mk, mulFiber_mk, mul_one, mul_one]

/-- The degree-zero part of the untwisted module at `x` is the local ring `S₍p₎`; an element `r`
corresponds to `r · (1 / 1)`. -/
noncomputable def degreeZeroModuleAtZeroEquiv (x : ProjectiveSpectrum.top 𝒮) :
    HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal
      ≃ₗ[HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal]
        degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 0) x :=
  (LinearEquiv.ofInjective (toFiber 𝒮 x) (injective_toFiber 𝒮 x)).trans
    (LinearEquiv.ofEq _ _ (range_toFiber 𝒮 x))

/-- The element of `S₍p₎` which corresponds to an element of the untwisted module has the same value
in the localization. -/
theorem val_degreeZeroModuleAtZeroEquiv_symm (x : ProjectiveSpectrum.top 𝒮)
    (w : degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 0) x) :
    HomogeneousLocalization.val ((degreeZeroModuleAtZeroEquiv 𝒮 x).symm w) =
      (w : ProjectiveSpectrum.Proj.ModuleFiber (M := S) 𝒮 x) :=
  (toFiber_apply 𝒮 x _).symm.trans
    (congrArg (fun z : degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 0) x ↦
      (z : ProjectiveSpectrum.Proj.ModuleFiber (M := S) 𝒮 x))
      ((degreeZeroModuleAtZeroEquiv 𝒮 x).apply_symm_apply w))

/-- The structure-sheaf stalk at `x` acts on the degree-zero parts at `x` through the canonical
identification `AlgebraicGeometry.Proj.stalkIso'` of that stalk with the local ring `S₍ₓ₎`. -/
noncomputable local instance stalkModuleDegreeZeroModuleAt (d : ℤ)
    (x : ProjectiveSpectrum.top 𝒮) :
    Module ((ProjectiveSpectrum.Proj.structureSheaf 𝒮).presheaf.stalk x)
      (degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 d) x) :=
  Module.compHom _ (Proj.stalkIso' 𝒮 x).toRingHom

/-! ### Degree-one elements outside a point -/

section Polynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-- At every point of `Proj R[T₀, …, Tₙ]` some variable lies outside the homogeneous prime. -/
theorem exists_X_notMem_asHomogeneousIdeal (R : Type u) [CommRing R] (n : ℕ)
    (x : AlgebraicGeometry.Proj (ProjPolyChart.polyGrading R n)) :
    ∃ i : Fin (n + 1),
      (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) ∉ x.asHomogeneousIdeal := by
  have hx : x ∈ (⨆ i : Fin (n + 1),
      AlgebraicGeometry.Proj.basicOpen (ProjPolyChart.polyGrading R n)
        (MvPolynomial.X i)) := by
    rw [ProjPolyChart.iSup_basicOpen_X_eq_top]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨i, (AlgebraicGeometry.Proj.mem_basicOpen _ _ x).mp hi⟩

end Polynomial

end DCAG.AlgebraicGeometry.ProjStalkGlobalSections

end
