/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjKoszulComplex/TwistStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.StalkEpiMono
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.TwistTrivialization
public import SchemeTheory.DeRhamCohomology.ProjEulerSequence.Contraction
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeFiniteFree

/-!
# The stalks of the twisting sheaves, and multiplication on them

Let `S` be a graded ring, `x` a point of `X = Proj S` with homogeneous prime `p`, and `f ∈ S₁` with
`f ∉ p`. Multiplication by powers of `f`, which is a unit of the localization of `S` at `p`,
identifies the stalks at `x` of all sheaves `𝒪_X(d)` with the local ring at `x`. Under this
identification multiplication by a homogeneous element `a` of degree `k`, `𝒪_X(d) ⟶ 𝒪_X(k + d)`, is
multiplication by `a / f ^ k`.

## Main definitions

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistMulLeftIntOf`: multiplication by a homogeneous
  element of degree `k` as a morphism `𝒪(d) ⟶ 𝒪(e)`, for `e = k + d`.
* `DCAG.AlgebraicGeometry.ProjKoszulComplex.zpowFiber`: the powers `f ^ m`, `m` an integer, in the
  localization at `p`.
* `DCAG.AlgebraicGeometry.ProjKoszulComplex.twistingSheafStalkEquiv`: the stalk of `𝒪_X(d)` at `x`
  is the stalk of `𝒪_X`.
* `DCAG.AlgebraicGeometry.ProjKoszulComplex.twistRatio`: the element `a / f ^ k` of the local ring
  at `x`.

## Main results

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistMulLeftIntOf_comp`: multiplication by `a` followed
  by multiplication by `b` is multiplication by `b * a`.
* `DCAG.AlgebraicGeometry.ProjKoszulComplex.twistingSheafStalkEquiv_stalkMap_twistMulLeftInt`: on
  stalks, multiplication by `a` is multiplication by `a / f ^ k`.

## Implementation notes

`twistMulLeftIntOf` takes its target degree `e` and a proof of `k + d = e`, so that composites are
stated without transport along equalities of degrees.

## References

* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u w

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {S : Type u} [CommRing S] {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- Multiplication by a homogeneous element `a` of degree `k`, as a morphism `𝒪(d) ⟶ 𝒪(e)` of
twisting sheaves on `Proj 𝒮`, for an integer `e` equal to `k + d`. -/
def twistMulLeftIntOf {k : ℕ} (a : 𝒮 k) (d e : ℤ) (he : (k : ℤ) + d = e) :
    twistingSheaf 𝒮 d ⟶ twistingSheaf 𝒮 e :=
  DCAG.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafMap 𝒮
    (twistGrading (S := S) 𝒮 d) (twistGrading (S := S) 𝒮 e)
    (LinearMap.mulLeft S (a : S)) <| by
      intro j y hy
      have h := mul_mem_integerGrading 𝒮 a.2 (j := j + d) hy
      rwa [show (k : ℤ) + (j + d) = j + e by lia] at h

/-- Localized multiplication by two ring elements in turn is localized multiplication by their
product. -/
private theorem map_mulLeft_map_mulLeft {P : Submonoid S} (u v : S)
    (z : LocalizedModule P S) :
    LocalizedModule.map P (LinearMap.mulLeft S u)
        (LocalizedModule.map P (LinearMap.mulLeft S v) z) =
      LocalizedModule.map P (LinearMap.mulLeft S (u * v)) z := by
  induction z using LocalizedModule.induction_on with
  | h m s =>
    rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.map_mk]
    exact congrArg (fun y ↦ LocalizedModule.mk y s) (mul_assoc u v m).symm

/-- Multiplication by `a` of degree `k` followed by multiplication by `b` of degree `l` is
multiplication by `b * a`. -/
theorem twistMulLeftIntOf_comp {k l : ℕ} (a : 𝒮 k) (b : 𝒮 l) (d e g : ℤ)
    (he : (k : ℤ) + d = e) (hg : (l : ℤ) + e = g) :
    twistMulLeftIntOf 𝒮 a d e he ≫ twistMulLeftIntOf 𝒮 b e g hg =
      twistMulLeftIntOf 𝒮 ⟨(b : S) * (a : S), SetLike.mul_mem_graded b.2 a.2⟩ d g
        (by push_cast; lia) := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext ?_)
  ext y
  exact Subtype.ext (funext fun p ↦ map_mulLeft_map_mulLeft (b : S) (a : S) (y.1 p))

end AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace DCAG.AlgebraicGeometry.ProjKoszulComplex

universe u w

open DCAG.AlgebraicGeometry.ProjStalkGlobalSections
open DCAG.AlgebraicGeometry.ProjTrivialization

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- The homogeneous ideal of a point `x` of `Proj 𝒮`, viewed as an ideal of `S`, is prime. -/
local instance (x : ProjectiveSpectrum.top 𝒮) : x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

attribute [local instance] fiberModule stalkModuleDegreeZeroModuleAt

/-- Multiplication in the fibre at `x` is multiplication in the localization of `S` at the prime of
`x`. -/
private theorem mulFiber_eq_mul (x : ProjectiveSpectrum.top 𝒮)
    (u z : Localization x.asHomogeneousIdeal.toIdeal.primeCompl) :
    mulFiber 𝒮 x u z = u * z :=
  rfl

variable {f : S}

/-! ### Integer powers of a trivializing element -/

/-- An element `f` outside the prime of `x`, as a unit of the localization of `S` at that prime. -/
def fiberUnit (f : S) {x : ProjectiveSpectrum.top 𝒮} (hx : f ∉ x.asHomogeneousIdeal) :
    (Localization x.asHomogeneousIdeal.toIdeal.primeCompl)ˣ where
  val := powFiber 𝒮 f 1 x
  inv := powFiberInv 𝒮 f 1 hx
  val_inv := powFiber_mul_powFiberInv 𝒮 1 hx
  inv_val := powFiberInv_mul_powFiber 𝒮 1 hx

/-- The integer power `f ^ m` in the localization of `S` at the prime of `x`. -/
def zpowFiber (f : S) {x : ProjectiveSpectrum.top 𝒮} (hx : f ∉ x.asHomogeneousIdeal) (m : ℤ) :
    Localization x.asHomogeneousIdeal.toIdeal.primeCompl :=
  ((fiberUnit 𝒮 f hx ^ m : (Localization x.asHomogeneousIdeal.toIdeal.primeCompl)ˣ) :
    Localization x.asHomogeneousIdeal.toIdeal.primeCompl)

/-- The zeroth power of `f` is `1`. -/
@[simp] theorem zpowFiber_zero {x : ProjectiveSpectrum.top 𝒮}
    (hx : f ∉ x.asHomogeneousIdeal) : zpowFiber 𝒮 f hx 0 = 1 := by
  rw [zpowFiber, zpow_zero, Units.val_one]

/-- Integer powers of `f` add exponents. -/
theorem zpowFiber_add {x : ProjectiveSpectrum.top 𝒮} (hx : f ∉ x.asHomogeneousIdeal)
    (m n : ℤ) :
    zpowFiber 𝒮 f hx (m + n) = zpowFiber 𝒮 f hx m * zpowFiber 𝒮 f hx n := by
  rw [zpowFiber, zpowFiber, zpowFiber, zpow_add, Units.val_mul]

/-- A nonnegative power of `f` is the fraction `f ^ k / 1`. -/
theorem zpowFiber_natCast {x : ProjectiveSpectrum.top 𝒮} (hx : f ∉ x.asHomogeneousIdeal)
    (k : ℕ) : zpowFiber 𝒮 f hx (k : ℤ) = powFiber 𝒮 f k x := by
  rw [zpowFiber, zpow_natCast, Units.val_pow_eq_pow_val]
  change (powFiber 𝒮 f 1 x) ^ k = _
  rw [powFiber, powFiber, Localization.mk_pow, pow_one, one_pow]

/-- A negative power of `f` is the fraction `1 / f ^ k`. -/
theorem zpowFiber_neg_natCast {x : ProjectiveSpectrum.top 𝒮} (hx : f ∉ x.asHomogeneousIdeal)
    (k : ℕ) : zpowFiber 𝒮 f hx (-(k : ℤ)) = powFiberInv 𝒮 f k hx := by
  rw [zpowFiber, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  change (powFiberInv 𝒮 f 1 hx) ^ k = _
  rw [powFiberInv, powFiberInv, Localization.mk_pow, one_pow]
  exact congrArg (Localization.mk 1) (Subtype.ext (by simp))

/-- For an integer `m`, multiplication by `f ^ m` carries the elements of degree zero of the `d`-th
twist at `x` to those of the `(d + m)`-th. -/
theorem zpowFiber_smul_mem_degreeZeroModuleAt (hf : f ∈ 𝒮 1)
    {x : ProjectiveSpectrum.top 𝒮} (hx : f ∉ x.asHomogeneousIdeal) (d m : ℤ)
    {z : ProjectiveSpectrum.Proj.ModuleFiber (M := S) 𝒮 x}
    (hz : z ∈ degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 d) x) :
    mulFiber 𝒮 x (zpowFiber 𝒮 f hx m) z ∈
      degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 (d + m)) x := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpowFiber_natCast]
    exact powFiber_smul_mem_degreeZeroModuleAt 𝒮 hf k d x hz
  · rw [zpowFiber_neg_natCast, show d + -(k : ℤ) = d - (k : ℤ) by ring]
    refine powFiberInv_smul_mem_degreeZeroModuleAt 𝒮 hf k (d - (k : ℤ)) hx ?_
    rw [show d - (k : ℤ) + ((k : ℕ) : ℤ) = d by ring]
    exact hz

/-! ### Trivializing the twists at a stalk -/

/-- Multiplication by `f ^ m`, as a linear isomorphism of the `d`-th twist at `x` with the
`(d + m)`-th. -/
def mulZPowTwistEquiv (hf : f ∈ 𝒮 1) {x : ProjectiveSpectrum.top 𝒮}
    (hx : f ∉ x.asHomogeneousIdeal) (d m : ℤ) :
    degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 d) x
      ≃ₗ[HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal]
        degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 (d + m)) x :=
  LinearEquiv.ofLinearMap
    ((mulFiber 𝒮 x (zpowFiber 𝒮 f hx m)).restrict
      (fun _ hz ↦ zpowFiber_smul_mem_degreeZeroModuleAt 𝒮 hf hx d m hz))
    ((mulFiber 𝒮 x (zpowFiber 𝒮 f hx (-m))).restrict
      (fun _ hz ↦ by
        have h := zpowFiber_smul_mem_degreeZeroModuleAt 𝒮 hf hx (d + m) (-m) hz
        rwa [show d + m + -m = d by ring] at h))
    (LinearMap.ext fun z ↦ Subtype.ext (by
      change mulFiber 𝒮 x (zpowFiber 𝒮 f hx m)
        (mulFiber 𝒮 x (zpowFiber 𝒮 f hx (-m)) (z : _)) = (z : _)
      rw [mulFiber_mulFiber, ← zpowFiber_add, add_neg_cancel, zpowFiber_zero, mulFiber_one]))
    (LinearMap.ext fun z ↦ Subtype.ext (by
      change mulFiber 𝒮 x (zpowFiber 𝒮 f hx (-m))
        (mulFiber 𝒮 x (zpowFiber 𝒮 f hx m) (z : _)) = (z : _)
      rw [mulFiber_mulFiber, ← zpowFiber_add, neg_add_cancel, zpowFiber_zero, mulFiber_one]))

/-- The part of degree zero of `S(d)` at `x` is isomorphic to the local ring at `x`, by
multiplication by `f ^ (-d)`. -/
def twistTrivEquiv (hf : f ∈ 𝒮 1) {x : ProjectiveSpectrum.top 𝒮}
    (hx : f ∉ x.asHomogeneousIdeal) (d : ℤ) :
    degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 d) x
      ≃ₗ[HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal]
        HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal :=
  ((mulZPowTwistEquiv 𝒮 hf hx d (-d)).trans
    (LinearEquiv.ofEq _ _ (by rw [add_neg_cancel]))).trans
      (degreeZeroModuleAtZeroEquiv 𝒮 x).symm

/-- The isomorphism `twistTrivEquiv` sends `m / s` to `f ^ (-d) m / s`. -/
theorem val_twistTrivEquiv_mk (hf : f ∈ 𝒮 1) {x : ProjectiveSpectrum.top 𝒮}
    (hx : f ∉ x.asHomogeneousIdeal) (d : ℤ) {m : S}
    {s : x.asHomogeneousIdeal.toIdeal.primeCompl}
    (hz : LocalizedModule.mk m s ∈ degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 d) x) :
    HomogeneousLocalization.val
        (twistTrivEquiv 𝒮 hf hx d ⟨LocalizedModule.mk m s, hz⟩) =
      zpowFiber 𝒮 f hx (-d) * Localization.mk m s := by
  have h : HomogeneousLocalization.val
      (twistTrivEquiv 𝒮 hf hx d ⟨LocalizedModule.mk m s, hz⟩) =
      mulFiber 𝒮 x (zpowFiber 𝒮 f hx (-d)) (Localization.mk m s) :=
    val_degreeZeroModuleAtZeroEquiv_symm 𝒮 x _
  rw [h, mulFiber_eq_mul]

/-- The isomorphism `twistTrivEquiv` sends an element with fraction `m / s` to `f ^ (-d) m / s`. -/
theorem val_twistTrivEquiv (hf : f ∈ 𝒮 1) {x : ProjectiveSpectrum.top 𝒮}
    (hx : f ∉ x.asHomogeneousIdeal) (d : ℤ)
    (w : degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 d) x) {m : S}
    {s : x.asHomogeneousIdeal.toIdeal.primeCompl}
    (hw : (w : ProjectiveSpectrum.Proj.ModuleFiber (M := S) 𝒮 x) =
      LocalizedModule.mk m s) :
    HomogeneousLocalization.val (twistTrivEquiv 𝒮 hf hx d w) =
      zpowFiber 𝒮 f hx (-d) * Localization.mk m s := by
  obtain ⟨w, hwmem⟩ := w
  subst hw
  exact val_twistTrivEquiv_mk 𝒮 hf hx d hwmem

/-- The isomorphism `twistTrivEquiv`, linear over the stalk of the structure sheaf. -/
def twistStalkLinearEquiv (hf : f ∈ 𝒮 1) {x : ProjectiveSpectrum.top 𝒮}
    (hx : f ∉ x.asHomogeneousIdeal) (d : ℤ) :
    degreeZeroModuleAt 𝒮 (twistGrading (S := S) 𝒮 d) x
      ≃ₗ[(ProjectiveSpectrum.Proj.structureSheaf 𝒮).presheaf.stalk x]
        (ProjectiveSpectrum.Proj.structureSheaf 𝒮).presheaf.stalk x where
  toFun z := (Proj.stalkIso' 𝒮 x).symm (twistTrivEquiv 𝒮 hf hx d z)
  invFun c := (twistTrivEquiv 𝒮 hf hx d).symm (Proj.stalkIso' 𝒮 x c)
  map_add' _ _ := by simp
  map_smul' c z := by
    change (Proj.stalkIso' 𝒮 x).symm
        (twistTrivEquiv 𝒮 hf hx d ((Proj.stalkIso' 𝒮 x c) • z)) =
      c * (Proj.stalkIso' 𝒮 x).symm (twistTrivEquiv 𝒮 hf hx d z)
    rw [map_smul]
    change (Proj.stalkIso' 𝒮 x).symm
      ((Proj.stalkIso' 𝒮 x c) * twistTrivEquiv 𝒮 hf hx d z) = _
    rw [map_mul, RingEquiv.symm_apply_apply]
  left_inv _ := by simp
  right_inv _ := by simp

/-- The stalk of `𝒪(d)` at `x` is isomorphic to the stalk of `𝒪` at `x`, by multiplication by
`f ^ (-d)` for an element `f` of degree one outside the prime of `x`. -/
def twistingSheafStalkEquiv (hf : f ∈ 𝒮 1) {x : ProjectiveSpectrum.top 𝒮}
    (hx : f ∉ x.asHomogeneousIdeal) (d : ℤ) :
    associatedModuleSheafStalk 𝒮 (twistGrading (S := S) 𝒮 d) x
      ≃ₗ[(ProjectiveSpectrum.Proj.structureSheaf 𝒮).presheaf.stalk x]
        (ProjectiveSpectrum.Proj.structureSheaf 𝒮).presheaf.stalk x :=
  (associatedModuleSheafStalkLinearEquiv 𝒮 (twistGrading (S := S) 𝒮 d) x).trans
    (twistStalkLinearEquiv 𝒮 hf hx d)

/-- The isomorphism `twistingSheafStalkEquiv` sends the germ of a section with value `z` at `x` to
the germ with value `f ^ (-d) z`. -/
theorem val_twistingSheafStalkEquiv_germ (hf : f ∈ 𝒮 1)
    {x : ProjectiveSpectrum.top 𝒮} (hx : f ∉ x.asHomogeneousIdeal) (d : ℤ)
    (U : Opens (ProjectiveSpectrum.top 𝒮)) (hxU : x ∈ U)
    (a : (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮
      (twistGrading (S := S) 𝒮 d)).val.obj (op U))
    {m : S} {s : x.asHomogeneousIdeal.toIdeal.primeCompl}
    (ha : ((ProjectiveSpectrum.Proj.associatedModuleSheafSectionsEquiv 𝒮
        (twistGrading (S := S) 𝒮 d) U).toFun a).1 ⟨x, hxU⟩ = LocalizedModule.mk m s) :
    HomogeneousLocalization.val (Proj.stalkIso' 𝒮 x
        (twistingSheafStalkEquiv 𝒮 hf hx d
          (associatedModuleSheafGerm 𝒮 (twistGrading (S := S) 𝒮 d) x U hxU a))) =
      zpowFiber 𝒮 f hx (-d) * Localization.mk m s := by
  have h : twistingSheafStalkEquiv 𝒮 hf hx d
      (associatedModuleSheafGerm 𝒮 (twistGrading (S := S) 𝒮 d) x U hxU a) =
      (Proj.stalkIso' 𝒮 x).symm (twistTrivEquiv 𝒮 hf hx d
        (associatedModuleSheafStalkEquiv 𝒮 (twistGrading (S := S) 𝒮 d) x
          (associatedModuleSheafGerm 𝒮 (twistGrading (S := S) 𝒮 d) x U hxU a))) := rfl
  rw [h, RingEquiv.apply_symm_apply]
  exact val_twistTrivEquiv 𝒮 hf hx d _
    ((associatedModuleSheafStalkEquiv_germ 𝒮 (twistGrading (S := S) 𝒮 d) x U hxU a).trans ha)

/-! ### Multiplication at a stalk -/

/-- The element `a / f ^ k` of the local ring at `x`, for `a` homogeneous of degree `k` and `f` of
degree one outside the prime of `x`. -/
def twistRatio (hf : f ∈ 𝒮 1) {x : ProjectiveSpectrum.top 𝒮}
    (hx : f ∉ x.asHomogeneousIdeal) {k : ℕ} (a : 𝒮 k) :
    HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal :=
  HomogeneousLocalization.mk
    ⟨k, ⟨(a : S), a.2⟩,
      ⟨f ^ k, by simpa using ProjTrivialization.pow_toNat_mem 𝒮 hf k⟩,
      x.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem hx k⟩

/-- The value of `twistRatio` is the fraction `a / f ^ k`. -/
theorem val_twistRatio (hf : f ∈ 𝒮 1) {x : ProjectiveSpectrum.top 𝒮}
    (hx : f ∉ x.asHomogeneousIdeal) {k : ℕ} (a : 𝒮 k) :
    HomogeneousLocalization.val (twistRatio 𝒮 hf hx a) =
      Localization.mk (a : S)
        ⟨f ^ k, x.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem hx k⟩ :=
  HomogeneousLocalization.val_mk _

/-- The value of `twistRatio` is `a` times `f ^ (-k)`. -/
theorem val_twistRatio_eq_mul (hf : f ∈ 𝒮 1) {x : ProjectiveSpectrum.top 𝒮}
    (hx : f ∉ x.asHomogeneousIdeal) {k : ℕ} (a : 𝒮 k) :
    HomogeneousLocalization.val (twistRatio 𝒮 hf hx a) =
      Localization.mk (a : S) 1 * zpowFiber 𝒮 f hx (-(k : ℤ)) := by
  rw [val_twistRatio, zpowFiber_neg_natCast, powFiberInv, Localization.mk_mul, mul_one,
    one_mul]

/-- Under the isomorphisms of the stalks at `x` of `𝒪(d)` and `𝒪(k + d)` with the local ring,
multiplication by a homogeneous element `a` of degree `k` is multiplication by `a / f ^ k`. -/
theorem twistingSheafStalkEquiv_stalkMap_twistMulLeftInt (hf : f ∈ 𝒮 1)
    {x : ProjectiveSpectrum.top 𝒮} (hx : f ∉ x.asHomogeneousIdeal) (d : ℤ) {k : ℕ}
    (a : 𝒮 k)
    (z : ↥(_root_.AlgebraicGeometry.SheafOfModules.stalkObj
      (ProjTrivialization.projRingSheaf 𝒮) x (twistingSheaf 𝒮 d))) :
    twistingSheafStalkEquiv 𝒮 hf hx ((k : ℤ) + d)
        ((_root_.AlgebraicGeometry.SheafOfModules.stalkMap
          (ProjTrivialization.projRingSheaf 𝒮) x (twistMulLeftInt 𝒮 a d)).hom z) =
      (Proj.stalkIso' 𝒮 x).symm (twistRatio 𝒮 hf hx a) *
        twistingSheafStalkEquiv 𝒮 hf hx d z := by
  obtain ⟨U, hxU, b, hb⟩ := associatedModuleSheafStalk_exists_germ 𝒮
    (twistGrading (S := S) 𝒮 d) x z
  subst hb
  obtain ⟨V, hxV, iV, j, m, t, hm, ht, hn, hfrac⟩ := b.2 ⟨x, hxU⟩
  have htx : t ∈ x.asHomogeneousIdeal.toIdeal.primeCompl := hn ⟨x, hxV⟩
  have hbx : b.1 ⟨x, hxU⟩ = LocalizedModule.mk m ⟨t, htx⟩ := by
    simpa using hfrac ⟨x, hxV⟩
  have hgerm : (_root_.AlgebraicGeometry.SheafOfModules.stalkMap
        (ProjTrivialization.projRingSheaf 𝒮) x (twistMulLeftInt 𝒮 a d)).hom
      (associatedModuleSheafGerm 𝒮 (twistGrading (S := S) 𝒮 d) x U hxU b) =
      associatedModuleSheafGerm 𝒮 (twistGrading (S := S) 𝒮 ((k : ℤ) + d)) x U hxU
        ((twistMulLeftInt 𝒮 a d).val.app (op U) b) :=
    _root_.AlgebraicGeometry.SheafOfModules.stalkMap_germ
      (ProjTrivialization.projRingSheaf 𝒮) x (twistMulLeftInt 𝒮 a d) U hxU b
  have hval : ((twistMulLeftInt 𝒮 a d).val.app (op U) b).1 ⟨x, hxU⟩ =
      LocalizedModule.mk ((a : S) * m) ⟨t, htx⟩ := by
    rw [twistMulLeftInt_apply, hbx, LocalizedModule.map_mk, LinearMap.mulLeft_apply]
  refine (Proj.stalkIso' 𝒮 x).injective (HomogeneousLocalization.val_injective _ ?_)
  rw [hgerm, val_twistingSheafStalkEquiv_germ 𝒮 hf hx _ U hxU
      ((twistMulLeftInt 𝒮 a d).val.app (op U) b) hval, map_mul,
    HomogeneousLocalization.val_mul, RingEquiv.apply_symm_apply, val_twistRatio_eq_mul,
    val_twistingSheafStalkEquiv_germ 𝒮 hf hx d U hxU b hbx,
    show -((k : ℤ) + d) = -(k : ℤ) + -d by ring, zpowFiber_add,
    show (Localization.mk ((a : S) * m) ⟨t, htx⟩ :
        Localization x.asHomogeneousIdeal.toIdeal.primeCompl) =
      Localization.mk (a : S) 1 * Localization.mk m ⟨t, htx⟩ from by
    rw [Localization.mk_mul, one_mul]]
  ring

end DCAG.AlgebraicGeometry.ProjKoszulComplex

end
