/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/MorphismToProjRatios.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.Categories.Monoidal.TensorPow
public import SchemeTheory.ConstructionsOfSchemes.Constructions.MorphismToProjFromSections
public import SchemeTheory.ConstructionsOfSchemes.ProjGlobalSectionsAppTop.Basic
public import SchemeTheory.PropertiesOfSchemes.TensorPowerTrivialize.Power

/-!
# The ratios `ψ(a)/ψ(f)^n`, and the chart they build

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring, let `d > 0`, let `Y` be a scheme and `L` an invertible
`𝒪_Y`-module. A graded ring map `ψ : A^{(d)} → Γ_*(Y, L)` and `f ∈ 𝒜 d` with `s = ψ(f)` give the
ring map

  `ψ_{(f)} : A_{(f)} → Γ(Y_s, 𝒪_Y)`,  `a / f ^ n ↦ ψ(a) / s ^ n`,

and with it a morphism `Y_s ⟶ D₊(f)` ([Stacks, Tag 01N8]).

## Main definitions

* `DCAG.AlgebraicGeometry.ProjChartFromRatios.mulSections`: The product of a global section of `L ^⊗
  n` and one of `L ^⊗ m`, a global section of `L ^⊗ (n + m)`.
* `DCAG.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections`: The graded map
  `ψ : A^{(d)} → Γ_*(Y, L)` ([Stacks, Tag 01N8]): for each `n` an additive map from `𝒜 (n * d)` to
  the global sections of `L ^⊗ n`, multiplicative in `n`.
* `DCAG.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.pow`: The `n`-th power `s ^ n = ψ(f ^
  n)` of the section `s = ψ(f)`.
* `DCAG.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.ratio`: The ratio `x / s ^ n` of a
  global section of `L ^⊗ n` by the `n`-th power of `s`, over an open `W` in `Y_s`.
* `DCAG.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.homogeneousRatios`: The family of
  homogeneous ratios `a / f ^ n ↦ ψ(a) / s ^ n` ([Stacks, Tag 01N8]). It gives the ring map
  `ψ_{(f)} : A_{(f)} → Γ(Y_s, 𝒪_Y)` and the chart morphism `Y_s ⟶ D₊(f)`.
* `DCAG.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.chart` and
  `DCAG.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.toDegreeOpen`: the chart morphism
  `Y_s ⟶ D₊(f)`, and the same read into `U_d`.

## Main results

* `DCAG.AlgebraicGeometry.ProjChartFromRatios.nonvanishingOpen_mulSections`: `Y_{st} = Y_s ⊓ Y_t`
  for global sections `s` and `t` of tensor powers of `L`.
* `DCAG.AlgebraicGeometry.ProjChartFromRatios.resTop_mulSections_smul_right` and
  `DCAG.AlgebraicGeometry.ProjChartFromRatios.resTop_mulSections_smul_left`: the ratio is
  multiplicative, one factor at a time.
* `DCAG.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.le_nonvanishingOpen_pow`: `Y_s ⊆
  Y_{s^n}` for every `n`, including `n = 0`.
* `DCAG.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.resTop_eq_ratio_smul`: The identity
  that defines the ratio: `x|_W = (x / s^n) · (s^n)|_W`.
* `DCAG.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.ratio_res`,
  `DCAG.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.lift_mk_res` and
  `DCAG.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.lift_res`: the ratios, and the ring
  map they induce, are compatible with restriction.
* `DCAG.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.homOfLE_chart` and
  `DCAG.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.homOfLE_toDegreeOpen`: the chart over
  `W` restricts to the chart over a smaller open.

## References

* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Section 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01M7](https://stacks.math.columbia.edu/tag/01M7)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open DCAG.SheafOfModules.TensorSheafification
open DCAG.GradedSections (powSections mul mulMap powCongr)
open DCAG.SectionProduct (globalSection)
open DCAG.TensorPowerTrivialize (resTop trivEquiv)
open DCAG.NonvanishingOpen (nonvanishingOpen)

universe u w

namespace DCAG.AlgebraicGeometry.ProjChartFromRatios

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso DCAG.SheafInternalHom.isLocalization_sheafify
  DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

/-! ### The product of global sections of tensor powers, on honest sections -/

section Bridge

variable {Y : Scheme.{u}} (L : Y.Modules)

/-- Restriction of global sections to an open, as an additive map. -/
def resTopHom (M : Y.Modules) (V : Y.Opens) : Γ(M, ⊤) →+ Γ(M, V) :=
  AddMonoidHom.mk' (fun x ↦ resTop M x V) fun x y ↦ map_add _ x y

/-- The map `resTopHom M V` sends a global section `x` to its restriction `x|_V`. -/
@[simp] theorem resTopHom_apply (M : Y.Modules) (V : Y.Opens) (x : Γ(M, ⊤)) :
    resTopHom M V x = resTop M x V := rfl

/-- A global section of a tensor power, as a morphism out of the monoidal unit; the inverse of
`DCAG.SectionProduct.globalSection`. -/
def secOf {n : ℕ} (s : Γ(MonoidalCategory.tensorPow L n, ⊤)) : powSections L n :=
  (DCAG.SectionRingGeometric.schemeGlobalSectionsAddEquiv Y (MonoidalCategory.tensorPow L n)).symm s

/-- The map `DCAG.SectionProduct.globalSection` is a left inverse of `secOf`. -/
@[simp] theorem globalSection_secOf {n : ℕ} (s : Γ(MonoidalCategory.tensorPow L n, ⊤)) :
    globalSection Y (MonoidalCategory.tensorPow L n) (secOf L s) = s :=
  (DCAG.SectionRingGeometric.schemeGlobalSectionsAddEquiv Y
    (MonoidalCategory.tensorPow L n)).apply_symm_apply s

/-- The map `secOf` is a left inverse of `DCAG.SectionProduct.globalSection`. -/
@[simp] theorem secOf_globalSection {n : ℕ} (s : powSections L n) :
    secOf L (globalSection Y (MonoidalCategory.tensorPow L n) s) = s :=
  (DCAG.SectionRingGeometric.schemeGlobalSectionsAddEquiv Y
    (MonoidalCategory.tensorPow L n)).symm_apply_apply s

/-- The product of a global section of `L ^⊗ n` and one of `L ^⊗ m`, a global section of `L ^⊗ (n +
m)`. -/
def mulSections {n m : ℕ} (s : Γ(MonoidalCategory.tensorPow L n, ⊤))
    (t : Γ(MonoidalCategory.tensorPow L m, ⊤)) :
    Γ(MonoidalCategory.tensorPow L (n + m), ⊤) :=
  (mulMap (secOf L s) m).app ⊤ t

/-- The product `mulSections` of global sections is the product of the graded ring `Γ_*(Y, L)`
([Stacks, Tag 01CV]). -/
theorem mulSections_globalSection {n m : ℕ} (s : powSections L n) (t : powSections L m) :
    mulSections L (globalSection Y _ s) (globalSection Y _ t)
      = globalSection Y _ (mul s t) := by
  rw [DCAG.SectionProduct.globalSection_mul, mulSections, secOf_globalSection]

/-- The product restricts to multiplication by the first factor, over any open. -/
theorem resTop_mulSections {n m : ℕ} (s : Γ(MonoidalCategory.tensorPow L n, ⊤))
    (t : Γ(MonoidalCategory.tensorPow L m, ⊤))
    (V : Y.Opens) :
    resTop (MonoidalCategory.tensorPow L (n + m)) (mulSections L s t) V
      = (mulMap (secOf L s) m).app V (resTop (MonoidalCategory.tensorPow L m) t V) :=
  DCAG.TensorPowerTrivialize.resTop_app _ _ _

variable [DCAG.Ample.IsInvertibleModule Y L]

/-- `Y_{st} = Y_s ⊓ Y_t` for global sections `s` and `t` of tensor powers of `L`. -/
theorem nonvanishingOpen_mulSections {n m : ℕ} (s : Γ(MonoidalCategory.tensorPow L n, ⊤))
    (t : Γ(MonoidalCategory.tensorPow L m, ⊤)) :
    nonvanishingOpen Y (MonoidalCategory.tensorPow L (n + m)) (mulSections L s t)
      = nonvanishingOpen Y (MonoidalCategory.tensorPow L n) s ⊓ nonvanishingOpen Y
        (MonoidalCategory.tensorPow L m) t := by
  have h := DCAG.SectionProduct.nonvanishingOpen_mul L n m (secOf L s) (secOf L t)
  rwa [← mulSections_globalSection, globalSection_secOf, globalSection_secOf] at h

/-- The product of global sections of tensor powers is commutative, up to the transport
`DCAG.GradedSections.powCongr` between the degrees `n + m` and `m + n`. -/
theorem mulSections_comm {n m : ℕ} (s : Γ(MonoidalCategory.tensorPow L n, ⊤))
    (t : Γ(MonoidalCategory.tensorPow L m, ⊤)) :
    (powCongr L (Nat.add_comm n m)).app ⊤ (mulSections L s t) = mulSections L t s := by
  rw [← globalSection_secOf L s, ← globalSection_secOf L t, mulSections_globalSection,
    mulSections_globalSection, ← DCAG.SectionProduct.globalSection_comp,
    DCAG.GradedSections.mul_comm']

omit [DCAG.Ample.IsInvertibleModule Y L] in
/-- If the restriction of `t` is `y` times the restriction of `u`, then the same holds for the
products with a fixed `s`. -/
theorem resTop_mulSections_smul_right {n m : ℕ} (s : Γ(MonoidalCategory.tensorPow L n, ⊤))
    {t u : Γ(MonoidalCategory.tensorPow L m, ⊤)} {V : Y.Opens} {y : Γ(Y, V)}
    (h : resTop (MonoidalCategory.tensorPow L m) t V = y • resTop (MonoidalCategory.tensorPow L m) u
      V) :
    resTop (MonoidalCategory.tensorPow L (n + m)) (mulSections L s t) V
      = y • resTop (MonoidalCategory.tensorPow L (n + m)) (mulSections L s u) V := by
  rw [resTop_mulSections, resTop_mulSections, h, Scheme.Modules.Hom.app_smul]

/-- If the restriction of `s` is `y` times the restriction of `u`, then the same holds for the
products with a fixed `t`. -/
theorem resTop_mulSections_smul_left {n m : ℕ} {s u : Γ(MonoidalCategory.tensorPow L n, ⊤)}
    (t : Γ(MonoidalCategory.tensorPow L m, ⊤)) {V : Y.Opens} {x : Γ(Y, V)}
    (h : resTop (MonoidalCategory.tensorPow L n) s V = x • resTop (MonoidalCategory.tensorPow L n) u
      V) :
    resTop (MonoidalCategory.tensorPow L (n + m)) (mulSections L s t) V
      = x • resTop (MonoidalCategory.tensorPow L (n + m)) (mulSections L u t) V := by
  have key : ∀ v : Γ(MonoidalCategory.tensorPow L n, ⊤),
      resTop (MonoidalCategory.tensorPow L (n + m)) (mulSections L v t) V
        = (powCongr L (Nat.add_comm m n)).app V
            (resTop (MonoidalCategory.tensorPow L (m + n)) (mulSections L t v) V) := fun v ↦ by
    rw [← DCAG.TensorPowerTrivialize.resTop_app, mulSections_comm]
  rw [key s, key u, resTop_mulSections_smul_right L t h, Scheme.Modules.Hom.app_smul]

end Bridge

/-! ### The input datum: a degreewise multiplicative family of sections -/

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]

/-- The graded map `ψ : A^{(d)} → Γ_*(Y, L)` ([Stacks, Tag 01N8]): for each `n` an additive map from
`𝒜 (n * d)` to the global sections of `L ^⊗ n`, multiplicative across degrees. The condition
`ψ(1) = 1` is not part of it. -/
structure VeroneseSections (𝒜 : ℕ → σ) [GradedRing 𝒜] (d : ℕ) {Y : Scheme.{u}}
    (L : Y.Modules) where
  /-- The degree-`n` component, a map `𝒜 (n * d) →+ Γ(L ^⊗ n, ⊤)`. -/
  toFun : ∀ n : ℕ, 𝒜 (n * d) →+ Γ(MonoidalCategory.tensorPow L n, ⊤)
  /-- Multiplicativity across degrees. -/
  map_mul : ∀ (n m : ℕ) (a : 𝒜 (n * d)) (b : 𝒜 (m * d)) (ab : 𝒜 ((n + m) * d)),
    (ab : A) = (a : A) * (b : A) → toFun (n + m) ab = mulSections L (toFun n a) (toFun m b)

namespace VeroneseSections

variable {𝒜 : ℕ → σ} [GradedRing 𝒜] {d : ℕ} {Y : Scheme.{u}} {L : Y.Modules}
  (ψ : VeroneseSections 𝒜 d L) {f : A}

/-- The `n`-th power `s ^ n = ψ(f ^ n)` of the section `s = ψ(f)`. -/
def pow (hf : f ∈ 𝒜 d) (n : ℕ) : Γ(MonoidalCategory.tensorPow L n, ⊤) :=
  ψ.toFun n ⟨f ^ n, DCAG.MorphismToProj.HomogeneousRatios.pow_mem hf n⟩

/-- The value of `ψ` on any element of degree `nd` whose underlying element is `f ^ n` is the
`n`-th power. -/
theorem toFun_eq_pow (hf : f ∈ 𝒜 d) (n : ℕ) (a : 𝒜 (n * d)) (ha : (a : A) = f ^ n) :
    ψ.toFun n a = ψ.pow hf n :=
  congrArg (fun z : 𝒜 (n * d) ↦ ψ.toFun n z) (Subtype.ext ha)

/-- `s ^ n · s ^ m = s ^ (n + m)` for `s = ψ(f)`. -/
theorem mulSections_pow (hf : f ∈ 𝒜 d) (n m : ℕ) :
    mulSections L (ψ.pow hf n) (ψ.pow hf m) = ψ.pow hf (n + m) :=
  (ψ.map_mul n m _ _ _ (pow_add f n m)).symm

variable [DCAG.Ample.IsInvertibleModule Y L]

/-- `Y_s ⊆ Y_{s^n}` for every `n`, including `n = 0`. -/
theorem le_nonvanishingOpen_pow (hf : f ∈ 𝒜 d) (n : ℕ) :
    nonvanishingOpen Y (MonoidalCategory.tensorPow L 1) (ψ.pow hf 1)
      ≤ nonvanishingOpen Y (MonoidalCategory.tensorPow L n) (ψ.pow hf n) := by
  induction n with
  | zero =>
      have h := nonvanishingOpen_mulSections L (ψ.pow hf 0) (ψ.pow hf 1)
      rw [ψ.mulSections_pow hf 0 1] at h
      exact h.le.trans inf_le_left
  | succ n ih =>
      have h := nonvanishingOpen_mulSections L (ψ.pow hf n) (ψ.pow hf 1)
      rw [ψ.mulSections_pow hf n 1] at h
      rw [h]
      exact le_inf ih le_rfl

/-! ### The ratio by a power of the trivializing section -/

section Ratio

variable (hf : f ∈ 𝒜 d) {W : Y.Opens}
  (hW : W ≤ nonvanishingOpen Y (MonoidalCategory.tensorPow L 1) (ψ.pow hf 1))

include hW

/-- Every power of the trivializing section is nonvanishing on `W`. -/
theorem le_nonvanishingOpen (n : ℕ) :
    W ≤ nonvanishingOpen Y (MonoidalCategory.tensorPow L n) (ψ.pow hf n) :=
  hW.trans (ψ.le_nonvanishingOpen_pow hf n)

/-- The ratio `x / s ^ n` of a global section of `L ^⊗ n` by the `n`-th power of `s`, over an open
`W` in `Y_s`. -/
def ratio (n : ℕ) (x : Γ(MonoidalCategory.tensorPow L n, ⊤)) : Γ(Y, W) :=
  (trivEquiv (MonoidalCategory.tensorPow L n) (ψ.pow hf n)
    (ψ.le_nonvanishingOpen hf hW n)).symm (resTop (MonoidalCategory.tensorPow L n) x W)

/-- The ratio, as an additive map. -/
def ratioHom (n : ℕ) : Γ(MonoidalCategory.tensorPow L n, ⊤) →+ Γ(Y, W) :=
  ((trivEquiv (MonoidalCategory.tensorPow L n) (ψ.pow hf n)
    (ψ.le_nonvanishingOpen hf hW n)).symm.toAddMonoidHom).comp
        (resTopHom (MonoidalCategory.tensorPow L n) W)

/-- The map `ratioHom` sends a global section `x` of `L ^⊗ n` to the ratio `x / s ^ n`. -/
@[simp] theorem ratioHom_apply (n : ℕ) (x : Γ(MonoidalCategory.tensorPow L n, ⊤)) :
    ψ.ratioHom hf hW n x = ψ.ratio hf hW n x := rfl

/-- The identity that defines the ratio: `x|_W = (x / s^n) · (s^n)|_W`. -/
theorem resTop_eq_ratio_smul (n : ℕ) (x : Γ(MonoidalCategory.tensorPow L n, ⊤)) :
    resTop (MonoidalCategory.tensorPow L n) x W
      = ψ.ratio hf hW n x • resTop (MonoidalCategory.tensorPow L n) (ψ.pow hf n) W :=
  (DCAG.TensorPowerTrivialize.trivEquiv_symm_smul (MonoidalCategory.tensorPow L n) (ψ.pow hf n)
    (ψ.le_nonvanishingOpen hf hW n) (resTop (MonoidalCategory.tensorPow L n) x W)).symm

/-- The ratio is the unique such scalar. -/
theorem ratio_eq_of_resTop_eq {n : ℕ} {x : Γ(MonoidalCategory.tensorPow L n, ⊤)} {c : Γ(Y, W)}
    (h : resTop (MonoidalCategory.tensorPow L n) x W = c • resTop (MonoidalCategory.tensorPow L n)
      (ψ.pow hf n) W) :
    ψ.ratio hf hW n x = c := by
  rw [ratio, h]
  exact (trivEquiv (MonoidalCategory.tensorPow L n) (ψ.pow hf n)
    (ψ.le_nonvanishingOpen hf hW n)).symm_apply_apply c

/-- The ratio of a power by itself is `1`. -/
@[simp] theorem ratio_pow (n : ℕ) : ψ.ratio hf hW n (ψ.pow hf n) = 1 :=
  ψ.ratio_eq_of_resTop_eq hf hW (by rw [one_smul])

/-- The ratio over a smaller open is the restriction of the ratio over `W`. -/
theorem ratio_res {W' : Y.Opens} (h : W' ≤ W) (n : ℕ) (x : Γ(MonoidalCategory.tensorPow L n, ⊤)) :
    Y.presheaf.map (homOfLE h).op (ψ.ratio hf hW n x) = ψ.ratio hf (h.trans hW) n x := by
  refine (ψ.ratio_eq_of_resTop_eq hf (h.trans hW) ?_).symm
  have h0 := congrArg (fun z : Γ(MonoidalCategory.tensorPow L n, W) ↦
    (MonoidalCategory.tensorPow L n).presheaf.map (homOfLE h).op z)
      (ψ.resTop_eq_ratio_smul hf hW n x)
  rwa [DCAG.TensorPowerTrivialize.res_resTop,
    DCAG.TensorPowerTrivialize.map_smul_resTop] at h0

/-! ### The homogeneous ratios, and the chart -/

/-- The family of homogeneous ratios `a / f ^ n ↦ ψ(a) / s ^ n` ([Stacks, Tag 01N8]). It gives the
ring map `ψ_{(f)} : A_{(f)} → Γ(Y_s, 𝒪_Y)` and the chart morphism `Y_s ⟶ D₊(f)`. -/
def homogeneousRatios : DCAG.MorphismToProj.HomogeneousRatios 𝒜 hf ↥Γ(Y, W) where
  toFun n := (ψ.ratioHom hf hW n).comp (ψ.toFun n)
  map_one a ha := by
    change ψ.ratio hf hW 0 (ψ.toFun 0 a) = 1
    rw [ψ.toFun_eq_pow hf 0 a (by rw [ha, pow_zero]), ratio_pow]
  map_mul n m a b ab hab := by
    change ψ.ratio hf hW (n + m) (ψ.toFun (n + m) ab)
      = ψ.ratio hf hW n (ψ.toFun n a) * ψ.ratio hf hW m (ψ.toFun m b)
    refine ψ.ratio_eq_of_resTop_eq hf hW ?_
    rw [ψ.map_mul n m a b ab hab,
      resTop_mulSections_smul_right L (ψ.toFun n a)
        (ψ.resTop_eq_ratio_smul hf hW m (ψ.toFun m b)),
      resTop_mulSections_smul_left L (ψ.pow hf m)
        (ψ.resTop_eq_ratio_smul hf hW n (ψ.toFun n a)),
      ψ.mulSections_pow hf n m, smul_smul, mul_comm]
  map_den a ha := by
    change ψ.ratio hf hW 1 (ψ.toFun 1 a) = 1
    rw [ψ.toFun_eq_pow hf 1 a (by rw [ha, pow_one]), ratio_pow]

/-- `ψ(a)|_W = ψ_{(f)}(a/f^n) · (s^n)|_W`, where `ψ_{(f)}` is the ring map of the chart ([Stacks,
Tag 01N8 (b)]). -/
theorem resTop_eq_lift_smul (hd : 0 < d) (n : ℕ) (x : A) (hx : x ∈ 𝒜 (n • d)) (a : 𝒜 (n * d))
    (ha : (a : A) = x) :
    resTop (MonoidalCategory.tensorPow L n) (ψ.toFun n a) W
      = (ψ.homogeneousRatios hf hW).lift hd
          (HomogeneousLocalization.Away.mk 𝒜 hf n x hx)
        • resTop (MonoidalCategory.tensorPow L n) (ψ.pow hf n) W := by
  rw [(ψ.homogeneousRatios hf hW).lift_mk hd n x hx a ha]
  exact ψ.resTop_eq_ratio_smul hf hW n (ψ.toFun n a)

/-- The ring map `ψ_{(f)} : A_{(f)} → Γ(Y_s, 𝒪_Y)` is compatible with restriction, on the fractions
`a / f ^ n`. -/
theorem lift_mk_res (hd : 0 < d) {W' : Y.Opens} (h : W' ≤ W) (n : ℕ) (x : A)
    (hx : x ∈ 𝒜 (n • d)) :
    Y.presheaf.map (homOfLE h).op
        ((ψ.homogeneousRatios hf hW).lift hd (HomogeneousLocalization.Away.mk 𝒜 hf n x hx))
      = (ψ.homogeneousRatios hf (h.trans hW)).lift hd
          (HomogeneousLocalization.Away.mk 𝒜 hf n x hx) := by
  have hxm : x ∈ 𝒜 (n * d) := by simpa [smul_eq_mul] using hx
  rw [(ψ.homogeneousRatios hf hW).lift_mk hd n x hx ⟨x, hxm⟩ rfl,
    (ψ.homogeneousRatios hf (h.trans hW)).lift_mk hd n x hx ⟨x, hxm⟩ rfl]
  exact ψ.ratio_res hf hW h n (ψ.toFun n ⟨x, hxm⟩)

/-- The ring map for a smaller open is the ring map for `W` followed by restriction. -/
theorem lift_res (hd : 0 < d) {W' : Y.Opens} (h : W' ≤ W) :
    (ψ.homogeneousRatios hf (h.trans hW)).lift hd
      = (CommRingCat.Hom.hom (Y.presheaf.map (homOfLE h).op)).comp
          ((ψ.homogeneousRatios hf hW).lift hd) :=
  DCAG.ProjGlobalSectionsAppTop.away_ringHom_ext 𝒜 hf fun n x hx ↦
    (ψ.lift_mk_res hf hW hd h n x hx).symm

/-- The morphism `W ⟶ D₊(f)` given by the ratios of the sections, for `W` an open on which the
section `ψ(f)` generates ([Stacks, Tag 01N8]). -/
def chart (hd : 0 < d) : W.toScheme ⟶ (AlgebraicGeometry.Proj.basicOpen 𝒜 f).toScheme :=
  (ψ.homogeneousRatios hf hW).chart hd

/-- The chart morphism as a morphism to the open `U_d`. -/
def toDegreeOpen (hd : 0 < d) :
    W.toScheme ⟶ (AlgebraicGeometry.Proj.degreeOpen 𝒜 d).toScheme :=
  (ψ.homogeneousRatios hf hW).toDegreeOpen hd

/-- The charts of `W` and of an open `W' ≤ W` are compatible with the inclusion. -/
theorem homOfLE_chart (hd : 0 < d) {W' : Y.Opens} (h : W' ≤ W) :
    Y.homOfLE h ≫ ψ.chart hf hW hd = ψ.chart hf (h.trans hW) hd := by
  rw [chart, chart, DCAG.MorphismToProj.HomogeneousRatios.chart,
    DCAG.MorphismToProj.HomogeneousRatios.chart, ← Category.assoc,
    (ψ.homogeneousRatios hf hW).homOfLE_toSpecAway hd h
      (ψ.homogeneousRatios hf (h.trans hW)) (ψ.lift_res hf hW hd h)]

/-- The chart morphism to `U_d` over a smaller open is the restriction of that over `W`. -/
theorem homOfLE_toDegreeOpen (hd : 0 < d) {W' : Y.Opens} (h : W' ≤ W) :
    Y.homOfLE h ≫ ψ.toDegreeOpen hf hW hd = ψ.toDegreeOpen hf (h.trans hW) hd := by
  rw [toDegreeOpen, toDegreeOpen, DCAG.MorphismToProj.HomogeneousRatios.toDegreeOpen,
    DCAG.MorphismToProj.HomogeneousRatios.toDegreeOpen, ← Category.assoc]
  exact congrArg (· ≫ _) (ψ.homOfLE_chart hf hW hd h)

end Ratio

end VeroneseSections

end DCAG.AlgebraicGeometry.ProjChartFromRatios
