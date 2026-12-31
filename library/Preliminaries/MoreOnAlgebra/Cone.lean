/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/Cone.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCofiber
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CommutativeAlgebra.ExteriorAlgebra.Prod
public import Preliminaries.DividedPowerAlgebra.TateResolution.ExteriorDividedPowers
public import Preliminaries.MoreOnAlgebra.Semilinear
public import Preliminaries.Tags.StacksAttribute
public meta import Preliminaries.Tags.StacksAttribute

/-!
# The Koszul complex of `phi'` as a cone

Let `phi : E → R` be a linear functional on a module over a commutative ring `R`, let `f ∈ R`, and
let `phi' : E ⊕ R → R`, `phi'(e, r) = phi(e) + f r`.  The Koszul complex of `phi'` is the cone of
multiplication by `f` on the Koszul complex of `phi`.

## Main definitions

* `DCAG.MappingCone.NatIndexed.coneComplex`: the cone `C(g)` of a chain map `g : A ⟶ B`, with
  `C(g)₀ = B₀`, `C(g)_{n+1} = B_{n+1} ⊕ Aₙ` and differential `(b, a) ↦ (d_B b + g a, - d_A a)`.
* `DCAG.MappingCone.NatIndexed.mulByF`: multiplication by `f` on a chain complex.
* `DCAG.MappingCone.NatIndexed.phiPrime`: the functional `phi'` on `E × R`.

## Main results

* `DCAG.MappingCone.NatIndexed.koszulComplex_phiPrime_iso_cone`: `C(f) ≅ K(phi')`, with the
  prescribed components `Θₙ`.
* `Koszul.seqComplex_snoc_iso_cone`: the Koszul complex of `Fin.snoc f a` is isomorphic to the
  cone of multiplication by `a` on the Koszul complex of `f`.

## References

* [Stacks Project, Tag 0627](https://stacks.math.columbia.edu/tag/0627)
* [Stacks Project, Tag 0628](https://stacks.math.columbia.edu/tag/0628)
* [Stacks Project, Tag 0629](https://stacks.math.columbia.edu/tag/0629)
-/

@[expose] public section

-- The cone objects `coneX` are `ModuleCat.of R (B.X (n+1) × A.X n)`, so recognizing an
-- element of `coneX … (n+1)` as a pair requires unfolding `coneX` and `ModuleCat.of`;
-- the `rw`/`simpa` steps in the `thetaLin` bijectivity proofs rely on that unfolding.
set_option backward.isDefEq.respectTransparency false

open scoped ExteriorAlgebra
open CategoryTheory
open DividedPowers.TateResolution.ExteriorOddVariable

namespace DCAG.MappingCone.NatIndexed

universe u v w

variable {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E] [Module R E]

/-! ## The cone of a chain map -/

section Cone

variable (A B : ChainComplex (ModuleCat.{w} R) ℕ) (g : A ⟶ B)

/-- Objects of the cone complex: `C(g)₀ = B₀`, `C(g)_{n+1} = B_{n+1} ⊕ Aₙ`. -/
noncomputable def coneX : ℕ → ModuleCat.{w} R
  | 0 => B.X 0
  | (n+1) => ModuleCat.of R (B.X (n+1) × A.X n)

/-- The cone differential in degree `0`: `(b, a) ↦ d_B b + g a`. -/
noncomputable def coneD0lin : (B.X 1 × A.X 0) →ₗ[R] B.X 0 :=
  (B.d 1 0).hom.comp (LinearMap.fst R (B.X 1) (A.X 0)) +
  (g.f 0).hom.comp (LinearMap.snd R (B.X 1) (A.X 0))

/-- The cone differential in degree `n+1`: `(b, a) ↦ (d_B b + g a, - d_A a)`. -/
noncomputable def coneDSlin (n : ℕ) :
    (B.X (n+2) × A.X (n+1)) →ₗ[R] (B.X (n+1) × A.X n) :=
  LinearMap.prod
    ((B.d (n+2) (n+1)).hom.comp (LinearMap.fst R (B.X (n+2)) (A.X (n+1))) +
     (g.f (n+1)).hom.comp (LinearMap.snd R (B.X (n+2)) (A.X (n+1))))
    (-((A.d (n+1) n).hom.comp (LinearMap.snd R (B.X (n+2)) (A.X (n+1)))))

/-- The cone differential as a morphism `C(g)_{n+1} ⟶ C(g)ₙ`. -/
noncomputable def coneD : (n : ℕ) → (coneX A B (n+1) ⟶ coneX A B n)
  | 0 => ModuleCat.ofHom (coneD0lin A B g)
  | (n+1) => ModuleCat.ofHom (coneDSlin A B g n)

private theorem dB_dB (i j k : ℕ) (x) : (B.d j k).hom ((B.d i j).hom x) = 0 := by
  rw [← ModuleCat.comp_apply, B.d_comp_d i j k]; rfl

private theorem dA_dA (i j k : ℕ) (x) : (A.d j k).hom ((A.d i j).hom x) = 0 := by
  rw [← ModuleCat.comp_apply, A.d_comp_d i j k]; rfl

private theorem gcomm (i j : ℕ) (x) :
    (B.d i j).hom ((g.f i).hom x) = (g.f j).hom ((A.d i j).hom x) := by
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, g.comm i j]

/-- The cone differential squares to zero. -/
theorem coneD_comp (n : ℕ) : coneD A B g (n+1) ≫ coneD A B g n = 0 := by
  ext x
  cases n with
  | zero =>
    obtain ⟨b, a⟩ := x
    change coneD0lin A B g (coneDSlin A B g 0 (b, a)) = 0
    simp only [coneD0lin, coneDSlin, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.prod_apply, Function.prod_apply,
      LinearMap.neg_apply, map_add, map_neg]
    rw [gcomm A B g 1 0, dB_dB B 2 1 0]
    abel
  | succ m =>
    obtain ⟨b, a⟩ := x
    change coneDSlin A B g m (coneDSlin A B g (m+1) (b, a)) = 0
    simp only [coneDSlin, LinearMap.prod_apply, Function.prod_apply, LinearMap.add_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearMap.neg_apply, map_add, map_neg, Prod.mk_eq_zero]
    refine ⟨?_, ?_⟩
    · rw [gcomm A B g (m+2) (m+1), dB_dB B (m+1+2) (m+2) (m+1)]
      abel
    · rw [dA_dA A (m+1+1) (m+1) m]
      abel

/-- The cone `C(g)` of a chain map `g : A ⟶ B`, as a chain complex. -/
noncomputable def coneComplex : ChainComplex (ModuleCat.{w} R) ℕ :=
  ChainComplex.of (coneX A B) (coneD A B g) (coneD_comp A B g)

end Cone

/-! ## Multiplication by `f`, and the functional `phi'` on `E' = E ⊕ R` -/

/-- Multiplication by `f ∈ R` on a chain complex, as a chain map (`f • 𝟙`).  Its
component in each degree `n` is `a ↦ f • a`. -/
noncomputable def mulByF (K : ChainComplex (ModuleCat.{w} R) ℕ) (f : R) : K ⟶ K :=
  f • 𝟙 K

/-- In degree `n`, `mulByF K f` acts by `x ↦ f • x`. -/
@[simp] theorem mulByF_f (K : ChainComplex (ModuleCat.{w} R) ℕ) (f : R) (n : ℕ) (x : K.X n) :
    (mulByF K f).f n x = f • x := rfl

/-- The dual map `phi' : E ⊕ R → R`, `phi'(e, r) = phi(e) + f • r`. -/
noncomputable def phiPrime (φ : Module.Dual R E) (f : R) : Module.Dual R (E × R) :=
  φ.comp (LinearMap.fst R E R) + f • (LinearMap.snd R E R)

/-- The value of `phiPrime φ f` at `(e, r)` is `φ e + f * r`. -/
@[simp] theorem phiPrime_apply (φ : Module.Dual R E) (f : R) (e : E) (r : R) :
    phiPrime φ f (e, r) = φ e + f * r := by
  simp [phiPrime]

/-! ## The degreewise comparison maps `Θₙ` -/

/-- `Θ` on the first summand: the degree-`n` restriction `⋀ⁿ E → ⋀ⁿ E'` of `incl`. -/
noncomputable def inclPow (n : ℕ) : (⋀[R]^n E) →ₗ[R] (⋀[R]^n (E × R)) :=
  ((incl (M := E)).toLinearMap.domRestrict (⋀[R]^n E)).codRestrict
    (⋀[R]^n (E × R)) fun x ↦ by
      have h := (exteriorPower.map n (LinearMap.inl R E R) x).2
      rwa [exteriorPower.coe_map] at h

/-- The underlying element of `inclPow n x` in `⋀ E'` is `incl x`. -/
@[simp] theorem inclPow_coe (n : ℕ) (x : ⋀[R]^n E) :
    (inclPow n x : ExteriorAlgebra R (E × R)) = incl (M := E) x := rfl

/-- `⋀^{n+1} E'` is spanned by products of a generator with an element of `⋀ⁿ E'`. -/
private theorem exteriorPower_succ_eq_range_mul (n : ℕ) :
    ⋀[R]^(n+1) (E × R) = (ExteriorAlgebra.ι R).range * ⋀[R]^n (E × R) := pow_succ' _ _

/-- Wedging with `e₀` raises exterior degree by one: it maps `⋀^{n} E` (included into
`⋀ⁿ E'`) into `⋀^{n+1} E'`. -/
theorem gen_wedge_grade (n : ℕ) :
    (⋀[R]^n (E × R)).map ((LinearMap.mulLeft R (gen (R := R) (M := E)))) ≤
      ⋀[R]^(n+1) (E × R) := by
  rw [Submodule.map_le_iff_le_comap]
  intro x hx
  rw [Submodule.mem_comap]
  change gen (R := R) (M := E) * x ∈ _
  rw [exteriorPower_succ_eq_range_mul]
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hx

/-- `Θ` on the second summand: the map `⋀^{n-1} E → ⋀ⁿ E'`, `x ↦ e₀ ∧ (incl x)`. -/
noncomputable def wedgeE0Pow (n : ℕ) : (⋀[R]^(n-1) E) →ₗ[R] (⋀[R]^n (E × R)) :=
  match n with
  | 0 => 0
  | (m+1) =>
    (((LinearMap.mulLeft R (gen (R := R) (M := E))).domRestrict
        (⋀[R]^m (E × R))).codRestrict
        (⋀[R]^(m+1) (E × R))
        (fun x ↦ gen_wedge_grade m (Submodule.mem_map_of_mem x.2))).comp (inclPow m)

/-- In degree `m + 1`, `wedgeE0Pow` sends `x` to `e₀ * x` in `⋀ E'`. -/
theorem wedgeE0Pow_succ_coe (m : ℕ) (x : ⋀[R]^m E) :
    (wedgeE0Pow (m+1) x : ExteriorAlgebra R (E × R))
      = gen (R := R) (M := E) * incl (M := E) x := rfl

/-! ## Projection and contraction by the `R`-coordinate -/

/-- Involution-graded Leibniz rule for the Koszul contraction. -/
theorem contraction_leibniz {F : Type*} [AddCommGroup F] [Module R F]
    (φ : Module.Dual R F) (x : ExteriorAlgebra R F) :
    ∀ y : ExteriorAlgebra R F,
      Koszul.contraction φ (x * y)
        = Koszul.contraction φ x * y + CliffordAlgebra.involute x * Koszul.contraction φ y := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    intro y
    rw [CliffordAlgebra.contractLeft_algebraMap, zero_mul, zero_add,
      AlgHom.commutes, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]
  | ι v =>
    intro y
    rw [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι,
      CliffordAlgebra.involute_ι, ← Algebra.smul_def, neg_mul]
    abel
  | mul a b ha hb =>
    intro y
    rw [mul_assoc, ha (b * y), hb y, ha b, map_mul (CliffordAlgebra.involute)]
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, add_mul]
    abel
  | add a b ha hb =>
    intro y
    rw [add_mul, map_add, map_add, map_add, ha, hb, add_mul, add_mul]
    abel

/-- `proj` sends the generator `ι (e, r)` to `ι e`. -/
@[simp] theorem proj_ι (er : E × R) :
    proj (ExteriorAlgebra.ι R er) = ExteriorAlgebra.ι R er.1 := by
  rw [proj, ExteriorAlgebra.map_apply_ι]; rfl

/-- Contraction by the `R`-coordinate satisfies
`contr (ι v * x) = v.2 • x - ι v * contr x`. -/
theorem contr_ι_mul (v : E × R) (x : ExteriorAlgebra R (E × R)) :
    contr (ExteriorAlgebra.ι R v * x) = v.2 • x - ExteriorAlgebra.ι R v * contr x :=
  CliffordAlgebra.contractLeft_ι_mul (LinearMap.snd R E R) v x

/-- Contraction by the `R`-coordinate vanishes on scalars. -/
@[simp] theorem contr_algebraMap (r : R) :
    contr (algebraMap R (ExteriorAlgebra R (E × R)) r) = 0 :=
  CliffordAlgebra.contractLeft_algebraMap _ (LinearMap.snd R E R) r

/-- Contraction by the `R`-coordinate sends `ι v` to the scalar `v.2`. -/
theorem contr_ι (v : E × R) :
    contr (ExteriorAlgebra.ι R v) = algebraMap R _ v.2 :=
  CliffordAlgebra.contractLeft_ι _ (LinearMap.snd R E R) v

/-- Involution-graded Leibniz rule for `contr`. -/
theorem contr_leibniz (x y : ExteriorAlgebra R (E × R)) :
    contr (x * y) = contr x * y + CliffordAlgebra.involute x * contr y :=
  contraction_leibniz (LinearMap.snd R E R) x y

/-! ## Intertwining the Koszul differentials -/

/-- `incl` commutes with the grade involution. -/
theorem incl_involute (x : ExteriorAlgebra R E) :
    incl (M := E) (CliffordAlgebra.involute x)
      = CliffordAlgebra.involute (incl (M := E) x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | ι e =>
    rw [CliffordAlgebra.involute_ι, map_neg, incl_apply_ι, CliffordAlgebra.involute_ι]
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, ha, hb]

/-- The Koszul contraction `φ'` intertwines with `incl`:
`contract_{φ'} ∘ incl = incl ∘ contract_{φ}`. -/
theorem contraction_phiPrime_incl (φ : Module.Dual R E) (f : R)
    (y : ExteriorAlgebra R E) :
    Koszul.contraction (phiPrime φ f) (incl (M := E) y)
      = incl (M := E) (Koszul.contraction φ y) := by
  induction y using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap,
      CliffordAlgebra.contractLeft_algebraMap, map_zero]
  | ι e =>
    rw [incl_apply_ι, CliffordAlgebra.contractLeft_ι, CliffordAlgebra.contractLeft_ι,
      phiPrime_apply, AlgHom.commutes]
    simp
  | mul a b ha hb =>
    rw [map_mul, contraction_leibniz, contraction_leibniz, ha, hb,
      ← incl_involute, ← map_mul, ← map_mul, ← map_add]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, ha, hb, ← map_add]

/-! ## The isomorphism `K(phi') ≅ C(f)` -/

/-- The degreewise comparison map `Θₙ : C(f)ₙ → ⋀ⁿ E'` as an `R`-linear map. In degree `0`,
`coneX … 0 = ⋀⁰E` and `Θ₀ = inclPow 0`; in degree `n+1`, `coneX … (n+1) = ⋀^{n+1}E × ⋀ⁿE` and
`Θ_{n+1}` is the coproduct of `inclPow (n+1)` and `wedgeE0Pow (n+1)`. -/
noncomputable def thetaLin (φ : Module.Dual R E) :
    (n : ℕ) →
      (coneX (Koszul.complex φ) (Koszul.complex φ) n) →ₗ[R] (⋀[R]^n (E × R))
  | 0 => inclPow 0
  | (n+1) => LinearMap.coprod (inclPow (n+1)) (wedgeE0Pow (n+1))

/-- In degree `0`, `thetaLin φ 0` is `inclPow 0`. -/
@[simp] theorem thetaLin_zero (φ : Module.Dual R E) (x : ⋀[R]^0 E) :
    thetaLin φ 0 x = inclPow 0 x := rfl

/-- In degree `n + 1`, `thetaLin φ (n + 1)` sends `(b, a)` to
`inclPow (n + 1) b + wedgeE0Pow (n + 1) a`. -/
@[simp] theorem thetaLin_succ (φ : Module.Dual R E) (n : ℕ)
    (b : ⋀[R]^(n + 1) E) (a : ⋀[R]^n E) :
    thetaLin φ (n+1) (b, a) = inclPow (n+1) b + wedgeE0Pow (n+1) a := rfl

/-- `incl (proj (ι v)) = ι v - v.2 • e₀`. -/
theorem incl_proj_ι (v : E × R) :
    incl (M := E) (proj (ExteriorAlgebra.ι R v))
      = ExteriorAlgebra.ι R v - v.2 • gen (R := R) (M := E) := by
  rw [proj_ι, incl_apply_ι, gen, ← map_smul, ← map_sub]
  congr 1
  ext <;> simp

/-- `e₀` anticommutes with the generators of `⋀ E'`. -/
theorem gen_mul_ι (v : E × R) :
    gen (R := R) (M := E) * ExteriorAlgebra.ι R v
      = -(ExteriorAlgebra.ι R v * gen (R := R) (M := E)) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

private theorem mul_decomp_aux {A : Type*} [Ring A] [Algebra R A] (ι e P Cy y : A) (t : R)
    (hee : e * e = 0) (hanti : e * ι = -(ι * e)) (hy : P + e * Cy = y) :
    (ι - t • e) * P + e * (t • P - (ι - t • e) * Cy) = ι * y := by
  rw [← hy, sub_mul, show (ι - t • e) * Cy = ι * Cy - t • (e * Cy) by rw [sub_mul, smul_mul_assoc],
    mul_sub, mul_sub, mul_smul_comm, mul_smul_comm, ← mul_assoc e e Cy, hee, zero_mul, smul_zero,
    sub_zero, ← mul_assoc e ι Cy, hanti, neg_mul, smul_mul_assoc, mul_add, mul_assoc ι e Cy]
  abel

/-- The element of `⋀(E × R)` reassembled from its two components in `⋀ E`. -/
private noncomputable def decomp (ω : ExteriorAlgebra R (E × R)) :
    ExteriorAlgebra R (E × R) :=
  incl (M := E) (proj ω) + gen (R := R) (M := E) * incl (M := E) (proj (contr ω))

private theorem decomp_add (a b : ExteriorAlgebra R (E × R)) :
    decomp (a + b) = decomp a + decomp b := by
  simp only [decomp, map_add, mul_add]
  abel

private theorem decomp_smul (r : R) (a : ExteriorAlgebra R (E × R)) :
    decomp (r • a) = r • decomp a := by
  simp only [decomp, map_smul, mul_smul_comm, smul_add]

private theorem decomp_ι_mul (v : E × R) {y : ExteriorAlgebra R (E × R)}
    (hy : decomp y = y) : decomp (ExteriorAlgebra.ι R v * y) = ExteriorAlgebra.ι R v * y := by
  rw [decomp, map_mul, map_mul, incl_proj_ι, contr_ι_mul, map_sub, map_smul, map_sub,
    map_smul, map_mul, map_mul, incl_proj_ι]
  exact mul_decomp_aux _ _ _ _ y v.2 gen_mul_gen (gen_mul_ι v) hy

/-- Every `ω ∈ ⋀ E'` decomposes as `incl (proj ω) + e₀ * incl (proj (contr ω))`. -/
theorem incl_proj_add_gen_mul (ω : ExteriorAlgebra R (E × R)) :
    incl (M := E) (proj ω) + gen (R := R) (M := E) * incl (M := E) (proj (contr ω))
      = ω := by
  have h1 : decomp (1 : ExteriorAlgebra R (E × R)) = 1 := by
    rw [decomp, ← map_one (algebraMap R (ExteriorAlgebra R (E × R))), contr_algebraMap]
    simp
  suffices key : ∀ y, decomp y = y → decomp (ω * y) = ω * y by
    simpa only [decomp, mul_one] using key 1 h1
  induction ω using CliffordAlgebra.induction with
  | algebraMap r => intro y hy; rw [← Algebra.smul_def, decomp_smul, hy]
  | ι v => exact fun y hy ↦ decomp_ι_mul v hy
  | mul a b ha hb => intro y hy; rw [mul_assoc]; exact ha _ (hb y hy)
  | add a b ha hb => intro y hy; rw [add_mul, decomp_add, ha y hy, hb y hy]

/-- Elements of `⋀⁰ M` are scalars. -/
theorem exists_algebraMap_of_mem_exteriorPower_zero {M : Type*} [AddCommGroup M] [Module R M]
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^0 M) : ∃ r, algebraMap R _ r = x :=
  Submodule.mem_one.mp (by simpa only [pow_zero] using hx)

/-- `proj` preserves exterior degree: it maps `⋀ᵐ E'` into `⋀ᵐ E`. -/
theorem proj_grade (m : ℕ) :
    (⋀[R]^m (E × R)).map (proj (M := E)).toLinearMap ≤ ⋀[R]^m E := by
  rintro _ ⟨x, hx, rfl⟩
  have h := (exteriorPower.map m (LinearMap.fst R E R) ⟨x, hx⟩).2
  rwa [exteriorPower.coe_map] at h

/-- Contraction by the `R`-coordinate vanishes on `⋀⁰ E'`. -/
private theorem contr_eq_zero_of_mem_exteriorPower_zero {x : ExteriorAlgebra R (E × R)}
    (hx : x ∈ ⋀[R]^0 (E × R)) : contr x = 0 := by
  obtain ⟨r, rfl⟩ := exists_algebraMap_of_mem_exteriorPower_zero hx
  rw [contr_algebraMap]

/-- Contraction by the `R`-coordinate lowers exterior degree by one. -/
theorem contr_grade (m : ℕ) :
    (⋀[R]^m (E × R)).map (contr (M := E)) ≤ ⋀[R]^(m - 1) (E × R) := by
  induction m with
  | zero =>
    rintro _ ⟨x, hx, rfl⟩
    rw [contr_eq_zero_of_mem_exteriorPower_zero hx]
    exact zero_mem _
  | succ k ih =>
    rw [Nat.add_sub_cancel, exteriorPower_succ_eq_range_mul, Submodule.map_le_iff_le_comap,
      Submodule.mul_le]
    rintro _ ⟨v, rfl⟩ b hb
    rw [Submodule.mem_comap, contr_ι_mul]
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ hb) ?_
    rcases k with _ | j
    · rw [contr_eq_zero_of_mem_exteriorPower_zero hb, mul_zero]
      exact zero_mem _
    · rw [exteriorPower_succ_eq_range_mul]
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v)
        (by simpa using ih (Submodule.mem_map_of_mem hb))

/-- `contr (e₀ * incl a) = incl a`. -/
theorem contr_gen_mul_incl (a : ExteriorAlgebra R E) :
    contr (gen (R := R) (M := E) * incl (M := E) a) = incl (M := E) a := by
  rw [gen, contr_ι_mul, contr_incl, mul_zero, sub_zero, one_smul]

/-- `Θ₀` is bijective. -/
theorem thetaLin_zero_bijective (φ : Module.Dual R E) : Function.Bijective (thetaLin φ 0) := by
  refine ⟨fun x y hxy ↦ Subtype.ext ?_, fun ω ↦ ⟨⟨proj (M := E) ω,
    proj_grade 0 (Submodule.mem_map_of_mem ω.2)⟩, Subtype.ext ?_⟩⟩
  · simpa using congrArg (proj (M := E) ∘ Subtype.val) hxy
  · simpa [contr_eq_zero_of_mem_exteriorPower_zero ω.2] using
      incl_proj_add_gen_mul (ω : ExteriorAlgebra R (E × R))

/-- `Θ_{m+1}` is bijective. -/
theorem thetaLin_succ_bijective (φ : Module.Dual R E) (m : ℕ) :
    Function.Bijective (thetaLin φ (m+1)) := by
  refine ⟨?_, fun ω ↦ ?_⟩
  · rintro ⟨b, a⟩ ⟨b', a'⟩ hxy
    have key := congrArg Subtype.val hxy
    rw [thetaLin_succ, thetaLin_succ, AddSubmonoid.coe_add, AddSubmonoid.coe_add, inclPow_coe,
      wedgeE0Pow_succ_coe, inclPow_coe, wedgeE0Pow_succ_coe] at key
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simpa [proj_gen] using congrArg (proj (M := E)) key
    · simpa [contr_incl, contr_gen_mul_incl] using congrArg (proj (M := E) ∘ contr) key
  · have hωc : contr (ω : ExteriorAlgebra R (E × R)) ∈ ⋀[R]^m (E × R) := by
      simpa only [Nat.add_sub_cancel] using contr_grade (m+1) (Submodule.mem_map_of_mem ω.2)
    refine ⟨(⟨proj (M := E) ω, proj_grade (m+1) (Submodule.mem_map_of_mem ω.2)⟩,
        ⟨proj (M := E) (contr ω), proj_grade m (Submodule.mem_map_of_mem hωc)⟩),
      Subtype.ext ?_⟩
    rw [thetaLin_succ, AddSubmonoid.coe_add, inclPow_coe, wedgeE0Pow_succ_coe]
    exact incl_proj_add_gen_mul _

/-- Each `Θₙ` is bijective.  Inside `⋀ E'` there is a canonical splitting
`⋀ⁿ(E ⊕ R) ≅ ⋀ⁿ E ⊕ (e₀ ∧ ⋀^{n-1} E)`, with inverse
`ω ↦ (proj ω, proj (contr ω))`; `Θₙ` is the corresponding isomorphism. -/
theorem thetaLin_bijective (φ : Module.Dual R E) (n : ℕ) :
    Function.Bijective (thetaLin φ n) := by
  cases n with
  | zero => exact thetaLin_zero_bijective φ
  | succ m => exact thetaLin_succ_bijective φ m

/-- `Θ_{n+1}(b, a) = incl b + e₀ * incl a` inside `⋀ E'`. -/
theorem thetaLin_succ_coe (φ : Module.Dual R E) (n : ℕ) (b : ⋀[R]^(n + 1) E) (a : ⋀[R]^n E) :
    (thetaLin φ (n+1) (b, a) : ExteriorAlgebra R (E × R))
      = incl (M := E) b + gen (R := R) (M := E) * incl (M := E) a := rfl

/-- The Koszul contraction of `φ'` sends `e₀` to `f`. -/
theorem contraction_phiPrime_gen (φ : Module.Dual R E) (f : R) :
    Koszul.contraction (phiPrime φ f) (gen (R := R) (M := E))
      = algebraMap R (ExteriorAlgebra R (E × R)) f := by
  rw [gen, CliffordAlgebra.contractLeft_ι, phiPrime_apply]
  simp

/-- The grade involution negates `e₀`. -/
theorem involute_gen : CliffordAlgebra.involute (gen (R := R) (M := E)) = -gen (R := R) (M := E) :=
  CliffordAlgebra.involute_ι _

/-- The Koszul contraction of `φ'` on `incl x + e₀ * incl y`. -/
theorem contraction_phiPrime_incl_add_gen_mul (φ : Module.Dual R E) (f : R)
    (x y : ExteriorAlgebra R E) :
    Koszul.contraction (phiPrime φ f)
        (incl (M := E) x + gen (R := R) (M := E) * incl (M := E) y)
      = incl (M := E) (Koszul.contraction φ x + f • y)
        + gen (R := R) (M := E) * incl (M := E) (-Koszul.contraction φ y) := by
  rw [map_add, contraction_leibniz, contraction_phiPrime_incl, contraction_phiPrime_incl,
    contraction_phiPrime_gen, involute_gen, ← Algebra.smul_def, map_add, map_smul, map_neg, mul_neg,
    neg_mul]
  abel

/-- `Θ` commutes with the differentials in degree one. -/
private theorem d_thetaLin_zero (φ : Module.Dual R E) (f : R)
    (x : coneX (Koszul.complex φ) (Koszul.complex φ) 1) :
    Koszul.d (phiPrime φ f) 0 (thetaLin φ (0 + 1) x) =
      thetaLin φ 0 (coneD0lin (Koszul.complex φ) (Koszul.complex φ)
        (mulByF (Koszul.complex φ) f) x) := by
  obtain ⟨b, a⟩ : (⋀[R]^1 E) × (⋀[R]^0 E) := x
  apply Subtype.ext
  rw [thetaLin_zero, Koszul.d_apply_coe, thetaLin_succ_coe,
    contraction_phiPrime_incl_add_gen_mul]
  change _ = incl (M := E) ((Koszul.d φ 0 b : ExteriorAlgebra R E)
    + f • (a : ExteriorAlgebra R E))
  rw [Koszul.d_apply_coe, Koszul.contraction_eq_zero_of_mem_zero φ a.2, neg_zero,
    map_zero, mul_zero, add_zero]

/-- `Θ` commutes with the differentials in the degrees above one. -/
private theorem d_thetaLin_succ (φ : Module.Dual R E) (f : R) (m : ℕ)
    (x : coneX (Koszul.complex φ) (Koszul.complex φ) (m + 2)) :
    Koszul.d (phiPrime φ f) (m + 1) (thetaLin φ (m + 1 + 1) x) =
      LinearMap.coprod (inclPow (m + 1)) (wedgeE0Pow (m + 1))
        (coneDSlin (Koszul.complex φ) (Koszul.complex φ) (mulByF (Koszul.complex φ) f) m x) := by
  obtain ⟨b, a⟩ := x
  apply Subtype.ext
  rw [Koszul.d_apply_coe, thetaLin_succ_coe, contraction_phiPrime_incl_add_gen_mul,
    LinearMap.coprod_apply, AddSubmonoid.coe_add, inclPow_coe, wedgeE0Pow_succ_coe]
  have hd2 : (Koszul.complex φ).d (m + 2) (m + 1)
      = ModuleCat.ofHom (Koszul.d φ (m + 1)) := Koszul.complex_d φ (m + 1)
  have hd1 : (Koszul.complex φ).d (m + 1) m
      = ModuleCat.ofHom (Koszul.d φ m) := Koszul.complex_d φ m
  congr 2
  · simp only [coneDSlin, LinearMap.prod_apply, Function.prod_apply, LinearMap.add_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, hd2,
      ModuleCat.hom_ofHom, mulByF_f]
    rfl
  · congr 1
    simp only [coneDSlin, LinearMap.prod_apply, Function.prod_apply, LinearMap.neg_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply, hd1, ModuleCat.hom_ofHom]
    rfl

/-- The family `(Θₙ)` is a chain map: it intertwines the cone differential with the
Koszul differential of `φ'`. -/
theorem thetaLin_comm (φ : Module.Dual R E) (f : R) (n : ℕ) :
    (ModuleCat.ofHom (thetaLin φ (n+1))) ≫
        (Koszul.complex (phiPrime φ f)).d (n+1) n
      = (coneComplex (Koszul.complex φ) (Koszul.complex φ)
            (mulByF (Koszul.complex φ) f)).d (n+1) n ≫
        (ModuleCat.ofHom (thetaLin φ n)) := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp]
  simp only [Koszul.complex, coneComplex, ChainComplex.of_d]
  cases n with
  | zero => exact LinearMap.ext (d_thetaLin_zero φ f)
  | succ m => exact LinearMap.ext (d_thetaLin_succ φ f m)

/-- The degreewise isomorphism `C(f)ₙ ≅ Kₙ(phi')` whose forward map is `thetaLin φ n`. -/
noncomputable def thetaIsoX (φ : Module.Dual R E) (f : R) (n : ℕ) :
    (coneComplex (Koszul.complex φ) (Koszul.complex φ) (mulByF (Koszul.complex φ) f)).X n ≅
      (Koszul.complex (phiPrime φ f)).X n :=
  LinearEquiv.toModuleIso (LinearEquiv.ofBijective (thetaLin φ n) (thetaLin_bijective φ n))

/-- The forward map of `thetaIsoX φ f n` is `thetaLin φ n`. -/
@[simp] theorem thetaIsoX_hom (φ : Module.Dual R E) (f : R) (n : ℕ) :
    (thetaIsoX φ f n).hom = ModuleCat.ofHom (thetaLin φ n) := rfl

/-- The cone of multiplication by `f` on the Koszul complex of `phi` is isomorphic, as a chain
complex of `R`-modules, to the Koszul complex of `phi' : E ⊕ R → R`, by an isomorphism with the
prescribed components `Θₙ`: the inclusion on the `⋀ⁿ E` summand and wedging with `e₀ = (0,1)` on
the `⋀^{n-1} E` summand. -/
@[stacks 0628]
theorem koszulComplex_phiPrime_iso_cone (φ : Module.Dual R E) (f : R) :
    ∃ Θ : coneComplex (Koszul.complex φ) (Koszul.complex φ) (mulByF (Koszul.complex φ) f) ≅
        Koszul.complex (phiPrime φ f),
      (∀ x : (⋀[R]^0 E),
        (Θ.hom.f 0).hom (show ((Koszul.complex φ).X 0 : Type (max u v)) from x) = inclPow 0 x) ∧
      (∀ (n : ℕ) (b : (⋀[R]^(n+1) E)) (a : (⋀[R]^n E)),
        (Θ.hom.f (n+1)).hom
            (show ((Koszul.complex φ).X (n+1) × (Koszul.complex φ).X n : Type (max u v))
              from (b, a))
          = inclPow (n+1) b + wedgeE0Pow (n+1) a) := by
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun n ↦ thetaIsoX φ f n) ?_,
    fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  intro i j hij
  obtain rfl : j + 1 = i := hij
  simpa only [thetaIsoX_hom] using thetaLin_comm φ f j

end DCAG.MappingCone.NatIndexed

/-! ## The mapping-cone differential and the Koszul complex of an appended element -/

add_to_stacks 0627 "first projection of the mapping-cone differential"
  HomologicalComplex.homotopyCofiber.d_fstX
add_to_stacks 0627 "second projection of the mapping-cone differential"
  HomologicalComplex.homotopyCofiber.d_sndX
add_to_stacks 0627 "restriction to the first summand"
  HomologicalComplex.homotopyCofiber.inlX_d
add_to_stacks 0627 "restriction to the second summand"
  HomologicalComplex.homotopyCofiber.inrX_d

namespace Koszul

universe u

/-- The linear equivalence `(Fin r → R) × R ≃ₗ[R] (Fin (r + 1) → R)` appending the
second coordinate to the sequence. -/
noncomputable def snocLinearEquiv {R : Type u} [CommRing R] (r : ℕ) :
    ((Fin r → R) × R) ≃ₗ[R] (Fin (r + 1) → R) where
  toFun x := Fin.snoc x.1 x.2
  invFun y := (fun i ↦ y i.castSucc, y (Fin.last r))
  map_add' x y := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c x := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  left_inv x := by ext <;> simp
  right_inv y := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- Under `snocLinearEquiv`, the functional of an appended sequence is the functional
`phiPrime` of the initial segment and the appended element. -/
theorem seqDual_comp_snocLinearEquiv {R : Type u} [CommRing R] {r : ℕ}
    (f : Fin r → R) (a : R) :
    (Koszul.seqDual (Fin.snoc f a)).comp (snocLinearEquiv r).toLinearMap =
      DCAG.MappingCone.NatIndexed.phiPrime (Koszul.seqDual f) a := by
  apply LinearMap.ext
  rintro ⟨x, b⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Koszul.seqDual_apply,
    DCAG.MappingCone.NatIndexed.phiPrime_apply]
  rw [Fin.sum_univ_castSucc]
  simp [snocLinearEquiv, mul_comm]

/-- `exteriorPower.map` agrees with `ExteriorAlgebra.map` on underlying elements. -/
theorem exteriorPower_map_coe {R : Type u} [CommRing R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (g : M →ₗ[R] N) (n : ℕ) (x : ⋀[R]^n M) :
    ((exteriorPower.map n g x : ExteriorAlgebra R N)) =
      ExteriorAlgebra.map g (x : ExteriorAlgebra R M) := by
  have key : ∀ m : Fin n → M,
      ((exteriorPower.map n g (exteriorPower.ιMulti R n m) : ExteriorAlgebra R N)) =
        ExteriorAlgebra.map g
          ((exteriorPower.ιMulti R n m : ExteriorAlgebra R M)) := by
    intro m
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.ιMulti_apply_coe,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti]
  let L₁ : (⋀[R]^n M) →ₗ[R] ExteriorAlgebra R N :=
    (Submodule.subtype _).comp (exteriorPower.map n g)
  let L₂ : (⋀[R]^n M) →ₗ[R] ExteriorAlgebra R N :=
    (ExteriorAlgebra.map g).toLinearMap.comp (Submodule.subtype _)
  have hL : L₁ = L₂ := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span R n M)
    rintro _ ⟨m, rfl⟩
    exact key m
  exact congrFun (congrArg DFunLike.coe hL) x

/-- A linear equivalence of modules induces a linear equivalence of exterior powers. -/
noncomputable def exteriorPowerLinearEquiv {R : Type u} [CommRing R]
    (n : ℕ) {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    (⋀[R]^n M) ≃ₗ[R] (⋀[R]^n N) :=
  LinearEquiv.ofLinearMap (exteriorPower.map n e.toLinearMap)
    (exteriorPower.map n e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp]; simp)
    (by rw [← exteriorPower.map_comp]; simp)

/-- A linear equivalence `e : M ≃ₗ[R] N` identifies the Koszul complex of `φ ∘ e` with
the Koszul complex of `φ`. -/
noncomputable def complexLinearEquiv {R : Type u} [CommRing R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (φ : Module.Dual R N) :
    Koszul.complex (φ.comp e.toLinearMap) ≅ Koszul.complex φ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ LinearEquiv.toModuleIso (exteriorPowerLinearEquiv n e)) (by
      intro i j hij
      obtain rfl : j + 1 = i := hij
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (⋀[R]^(j + 1) M) at x
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, Koszul.complex_d, Koszul.complex_d]
      simp only [LinearEquiv.toModuleIso_hom, exteriorPowerLinearEquiv]
      change Koszul.d φ j (exteriorPower.map (j + 1) e.toLinearMap x) =
        exteriorPower.map j e.toLinearMap (Koszul.d (φ.comp e.toLinearMap) j x)
      apply Subtype.ext
      rw [Koszul.d_apply_coe, exteriorPower_map_coe, exteriorPower_map_coe, Koszul.d_apply_coe]
      exact (map_contractLeft_pow e.toLinearMap φ (j + 1) x x.2).symm)

/-- The Koszul complex of a sequence obtained by appending `a` is isomorphic to the cone of
multiplication by `a` on the Koszul complex of the original sequence. -/
@[stacks 0629]
theorem seqComplex_snoc_iso_cone {R : Type u} [CommRing R] {r : ℕ}
    (f : Fin r → R) (a : R) :
    Nonempty
      (Koszul.seqComplex (Fin.snoc f a) ≅
        DCAG.MappingCone.NatIndexed.coneComplex (Koszul.seqComplex f) (Koszul.seqComplex f)
          (DCAG.MappingCone.NatIndexed.mulByF (Koszul.seqComplex f) a)) := by
  obtain ⟨Θ, -, -⟩ :=
    DCAG.MappingCone.NatIndexed.koszulComplex_phiPrime_iso_cone (Koszul.seqDual f) a
  have h := complexLinearEquiv (snocLinearEquiv (R := R) r) (Koszul.seqDual (Fin.snoc f a))
  rw [seqDual_comp_snocLinearEquiv] at h
  exact ⟨h.symm ≪≫ Θ.symm⟩

end Koszul
