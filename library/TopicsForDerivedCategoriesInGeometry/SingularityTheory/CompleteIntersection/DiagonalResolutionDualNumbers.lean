/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangePrincipal

/-!
# The periodic resolution of the dual numbers over their tensor square

Let `k` be a field, `A = k[t]`, `R = k[t] / (t²)` and `S = R ⊗[k] R = k[x, y] / (x², y²)`.  The
diagonal bimodule `A` has the free resolution `0 → k[x, y] → k[x, y] → A → 0`, whose first map is
the multiplication by `x - y`, so that $\mathcal T_{R/A}$ is the complex `S → S` given by the
multiplication by `x - y`.  In the local ring `S`, the annihilator of `x - y` is `(x + y)` and the
annihilator of `x + y` is `(x - y)`, and `… → S → S → S → R → 0`, with the multiplications by
`x - y` and `x + y` in turn, is a minimal free resolution of `R`.

## Main results

* `DCAG.CompleteIntersection.exists_algEquiv_tensor_polynomial`: `k[t] ⊗[k] k[t]` is
  `k[x, y]`.
* `DCAG.CompleteIntersection.exists_basis_tensor_of_ker_eq_span_X_sq`,
  `DCAG.CompleteIntersection.isLocalRing_tensor_of_ker_eq_span_X_sq`: the ring `S`.
* `DCAG.CompleteIntersection.exists_minimalResolution_of_ker_eq_span_X_sq`: the example.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3.
-/

@[expose] public section

open CategoryTheory Polynomial DerivedCategory

open scoped TensorProduct nonZeroDivisors

universe u

noncomputable section

namespace DCAG.CompleteIntersection

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

/-- The ring `k[t] ⊗[k] k[t]` is `k[x, y]`, where `x` is `t ⊗ 1` and `y` is `1 ⊗ t`. -/
theorem exists_algEquiv_tensor_polynomial (k : Type u) [Field k] :
    ∃ e : MvPolynomial (Fin 2) k ≃ₐ[k] k[X] ⊗[k] k[X],
      e (MvPolynomial.X 0) = X ⊗ₜ[k] 1 ∧ e (MvPolynomial.X 1) = 1 ⊗ₜ[k] X := by
  let f : MvPolynomial (Fin 2) k →ₐ[k] k[X] ⊗[k] k[X] :=
    MvPolynomial.aeval ![X ⊗ₜ[k] 1, 1 ⊗ₜ[k] X]
  let g : k[X] ⊗[k] k[X] →ₐ[k] MvPolynomial (Fin 2) k :=
    Algebra.TensorProduct.productMap (aeval (MvPolynomial.X 0)) (aeval (MvPolynomial.X 1))
  have h₁ : f.comp g = .id k _ := by ext <;> simp [f, g]
  have h₂ : g.comp f = .id k _ := by
    ext i
    fin_cases i <;> simp [f, g]
  exact ⟨.ofAlgHom f g h₁ h₂, by simp [f], by simp [f]⟩

/-- Let `a` and `b` be nonunits of the local ring `S = R ⊗[k] R` which generate each other's
annihilators, and let `a` generate the kernel of the multiplication `S → R`.  The complex
`… → S → S → S`, with the multiplications by `a` and `b` in turn, is a resolution of the diagonal
bimodule `R`, augmented by the multiplication, and its differentials have image in
$\mathfrak m S$. -/
lemma exists_minimalResolution_diagonalModule {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    [IsLocalRing (R ⊗[k] R)] {a b : R ⊗[k] R} (hab : a * b = 0)
    (ha : ∀ z, a * z = 0 → z ∈ Ideal.span {b}) (hb : ∀ z, b * z = 0 → z ∈ Ideal.span {a})
    (ha' : ¬ IsUnit a) (hb' : ¬ IsUnit b)
    (h : RingHom.ker (Algebra.TensorProduct.lmul' k (S := R)) = Ideal.span {a}) :
    ∃ (F : ChainComplex (ModuleCat.{u} (R ⊗[k] R)) ℕ) (e : ∀ n, F.X n ≃ₗ[R ⊗[k] R] R ⊗[k] R)
      (π : F ⟶ (ChainComplex.single₀ _).obj (diagonalModule k R)),
      (∀ (n : ℕ) (z : F.X (n + 1)),
        e n (F.d (n + 1) n z) = (if Even n then a else b) * e (n + 1) z) ∧
      (∀ z : R ⊗[k] R, (show R from π.f 0 ((e 0).symm z)) = Algebra.TensorProduct.lmul' k z) ∧
      QuasiIso π ∧
      ∀ n, LinearMap.range (F.d (n + 1) n).hom ≤
        IsLocalRing.maximalIdeal (R ⊗[k] R) • (⊤ : Submodule (R ⊗[k] R) (F.X n)) := by
  let F := ModuleCat.alternatingResolution hab ha hb
  let j := quotientIsoDiagonalModule h
  refine ⟨F.complex, fun _ ↦ LinearEquiv.refl _ _, F.π ≫ (ChainComplex.single₀ _).map j.hom,
    fun n z ↦ ?_, fun z ↦ ?_, (quasiIso_iff_comp_right _ _).2 F.quasiIso,
    ModuleCat.range_alternatingResolution_d_le hab _ _ ha' hb'⟩
  · split_ifs with hn
    · exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (ModuleCat.alternatingComplex_d_even hab hn)) z).trans (ModuleCat.mulLeftHom_apply _ a z)
    · exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (ModuleCat.alternatingComplex_d_odd hab (Nat.not_even_iff_odd.1 hn))) z).trans
          (ModuleCat.mulLeftHom_apply _ b z)
  · refine (congrArg (fun f : ModuleCat.of (R ⊗[k] R) (R ⊗[k] R) ⟶ _ ↦ j.hom.hom (f.hom z))
      (ModuleCat.alternatingComplexπ_f_zero hab)).trans ?_
    exact quotientIsoDiagonalModule_hom_mk h z

section Example

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {φ : k[X] →ₐ[k] R}
  (hφ : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.span {X ^ 2})

/-- A ring `R` presented by a surjection `k[t] → R` with kernel `(t²)` is `k[t] / (t²)`. -/
def quotientXSqEquiv : (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2}) ≃ₐ[k] R :=
  (Ideal.quotientEquivAlgOfEq k hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hφ)

/-- For a surjection `φ : k[X] → R` with kernel `(X²)`, the isomorphism from `k[X] / (X²)` to `R`
sends the class of `X` to `φ X`. -/
lemma quotientXSqEquiv_root : quotientXSqEquiv hφ hker (quotientXSqRoot k) = φ X :=
  congrArg (quotientXSqEquiv hφ hker) (quotientXSqRoot_eq k)

include hker in
/-- For a homomorphism `φ : k[X] → R` with kernel `(X²)`, the element `φ X` has square zero. -/
lemma map_X_mul_self_of_ker_eq_span_X_sq : φ X * φ X = 0 := by
  rw [← map_mul, ← pow_two]
  exact RingHom.mem_ker.1 (hker.ge (Ideal.mem_span_singleton_self _))

include hφ in
/-- For a surjection `φ : k[X] → R` of `k`-algebras, `R` is generated by `φ X`. -/
lemma adjoin_map_X_eq_top : Algebra.adjoin k {φ X} = ⊤ := by
  rw [← Set.image_singleton, ← AlgHom.map_adjoin, adjoin_X, Algebra.map_top]
  exact (AlgHom.range_eq_top φ).2 hφ

include hφ hker in
/-- For `R = k[t] / (t²)`, the ring `R ⊗[k] R` is free over `R`, acting on the first factor, with
basis `1` and `1 ⊗ t`. -/
lemma exists_basis_tensor_of_ker_eq_span_X_sq :
    ∃ b : Module.Basis (Fin 2) R (R ⊗[k] R), b 0 = 1 ∧ b 1 = 1 ⊗ₜ[k] φ X := by
  let E := quotientXSqEquiv hφ hker
  obtain ⟨b, hb₀, hb₁⟩ := exists_basis_quotientXSq k
  let b' := b.map E.toLinearEquiv
  exact ⟨b'.baseChange R, (b'.baseChange_apply R 0).trans (congrArg (1 ⊗ₜ[k] ·)
      ((b.map_apply _ 0).trans ((congrArg E hb₀).trans (map_one E)))),
    (b'.baseChange_apply R 1).trans (congrArg (1 ⊗ₜ[k] ·)
      ((b.map_apply _ 1).trans (congrArg E hb₁)))⟩

include hφ hker in
/-- For `R = k[t] / (t²)`, the ring `R ⊗[k] R` is local. -/
lemma isLocalRing_tensor_of_ker_eq_span_X_sq : IsLocalRing (R ⊗[k] R) :=
  (Algebra.TensorProduct.congr (quotientXSqEquiv hφ hker)
    (quotientXSqEquiv hφ hker)).toRingEquiv.isLocalRing

/-- The map `k[t] ⊗ k[t] → R ⊗ R` sends `t ⊗ 1 - 1 ⊗ t` to `φ(t) ⊗ 1 - 1 ⊗ φ(t)`. -/
private theorem extensionTensorMap_X_tmul_one_sub : extensionTensorMap (.ofSurjective φ hφ)
    ((X : k[X]) ⊗ₜ[k] (1 : k[X]) - (1 : k[X]) ⊗ₜ[k] (X : k[X])) =
    φ X ⊗ₜ[k] 1 - 1 ⊗ₜ[k] φ X :=
  (map_sub _ _ _).trans (congrArg₂ (· - ·)
    ((extensionTensorMap_tmul _ _ _).trans (congrArg (φ X ⊗ₜ[k] ·) (map_one φ)))
    ((extensionTensorMap_tmul _ _ _).trans (congrArg (· ⊗ₜ[k] φ X) (map_one φ))))

include hker in
/-- **Remark 4.3** (`rmk:bar_notation`), the example.  Let `k` be a field, `A = k[t]` and
`R = k[t] / (t²)`, given by a surjection `φ : A → R` with kernel `(t²)`; let `S = R ⊗[k] R`,
`x = t ⊗ 1` and `y = 1 ⊗ t`.  Then `A ⊗[k] A` is the polynomial ring in `x` and `y`; the element
`x - y` of it is a nonzerodivisor and generates the kernel of the multiplication `A ⊗[k] A → A`;
$\mathcal T_{R/A}$ is the complex `S → S` in degrees `-1` and `0` given by the multiplication by
`x - y`; the `R`-module $I / I^2$ is isomorphic to `R`; the annihilators of `x - y` and of `x + y`
in `S` are generated by `x + y` and by `x - y`; the ring `S` is local; and the complex
`… → S → S → S` with the multiplications by `x - y` and `x + y` in turn is a resolution of `R`,
augmented by the multiplication `S → R`, whose differentials have image in $\mathfrak m S$.

Source statement: "Indeed, take $A=k[t]$ and $R=k[t]/(t^2)$.  Identify $A\otimes_k A$ with $k[x,y]$
where $x=t\otimes1$ and $y=1\otimes t$. […] Using the free $A\otimes_k A$-module resolution
$0\to k[x,y]\xrightarrow{x-y}k[x,y]\to A\to0$ of the diagonal $A$-bimodule $A$, we obtain
$\mathcal{T}_{R/A}\cong(S\xrightarrow{x-y}S)$ in $D(S)$ where the terms are in degrees minus one and
zero. […] Since $I/I^2\cong R$, […] However, the annihilator of $x-y$ in $S$ is $(x+y)$, and the
annihilator of $x+y$ in $S$ is $(x-y)$.  Hence, the complex
$\cdots\to S\xrightarrow{x-y}S\xrightarrow{x+y}S\xrightarrow{x-y}S\to R\to0$ is a minimal free
resolution of $R$ over the local ring $S$."

The exactness of $0\to k[x,y]\to k[x,y]\to A\to0$ is stated by its two halves, since the
multiplication `A ⊗[k] A → A` is surjective. -/
@[paper Lan26l "rmk:bar_notation" "(example, the minimal resolution)"]
theorem exists_minimalResolution_of_ker_eq_span_X_sq :
    (∃ e : MvPolynomial (Fin 2) k ≃ₐ[k] k[X] ⊗[k] k[X],
      e (MvPolynomial.X 0) = X ⊗ₜ[k] 1 ∧ e (MvPolynomial.X 1) = 1 ⊗ₜ[k] X) ∧
    (X : k[X]) ⊗ₜ[k] (1 : k[X]) - (1 : k[X]) ⊗ₜ[k] (X : k[X]) ∈ nonZeroDivisors (k[X] ⊗[k] k[X]) ∧
    RingHom.ker (Algebra.TensorProduct.lmul' k (S := k[X])) =
      Ideal.span {(X : k[X]) ⊗ₜ[k] (1 : k[X]) - (1 : k[X]) ⊗ₜ[k] (X : k[X])} ∧
    Nonempty (diagonalBaseChange (Algebra.Extension.ofSurjective φ hφ) ≅
      Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
        (ModuleCat.ofHom (LinearMap.mulLeft (R ⊗[k] R) (φ X ⊗ₜ[k] 1 - 1 ⊗ₜ[k] φ X)))
          (by simp))) ∧
    Nonempty ((Algebra.Extension.ofSurjective φ hφ).Cotangent ≃ₗ[R] R) ∧
    (∀ z : R ⊗[k] R, (φ X ⊗ₜ[k] 1 - 1 ⊗ₜ[k] φ X) * z = 0 ↔
      z ∈ Ideal.span {φ X ⊗ₜ[k] 1 + 1 ⊗ₜ[k] φ X}) ∧
    (∀ z : R ⊗[k] R, (φ X ⊗ₜ[k] 1 + 1 ⊗ₜ[k] φ X) * z = 0 ↔
      z ∈ Ideal.span {φ X ⊗ₜ[k] 1 - 1 ⊗ₜ[k] φ X}) ∧
    ∃ (_ : IsLocalRing (R ⊗[k] R)) (F : ChainComplex (ModuleCat.{u} (R ⊗[k] R)) ℕ)
      (e : ∀ n, F.X n ≃ₗ[R ⊗[k] R] R ⊗[k] R)
      (π : F ⟶ (ChainComplex.single₀ _).obj (diagonalModule k R)),
      (∀ (n : ℕ) (z : F.X (n + 1)), e n (F.d (n + 1) n z) =
        (if Even n then φ X ⊗ₜ[k] 1 - 1 ⊗ₜ[k] φ X else φ X ⊗ₜ[k] 1 + 1 ⊗ₜ[k] φ X) * e (n + 1) z) ∧
      (∀ z : R ⊗[k] R, (show R from π.f 0 ((e 0).symm z)) = Algebra.TensorProduct.lmul' k z) ∧
      QuasiIso π ∧
      ∀ n, LinearMap.range (F.d (n + 1) n).hom ≤
        IsLocalRing.maximalIdeal (R ⊗[k] R) • (⊤ : Submodule (R ⊗[k] R) (F.X n)) := by
  have hr := map_X_mul_self_of_ker_eq_span_X_sq hker
  obtain ⟨B, h₀, h₁⟩ := exists_basis_tensor_of_ker_eq_span_X_sq hφ hker
  have hx : (φ X ⊗ₜ[k] (1 : R)) * (φ X ⊗ₜ[k] 1) = 0 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, hr, TensorProduct.zero_tmul]
  have hy : ((1 : R) ⊗ₜ[k] φ X) * (1 ⊗ₜ[k] φ X) = 0 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, hr, TensorProduct.tmul_zero]
  have ha := B.sub_mul_eq_zero_iff h₀ h₁ hy hr
  have hb := B.add_mul_eq_zero_iff h₀ h₁ hy hr
  have hab : (φ X ⊗ₜ[k] 1 - 1 ⊗ₜ[k] φ X : R ⊗[k] R) * (φ X ⊗ₜ[k] 1 + 1 ⊗ₜ[k] φ X) = 0 := by
    linear_combination hx - hy
  have hnx : IsNilpotent (φ X ⊗ₜ[k] (1 : R)) := ⟨2, (pow_two _).trans hx⟩
  have hny : IsNilpotent ((1 : R) ⊗ₜ[k] φ X) := ⟨2, (pow_two _).trans hy⟩
  have hL := isLocalRing_tensor_of_ker_eq_span_X_sq hφ hker
  have hX : (X : k[X]) ^ 2 ∈ k[X]⁰ := mem_nonZeroDivisors_of_ne_zero (pow_ne_zero 2 X_ne_zero)
  have hT := Nonempty.intro (diagonalBaseChangeIsoDouble (.ofSurjective φ hφ)
    (X_tmul_one_sub_one_tmul_X_mem_nonZeroDivisors k)
    (Algebra.TensorProduct.ker_lmul'_eq_span_singleton_of_adjoin_eq_top adjoin_X)
    (extensionTensorMap_X_tmul_one_sub hφ))
  simp only [mulDouble, ModuleCat.mulLeftHom_eq] at hT
  exact ⟨exists_algEquiv_tensor_polynomial k, X_tmul_one_sub_one_tmul_X_mem_nonZeroDivisors k,
    Algebra.TensorProduct.ker_lmul'_eq_span_singleton_of_adjoin_eq_top adjoin_X,
    hT, ⟨(Algebra.Extension.equivCotangent (P := .ofSurjective φ hφ) (f := (X : k[X]) ^ 2)
      hX hker).symm⟩,
    ha, hb, hL, exists_minimalResolution_diagonalModule hab (fun z ↦ (ha z).1) (fun z ↦ (hb z).1)
      ((Commute.all _ _).isNilpotent_sub hnx hny).not_isUnit
      ((Commute.all _ _).isNilpotent_add hnx hny).not_isUnit
      (Algebra.TensorProduct.ker_lmul'_eq_span_singleton_of_adjoin_eq_top
        (adjoin_map_X_eq_top hφ))⟩

end Example

end DCAG.CompleteIntersection
