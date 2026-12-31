/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/DivisorDegreeSum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; names, texts,
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.Divisors.EffectiveCartier
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Preliminaries.CommutativeAlgebra.Artinian.Basic
import Preliminaries.CommutativeAlgebra.Spectrum.FreeLocus
import SchemeTheory.Divisors.CartierAffineLocal.Basic
import SchemeTheory.Divisors.FittingIdeals.Basic
import SchemeTheory.Divisors.RegularImmersion.FibrePrincipalDictionary
import SchemeTheory.Divisors.StalkIdeal
import SchemeTheory.MorphismsOfSchemes.FibreDimension.FibreDegreeFinrank

/-!
# The degree of a finite closed subscheme over a field

Let $X$ be a scheme over a field $k$. For a closed subscheme $D$ of $X$ that is finite over $k$,
$$\dim_k \Gamma(D, \mathcal O_D) = \sum_{x \in X} \dim_k \mathcal O_{X,x}/\mathcal I_{D,x}.$$
Hence the degree of a sum of two effective Cartier divisors that is finite over $k$ is the sum of
their degrees.

## Main results

* `AlgebraicGeometry.finrank_globalSections_eq_finsum_finrank_stalk`: the functions on a scheme
  finite over a field are the product of the local rings, on dimensions.
* `AlgebraicGeometry.finrank_globalSections_mul_subscheme`: the degree of `D + D'` is the sum of
  the degrees of `D` and `D'`.

## References

* [Stacks Project, Tag 0B9E](https://stacks.math.columbia.edu/tag/0B9E)
-/

@[expose] public section

open CategoryTheory Pointwise
open DCAG.Divisors (exists_affineOpens_mem)

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The ring of functions on a scheme over `k` as an algebra over `k`. -/
private noncomputable abbrev globalSectionsAlgebra (f : X ⟶ Spec (.of k)) : Algebra k Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra

/-- The local ring at a point of a scheme over `k` as an algebra over `k`. -/
private noncomputable abbrev stalkAlgebra (f : X ⟶ Spec (.of k)) (x : X) :
    Algebra k (X.presheaf.stalk x) :=
  ((X.presheaf.germ ⊤ x trivial).hom.comp
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom).toAlgebra

/-! ### Schemes finite over a field -/

/-- The dimension of a finite algebra `A` over a field is the sum of the dimensions of its
localizations at the maximal ideals. -/
private theorem finrank_eq_finsum_localization (A : Type u) [CommRing A] [Algebra k A]
    [Module.Finite k A] (R : MaximalSpectrum A → Type u) [∀ m, CommRing (R m)]
    [∀ m, Algebra A (R m)] [∀ m, Algebra k (R m)] [∀ m, IsScalarTower k A (R m)]
    [∀ m, IsLocalization.AtPrime (R m) m.asIdeal] :
    Module.finrank k A = ∑ᶠ m, Module.finrank k (R m) := by
  have : IsArtinianRing A := .of_finite k A
  let : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  have hR (m) : Module.Finite k (R m) :=
    .of_surjective ((Algebra.linearMap A (R m)).restrictScalars k)
      (IsArtinianRing.localization_surjective m.asIdeal.primeCompl (R m))
  let e : A ≃ₐ[A] (∀ m, R m) :=
    .ofBijective (Algebra.ofId A (∀ m, R m)) (MaximalSpectrum.algebraMap_pi_bijective A R)
  rw [finsum_eq_sum_of_fintype, ← Module.finrank_pi_fintype k]
  exact (e.toLinearEquiv.restrictScalars k).finrank_eq

variable (g : X ⟶ Spec (.of k)) [IsFinite g]

/-- The ring of functions on a scheme finite over a field is a finite algebra. -/
private theorem finite_globalSections_of_isFinite :
    letI := globalSectionsAlgebra g
    Module.Finite k Γ(X, ⊤) :=
  module_finite_globalSections_of_isFinite g

/-- The local rings of a scheme finite over `k` are localizations of its ring of functions, as
algebras over `k`. -/
private theorem isLocalization_stalk_globalSections (m : PrimeSpectrum Γ(X, ⊤)) [IsAffine X] :
    letI := (X.presheaf.germ ⊤ ((isAffineOpen_top X).fromSpec m) trivial).hom.toAlgebra
    IsLocalization.AtPrime (X.presheaf.stalk ((isAffineOpen_top X).fromSpec m)) m.asIdeal :=
  (isAffineOpen_top X).isLocalization_stalk' m trivial

/-- **The dimension of the ring of functions on a scheme finite over a field** is the sum of the
dimensions of its local rings. -/
theorem finrank_globalSections_eq_finsum_finrank_stalk :
    letI : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
    Module.finrank k Γ(X, ⊤) = ∑ᶠ x : X,
      letI : Algebra k (X.presheaf.stalk x) := ((X.presheaf.germ ⊤ x trivial).hom.comp
        ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom).toAlgebra
      Module.finrank k (X.presheaf.stalk x) := by
  let := globalSectionsAlgebra g
  have : IsAffine X := isAffine_of_isAffineHom g
  have : Module.Finite k Γ(X, ⊤) := finite_globalSections_of_isFinite g
  have : IsArtinianRing Γ(X, ⊤) := .of_finite k _
  have hb : Function.Bijective (isAffineOpen_top X).fromSpec := by
    rw [IsAffineOpen.fromSpec_top]
    exact (Scheme.homeoOfIso X.isoSpec.symm).bijective
  let e : MaximalSpectrum Γ(X, ⊤) ≃ X := .ofBijective
    (fun m ↦ (isAffineOpen_top X).fromSpec m.toPrimeSpectrum)
    (hb.comp IsArtinianRing.primeSpectrumEquivMaximalSpectrum.symm.bijective)
  rw [← finsum_comp_equiv e]
  let hA (m : MaximalSpectrum Γ(X, ⊤)) : Algebra Γ(X, ⊤) (X.presheaf.stalk (e m)) :=
    (X.presheaf.germ ⊤ (e m) trivial).hom.toAlgebra
  let hk (m : MaximalSpectrum Γ(X, ⊤)) := stalkAlgebra g (e m)
  have ht (m) : IsScalarTower k Γ(X, ⊤) (X.presheaf.stalk (e m)) := .of_algebraMap_eq' rfl
  have hl (m : MaximalSpectrum Γ(X, ⊤)) :
      IsLocalization.AtPrime (X.presheaf.stalk (e m)) m.asIdeal :=
    isLocalization_stalk_globalSections m.toPrimeSpectrum
  exact finrank_eq_finsum_localization _ fun m ↦ X.presheaf.stalk (e m)

/-- A scheme finite over a field has finitely many points. -/
private theorem finite_of_isFinite {X : Scheme.{u}} (g : X ⟶ Spec (.of k)) [IsFinite g] :
    Finite X :=
  Set.finite_univ_iff.1 <| (g.finite_preimage_singleton (IsLocalRing.closedPoint k)).subset
    fun _ _ ↦ Subsingleton.elim _ _

/-- The local rings of a scheme finite over a field are finite-dimensional. -/
private theorem finite_stalk_of_isFinite (x : X) :
    letI := stalkAlgebra g x
    Module.Finite k (X.presheaf.stalk x) := by
  let := globalSectionsAlgebra g
  let := stalkAlgebra g x
  have : IsAffine X := isAffine_of_isAffineHom g
  have : Module.Finite k Γ(X, ⊤) := finite_globalSections_of_isFinite g
  have : IsArtinianRing Γ(X, ⊤) := .of_finite k _
  let := X.presheaf.algebra_section_stalk (⟨x, trivial⟩ : (⊤ : X.Opens))
  have : IsScalarTower k Γ(X, ⊤) (X.presheaf.stalk x) := .of_algebraMap_eq' rfl
  have := (isAffineOpen_top X).isLocalization_stalk ⟨x, trivial⟩
  exact .of_surjective ((Algebra.linearMap Γ(X, ⊤) (X.presheaf.stalk x)).restrictScalars k)
    (IsArtinianRing.localization_surjective
      ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal.primeCompl _)

/-! ### Closed subschemes finite over a field -/

variable (f : X ⟶ Spec (.of k)) (I J : X.IdealSheafData)

/-- The dimension of `𝒪_{X,x}/I_x`. -/
private noncomputable def stalkDegree (x : X) : ℕ :=
  letI := stalkAlgebra f x
  Module.finrank k (X.presheaf.stalk x ⧸ IdealSheafData.stalk I x)

/-- The local ring of a closed subscheme at a point `z` is `𝒪_{X,z}/I_z`, over `k`. -/
private theorem nonempty_quotient_stalk_algEquiv (z : I.subscheme) :
    letI := stalkAlgebra f (I.subschemeι z)
    letI := stalkAlgebra (I.subschemeι ≫ f) z
    Nonempty ((X.presheaf.stalk (I.subschemeι z) ⧸ IdealSheafData.stalk I (I.subschemeι z)) ≃ₐ[k]
      I.subscheme.presheaf.stalk z) := by
  let := stalkAlgebra f (I.subschemeι z)
  let := stalkAlgebra (I.subschemeι ≫ f) z
  let φ : X.presheaf.stalk (I.subschemeι z) →ₐ[k] I.subscheme.presheaf.stalk z :=
    { __ := (I.subschemeι.stalkMap z).hom
      commutes' a := I.subschemeι.germ_stalkMap_apply ⊤ z trivial _ }
  obtain ⟨U, hxU⟩ := exists_affineOpens_mem (I.subschemeι z)
  have hker : IdealSheafData.stalk I (I.subschemeι z) = RingHom.ker φ := by
    rw [IdealSheafData.stalk_eq_map_germ I _ U hxU]
    exact (DCAG.AlgebraicGeometry.stalkIdeal_eq_map_germ I _ z.2 U.2 hxU).symm
  exact ⟨(Ideal.quotientEquivAlgOfEq k hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective (I.subschemeι.stalkMap_surjective z))⟩

/-- Away from the closed subscheme the ideal is the whole local ring. -/
private theorem stalk_eq_top_of_notMem_range {x : X} (hx : x ∉ Set.range I.subschemeι) :
    IdealSheafData.stalk I x = ⊤ := by
  obtain ⟨U, hxU⟩ := exists_affineOpens_mem x
  rw [I.range_subschemeι, SetLike.mem_coe, I.mem_support_iff_of_mem hxU] at hx
  simp only [Scheme.mem_zeroLocus_iff, SetLike.mem_coe, not_forall, not_not] at hx
  obtain ⟨a, ha, hxa⟩ := hx
  rw [IdealSheafData.stalk_eq_map_germ I x U hxU]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha) ((X.mem_basicOpen a x hxU).mp hxa)

/-- The numbers `dim 𝒪_{X,x}/I_x` vanish away from the closed subscheme. -/
private theorem support_stalkDegree_subset :
    (stalkDegree f I).support ⊆ Set.range I.subschemeι := by
  intro x hx
  by_contra hn
  let := stalkAlgebra f x
  have : Subsingleton (X.presheaf.stalk x ⧸ IdealSheafData.stalk I x) :=
    Ideal.Quotient.subsingleton_iff.2 (stalk_eq_top_of_notMem_range I hn)
  exact hx Module.finrank_zero_of_subsingleton

/-- The dimension of the ring of functions on a closed subscheme finite over `k` is the sum of the
dimensions of `𝒪_{X,x}/I_x`. -/
private theorem finrank_globalSections_eq_finsum_stalkDegree [IsFinite (I.subschemeι ≫ f)] :
    letI := globalSectionsAlgebra (I.subschemeι ≫ f)
    Module.finrank k Γ(I.subscheme, ⊤) = ∑ᶠ x, stalkDegree f I x := by
  have h := finsum_mem_inter_support_eq' (stalkDegree f I) Set.univ (Set.range I.subschemeι)
    fun x hx ↦ iff_of_true trivial (support_stalkDegree_subset f I hx)
  rw [finrank_globalSections_eq_finsum_finrank_stalk, ← finsum_mem_univ (stalkDegree f I), h,
    finsum_mem_range I.subschemeι.injective]
  refine finsum_congr fun z ↦ ?_
  let := stalkAlgebra f (I.subschemeι z)
  let := stalkAlgebra (I.subschemeι ≫ f) z
  obtain ⟨e⟩ := nonempty_quotient_stalk_algEquiv f I z
  exact e.toLinearEquiv.finrank_eq.symm

/-- The numbers `dim 𝒪_{X,x}/I_x` vanish for almost all `x`. -/
private theorem hasFiniteSupport_stalkDegree [IsFinite (I.subschemeι ≫ f)] :
    (stalkDegree f I).HasFiniteSupport :=
  have := finite_of_isFinite (I.subschemeι ≫ f)
  (Set.finite_range I.subschemeι).subset (support_stalkDegree_subset f I)

/-- The rings `𝒪_{X,x}/I_x` of a closed subscheme finite over `k` are finite-dimensional. -/
private theorem finite_quotient_stalk [IsFinite (I.subschemeι ≫ f)] (x : X) :
    letI := stalkAlgebra f x
    Module.Finite k (X.presheaf.stalk x ⧸ IdealSheafData.stalk I x) := by
  let := stalkAlgebra f x
  by_cases hx : x ∈ Set.range I.subschemeι
  · obtain ⟨z, rfl⟩ := hx
    let := stalkAlgebra (I.subschemeι ≫ f) z
    have := finite_stalk_of_isFinite (I.subschemeι ≫ f) z
    obtain ⟨e⟩ := nonempty_quotient_stalk_algEquiv f I z
    exact .equiv e.toLinearEquiv.symm
  · rw [stalk_eq_top_of_notMem_range I hx]
    infer_instance

/-! ### The sum of two divisors -/

/-- If `b` is a nonzerodivisor, then `dim A/(ab) = dim A/(a) + dim A/(b)`, by the exact sequence
`0 → A/(a) → A/(ab) → A/(b) → 0`. -/
private theorem finrank_quotient_span_singleton_mul {A : Type u} [CommRing A] [Algebra k A]
    (a b : A) (hb : IsRegular b) [hfin : Module.Finite k (A ⧸ Ideal.span {a * b})] :
    Module.finrank k (A ⧸ Ideal.span {a * b}) =
      Module.finrank k (A ⧸ Ideal.span {a}) + Module.finrank k (A ⧸ Ideal.span {b}) := by
  have h : Ideal.span {a * b} = b • Ideal.span {a} := by
    rw [← Submodule.ideal_span_singleton_smul b (Ideal.span {a}), Ideal.smul_eq_mul,
      Ideal.span_singleton_mul_span_singleton, mul_comm]
  rw [h] at hfin ⊢
  let i := (Ideal.mulQuot b (Ideal.span {a})).restrictScalars k
  let p := (Ideal.quotOfMul b (Ideal.span {a})).restrictScalars k
  have hi : Function.Injective i :=
    Ideal.mulQuot_injective _ (isRegular_iff_mem_nonZeroDivisors.1 hb)
  have hp : Function.Surjective p := Ideal.quotOfMul_surjective _
  have : Module.Finite k (A ⧸ Ideal.span {a}) := .of_injective i hi
  have : Module.Finite k (A ⧸ Ideal.span {b}) := .of_surjective p hp
  exact Module.finrank_eq_add_of_exact i p hi (Ideal.exact_mulQuot_quotOfMul _) hp

/-- The ideal of an effective Cartier divisor in a local ring is generated by a nonzerodivisor. -/
private theorem exists_isRegular_stalk_eq_span (hI : DCAG.Divisors.IsEffectiveCartierDivisor I)
    (x : X) : ∃ a, IsRegular a ∧ IdealSheafData.stalk I x = Ideal.span {a} := by
  obtain ⟨U, hxU, a, ha, h⟩ := DCAG.CartierAffineLocal.exists_affineOpen_isRegular I hI x
  refine ⟨X.presheaf.germ U x hxU a, DCAG.Divisors.isRegular_of_isSMulRegular
    (isSMulRegular_germ_of_isAffineOpen X U.2 ha.isSMulRegular ⟨x, hxU⟩), ?_⟩
  rw [IdealSheafData.stalk_eq_map_germ I x U hxU, h, Ideal.map_span, Set.image_singleton]

/-- The dimension of `𝒪_{X,x}/I_x` is additive in the effective Cartier divisor. -/
private theorem stalkDegree_mul (hI : DCAG.Divisors.IsEffectiveCartierDivisor I)
    (hJ : DCAG.Divisors.IsEffectiveCartierDivisor J) [IsFinite ((I * J).subschemeι ≫ f)] (x : X) :
    stalkDegree f (I * J) x = stalkDegree f I x + stalkDegree f J x := by
  obtain ⟨a, -, ha⟩ := exists_isRegular_stalk_eq_span I hI x
  obtain ⟨b, hb, hb'⟩ := exists_isRegular_stalk_eq_span J hJ x
  let := stalkAlgebra f x
  have hab : IdealSheafData.stalk (I * J) x = Ideal.span {a * b} := by
    obtain ⟨U, hxU⟩ := exists_affineOpens_mem x
    rw [← Ideal.span_singleton_mul_span_singleton, ← ha, ← hb',
      IdealSheafData.stalk_eq_map_germ _ x U hxU, IdealSheafData.stalk_eq_map_germ _ x U hxU,
      IdealSheafData.stalk_eq_map_germ _ x U hxU, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply,
      Ideal.map_mul]
  have := finite_quotient_stalk f (I * J) x
  simp only [stalkDegree]
  rw [hab] at this ⊢
  rw [ha, hb']
  exact finrank_quotient_span_singleton_mul a b hb

/-- **The degree of a sum of divisors over a field.** Let `I` and `J` be the ideals of two
effective Cartier divisors `D` and `D'` on a scheme over a field `k`, such that `D`, `D'` and their
sum are finite over `k`. Then
`dim_k Γ(D + D', 𝒪) = dim_k Γ(D, 𝒪) + dim_k Γ(D', 𝒪)`. -/
theorem finrank_globalSections_mul_subscheme (hI : DCAG.Divisors.IsEffectiveCartierDivisor I)
    (hJ : DCAG.Divisors.IsEffectiveCartierDivisor J) [IsFinite (I.subschemeι ≫ f)]
    [IsFinite (J.subschemeι ≫ f)] [IsFinite ((I * J).subschemeι ≫ f)] :
    letI : Algebra k Γ(I.subscheme, ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (I.subschemeι ≫ f).appTop).hom.toAlgebra
    letI : Algebra k Γ(J.subscheme, ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (J.subschemeι ≫ f).appTop).hom.toAlgebra
    letI : Algebra k Γ((I * J).subscheme, ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ ((I * J).subschemeι ≫ f).appTop).hom.toAlgebra
    Module.finrank k Γ((I * J).subscheme, ⊤) =
      Module.finrank k Γ(I.subscheme, ⊤) + Module.finrank k Γ(J.subscheme, ⊤) := by
  simp only [finrank_globalSections_eq_finsum_stalkDegree, stalkDegree_mul f I J hI hJ]
  exact finsum_add_distrib (hasFiniteSupport_stalkDegree f I) (hasFiniteSupport_stalkDegree f J)

end AlgebraicGeometry

end
