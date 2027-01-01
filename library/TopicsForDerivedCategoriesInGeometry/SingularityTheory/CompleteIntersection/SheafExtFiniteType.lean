/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedSupport
public import SchemeTheory.CohomologyOfSchemes.Coherent.ArtinRees
public import SchemeTheory.MorphismsOfSchemes.LocalCompleteIntersection
public import SchemeTheory.PropertiesOfSchemes.NoetherianClosedPoints
public import SchemeTheory.Schemes.Modules.GradedFiniteTypeScheme
public import SchemeTheory.Varieties.Cohomology.ZeroDimensionalSupport.Vanishing
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DerivedSheafHomSupport
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.FiniteGeneration
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SheafExtGradedModule

/-!
# Finite generation of the sheaves Ext over $\operatorname{Sym}(\mathcal{V})$

Let $X$ be separated and of finite type over a field $k$ and $E, F \in D^b_{\mathrm{coh}}(X)$.  If
the local ring of $X$ at every closed point of $\operatorname{Supp}(E)$ is a complete intersection,
then the graded module $\bigoplus_q \mathcal{E}xt^q(E, F)$ over
$\operatorname{Sym}_{\mathcal{O}_X}(\mathcal{V})$, with $\mathcal{V}$ in degree two, is locally
finitely generated.

## Main results

* `DCAG.CompleteIntersection.exists_finite_mvPolynomial_sheafExt`: over an affine open
  subset $\operatorname{Spec}(R)$ with $R$ the quotient of a regular $k$-algebra by a regular
  sequence, the sections of $\bigoplus_q \mathcal{E}xt^q(E, F)$ are finite over a polynomial ring
  whose variables act by sections of $\mathcal{V}$.
* `DCAG.CompleteIntersection.isFiniteType_sheafExtGradedModule`: the graded module of the sheaves
  `𝓔xt^q(E, F)` is locally finitely generated over the symmetric algebra, for `X` a local complete
  intersection at the support of `E` ([Lan26l, Proposition 5.3]).

## Implementation notes

Locally finitely generated graded modules are AxiomMath's
`SheafOfModules.GradedModule.IsFiniteType`; see
`SheafOfModules.GradedModule.isFiniteType_iff_forall_exists_isAffineOpen_generates`.

## References

* [Lan26l], Proposition 5.3 (`prop:coherent_over_sym`)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry DirectSum
open ModuleCat.Algebra TopologicalSpace SheafOfModules.GradedModule

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace DCAG.CompleteIntersection

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [IsSeparated f]
  (E F : DerivedCategory X.Modules)
  (hE : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) E)
  (hF : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) F)

section Chart

variable {R : Type u} [CommRing R] [Algebra k R] (j : Spec (.of R) ⟶ X) [IsOpenImmersion j]
  (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R)))

/-- The endomorphism of $\bigoplus_n \operatorname{Hom}(M, N[n])$ given by a class $\xi$ is the
operator of $\xi$ for the bilinear maps `diagonalExtSMul M N n`. -/
theorem diagonalExtEnd_eq_operatorEnd (M N : DerivedCategory (ModuleCat.{u} R))
    (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2) :
    diagonalExtEnd M N ξ = SymmetricAlgebra.operatorEnd (diagonalExtSMul M N) ξ :=
  (diagonalExtEnd_apply M N ξ).trans
    (SymmetricAlgebra.operatorEnd_apply (d := 2) (diagonalExtSMul M N) ξ).symm

/-- The module structure on $\bigoplus_n \operatorname{Hom}(M, N[n])$ over $R[t_i]$ given by
classes $\chi_i$ is the one whose variables act by the operators of the $\chi_i$. -/
theorem extModuleOfClasses_eq {ι : Type*}
    (χ : ι → Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2)
    (M N : DerivedCategory (ModuleCat.{u} R)) :
    extModuleOfClasses χ M N = MvPolynomial.moduleOfCommute
      (fun i ↦ SymmetricAlgebra.operatorEnd (diagonalExtSMul M N) (χ i))
      (fun i i' ↦ SymmetricAlgebra.commute_operatorEnd (diagonalExtSMul M N)
        (diagonalExtSMul_comm M N) (χ i) (χ i')) := by
  simp only [extModuleOfClasses, diagonalExtEnd_eq_operatorEnd]

/-- Let $U = \operatorname{Spec}(R)$ be open in $X$, with $R \cong B / (f_1, …, f_c)$ for a regular
$k$-algebra $B$ of finite type and a weakly regular sequence, and let $H \cong \Gamma(U,
\mathcal{V})$ and $W_n \cong \Gamma(U, \mathcal{E}xt^n(E, F))$ be isomorphisms of $R$-modules under
which bilinear maps $H \times W_n \to W_{n + 2}$ correspond to the action of $\mathcal{V}$.  There
are $v_1, …, v_c \in H$ such that $\bigoplus_n W_n$ is a finite module over the polynomial ring
$R[t_1, …, t_c]$ whose variables act by the $v_i$: by (2.3) and (5.1) this is [Lan26l, Theorem 4.7]
(`thm:finite_generation`), and $v_i$ corresponds to the class $\chi_i$. -/
theorem exists_finite_mvPolynomial_of_sheafExtChartSMul
    {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsRegularRing B] {fs : List B}
    (hfs : RingTheory.Sequence.IsWeaklyRegular B fs) (φ : B →ₐ[k] R) (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.ofList fs)
    {H : Type*} [AddCommGroup H] [Module R H] {W : ℤ → Type*} [∀ n, AddCommGroup (W n)]
    [∀ n, Module R (W n)] (b : ∀ n, H →ₗ[R] W n →ₗ[R] W (n + 2))
    (hb : ∀ n v w (x : W n), b (n + 2) v (b n w x) = b (n + 2) w (b n v x))
    (a : H ≃ₗ[R] (sectionsChart j).obj (hochschildSheaf f))
    (c : ∀ n, W n ≃ₗ[R] (sectionsChart j).obj (sheafExtModule E F n))
    (hc : ∀ n v x, c (n + 2) (b n v x) = sheafExtChartSMul f j hj E F hE hF n (a v) (c n x)) :
    ∃ v : Fin fs.length → H,
      letI := MvPolynomial.moduleOfCommute (fun i ↦ SymmetricAlgebra.operatorEnd b (v i))
        (fun i i' ↦ SymmetricAlgebra.commute_operatorEnd b hb (v i) (v i'))
      Module.Finite (MvPolynomial (Fin fs.length) R) (⨁ n, W n) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨χ, hχ⟩ := exists_finite_mvPolynomial_ext hfs φ hφ hker
  have h := hχ ((derivedSectionsChart j).obj E) ((derivedSectionsChart j).obj F)
    (derivedCategoryBBounded_finite_derivedGlobalSections_restrict E hE _ j)
    (derivedCategoryBBounded_finite_derivedGlobalSections_restrict F hF _ j)
  rw [extModuleOfClasses_eq] at h
  refine ⟨fun i ↦ a.symm ((sectionsHochschildSheafEquiv f j hj).symm (χ i)),
    SymmetricAlgebra.finite_mvPolynomial_operatorEnd_of_linearEquiv b hb
      (V := fun n ↦ ((derivedSectionsChart j).obj E ⟶ ((derivedSectionsChart j).obj F)⟦n⟧))
      (diagonalExtSMul (k := k) (R := R) ((derivedSectionsChart j).obj E)
        ((derivedSectionsChart j).obj F))
      (diagonalExtSMul_comm (k := k) (R := R) _ _) _ χ
      (fun n ↦ (c n).trans (globalSectionsDerivedSheafExtLinearEquiv E F hE hF (.of R) j n))
      (fun n i σ ↦ ?_)
      h⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hc, LinearEquiv.apply_symm_apply,
    equiv_sheafExtChartSMul, LinearEquiv.apply_symm_apply]

end Chart

/-- Let $U$ be an affine open subset of $X$ with $\Gamma(U, \mathcal{O}_X) \cong B / (f_1, …, f_c)$
for a regular $k$-algebra $B$ of finite type and a weakly regular sequence.  There are sections
$v_1, …, v_c$ of $\mathcal{V}$ over $U$ such that $\bigoplus_n \Gamma(U, \mathcal{E}xt^n(E, F))$ is
a finite module over the polynomial ring $\Gamma(U, \mathcal{O}_X)[t_1, …, t_c]$ whose variables act
by the $v_i$ ([Lan26l, Theorem 4.7], `thm:finite_generation`, by (2.3) and (5.1)). -/
theorem exists_finite_mvPolynomial_sheafExt {U : X.Opens} (hU : IsAffineOpen U)
    {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsRegularRing B] {fs : List B}
    (hfs : RingTheory.Sequence.IsWeaklyRegular B fs)
    (φ : letI := Scheme.sectionsAlgebra k f U; B →ₐ[k] Γ(X, U)) (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.ofList fs) :
    ∃ v : Fin fs.length → Γ(hochschildSheaf f, U),
      letI := MvPolynomial.moduleOfCommute
        (fun i ↦ SymmetricAlgebra.operatorEnd (sheafExtSMul f E F hE hF hU) (v i))
        (fun i j ↦ SymmetricAlgebra.commute_operatorEnd (sheafExtSMul f E F hE hF hU)
          (sheafExtSMul_comm f E F hE hF hU) (v i) (v j))
      Module.Finite (MvPolynomial (Fin fs.length) Γ(X, U)) (⨁ n, Γ(sheafExtModule E F n, U)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  let := Scheme.sectionsAlgebra k f U
  exact exists_finite_mvPolynomial_of_sheafExtChartSMul f E F hE hF (affineChart hU)
    (affineChart_comp f hU) hfs φ hφ hker (H := Γ(hochschildSheaf f, U))
    (W := fun n ↦ Γ(sheafExtModule E F n, U)) (sheafExtSMul f E F hE hF hU)
    (sheafExtSMul_comm f E F hE hF hU) (sectionsAffineEquiv hU (hochschildSheaf f))
    (fun n ↦ sectionsAffineEquiv hU (sheafExtModule E F n))
    fun n v x ↦ by rw [sectionsAffineEquiv_sheafExtSMul]

include hE hF in
/-- The sections of $\mathcal{E}xt^q(E, F)$ over an affine open subset form a finite module. -/
theorem finite_sections_sheafExtModule [IsLocallyNoetherian X] {U : X.Opens} (hU : IsAffineOpen U)
    (q : ℤ) : Module.Finite Γ(X, U) Γ(sheafExtModule E F q, U) :=
  have := isCoherent_derivedSheafExt E F hE hF q
  moduleFinite_sections (sheafExtModule E F q) ⟨U, hU⟩

/-- The piece of degree $q$ of `sheafExtGradedModule`, as a module on $X$, is
$\mathcal{E}xt^q(E, F)$. -/
@[simp]
theorem sheafExtGradedModule_pieceModules (q : ℤ) :
    (sheafExtGradedModule f E F hE hF).pieceModules q = sheafExtModule E F q :=
  (SheafOfModules.GradedModule.pieceModules_eq _ q).trans (sheafExtGradedModule_piece f E F hE hF q)

/-- The pieces of the graded module $\bigoplus_q \mathcal{E}xt^q(E, F)$ are quasi-coherent. -/
theorem isQuasicoherent_sheafExtGradedModule_piece (q : ℤ) :
    ((sheafExtGradedModule f E F hE hF).piece q).IsQuasicoherent := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := isCoherent_derivedSheafExt E F hE hF q
  rw [sheafExtGradedModule_piece]
  exact SheafOfModules.isQuasicoherent_of_isCoherent (sheafExtModule E F q)

include hE hF in
/-- The sheaves $\mathcal{E}xt^q(E, F)$ have no nonzero sections over an open subset disjoint from
$\operatorname{Supp}(E)$ ([Lan26l, §2.6]). -/
theorem subsingleton_sections_sheafExtModule [IsNoetherian X] {U : X.Opens}
    (hU : Disjoint (U : Set X) (Scheme.Modules.derivedSupp E)) (q : ℤ) :
    Subsingleton Γ(sheafExtModule E F q, U) :=
  subsingleton_of_forall_eq 0 (eq_zero_of_inter_supp_eq_empty _ U (Set.disjoint_iff_inter_eq_empty.1
    (hU.mono_right ((Scheme.Modules.supp_homologyFunctor_obj_subset_derivedSupp _ q).trans
      ((derivedSupp_derivedSheafHom_subset E F hE hF).trans Set.inter_subset_left)))))

/-- **Proposition 5.3** (`prop:coherent_over_sym`).  Let $f \colon X \to \operatorname{Spec}(k)$ be
separated and of finite type over a field $k$, and $E, F \in D^b_{\mathrm{coh}}(X)$.  Suppose that
$\mathcal{O}_{X,x}$ is a complete intersection for every closed point $x$ of
$\operatorname{Supp}(E)$.  Then the graded module $\bigoplus_q \mathcal{E}xt^q(E, F)$ over
$\operatorname{Sym}_{\mathcal{O}_X}(\mathcal{V})$, with $\mathcal{V}$ in degree two, is locally
finitely generated.  Every point has an affine open neighborhood on which finitely many homogeneous
sections generate it: one disjoint from $\operatorname{Supp}(E)$, where the module is zero, or one
of a closed point of $\operatorname{Supp}(E)$ in the closure of the point, by [Lan26l, Theorem 4.7]
(`thm:finite_generation`).

Source statement: Let $X$ be a proper $k$-scheme. Denote by $\mathcal V$ the coherent
$\mathcal{O}_X$-module of Lemma 5.2. Pick $E,F\in D^b_{\operatorname{coh}}(X)$. Suppose that
$\mathcal{O}_{X,x}$ is a complete intersection for every closed point $x$ of
$\operatorname{Supp}(E)$. Then
$\oplus_{q\in\mathbb{Z}}\operatorname{\mathcal{E}\!\mathit{xt}}^q(E,F)$ is locally finitely
generated over $\operatorname{Sym}_{\mathcal{O}_X}(\mathcal{V})$ where $\mathcal{V}$ is placed in
degree two.

The printed statement is the case of a proper scheme. -/
@[paper Lan26l "prop:coherent_over_sym"]
theorem isFiniteType_sheafExtGradedModule [QuasiCompact f]
    (h : haveI := LocallyOfFiniteType.isLocallyNoetherian f
      ∀ x ∈ Scheme.Modules.derivedSupp E, IsClosed {x} →
      LocalCompleteIntersection.IsCompleteIntersectionRing (X.presheaf.stalk x)) :
    (sheafExtGradedModule f E F hE hF).IsFiniteType := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have hS := Scheme.Modules.isClosed_derivedSupp hE
  refine (isFiniteType_iff_forall_exists_isAffineOpen_generates _).2 fun y ↦ ?_
  by_cases hy : y ∈ Scheme.Modules.derivedSupp E
  · obtain ⟨x, hx, hyx⟩ := exists_specializes_closedPoint X y
    obtain ⟨⟨U, hU⟩, hxU, B, _, _, _, _, φ, fs, hφ, hφ', hfs, hker⟩ :=
      Scheme.exists_affineOpen_regularPresentation k f x (h x (hyx.mem_closed hS hy) hx)
    let := Scheme.sectionsAlgebra k f U
    obtain ⟨v, hv⟩ := exists_finite_mvPolynomial_sheafExt f E F hE hF hU hfs.toIsWeaklyRegular
      { φ with commutes' := RingHom.congr_fun hφ } hφ' hker.symm
    refine ⟨U, hU, hyx.mem_open U.2 hxU, ?_⟩
    rw [sheafExtGradedModule_eq]
    exact Scheme.Modules.exists_generates_gradedModuleOfSectionOperators (hochschildSheaf f)
        (M := sheafExtModule E F) (sheafExtSMul f E F hE hF) (sheafExtSMul_comm f E F hE hF)
        (fun hU s ↦ sheafExtSMul_restrict f E F hE hF hU (hU.basicOpen s) (X.basicOpen_le s))
        (fun q ↦ sheafExtGradedModule_piece f E F hE hF q ▸
          isQuasicoherent_sheafExtGradedModule_piece f E F hE hF q) hU
        (finite_sections_sheafExtModule E F hE hF hU) v hv
  · obtain ⟨V, hV, hyV, hVS⟩ := Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens
      (U := ⟨_, hS.isOpen_compl⟩) hy
    refine ⟨V, hV, hyV, 0, Fin.elim0, fun i ↦ i.elim0, generates_of_combinationHom_surjective
      (isQuasicoherent_sheafExtGradedModule_piece f E F hE hF) hV
      (fun q ↦ (sheafExtGradedModule_pieceModules f E F hE hF q).symm ▸
        finite_sections_sheafExtModule E F hE hF hV q) fun q ↦ ?_⟩
    have := subsingleton_sections_sheafExtModule E F hE hF
      (Set.disjoint_left.2 fun _ hx ↦ hVS hx) q
    rw [← sheafExtGradedModule_pieceModules f E F hE hF] at this
    exact fun z ↦ ⟨0, Subsingleton.elim _ _⟩

end DCAG.CompleteIntersection
