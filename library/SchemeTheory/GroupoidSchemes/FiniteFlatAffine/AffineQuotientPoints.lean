/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FiniteFlatAffine/AffineQuotientPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.NilpotentKernel
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.PolynomialDescent

/-!
# Points of the affine quotient of a finite locally free groupoid

Let `G` be a groupoid scheme with affine object and arrow schemes whose source and target maps
are finite locally free. The spectrum of its ring of invariant functions is then the quotient
of the object scheme by the groupoid, both on underlying topological points and on points
valued in an algebraically closed field.

## Main results

* `AlgebraicGeometry.GroupoidScheme.surjective_objectsToInvariantSpectrum`: the canonical morphism
  to the spectrum of the invariant functions is surjective.
* `AlgebraicGeometry.GroupoidScheme.base_objectsToInvariantSpectrum_eq_iff`: two points have the
  same image exactly when an arrow joins them.
* `AlgebraicGeometry.GroupoidScheme.comp_objectsToInvariantSpectrum_eq_iff`: the same for points
  valued in an algebraically closed field.

## References

* [Stacks Project, Tag 03BL](https://stacks.math.columbia.edu/tag/03BL)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory DCAG.Groupoids DCAG.Morphisms
open scoped TensorProduct

noncomputable section

universe u

/-! ### Points of integral and of finite projective algebras -/

namespace RingHom

/-- Let `f : C → A` be an integral ring map and `q` a prime of `A`. A homomorphism from `C` to an
algebraically closed field with kernel `f⁻¹(q)` extends to a homomorphism from `A` with
kernel `q`. -/
private theorem IsIntegral.exists_comp_eq_and_ker_eq {C A k : Type u} [CommRing C] [CommRing A]
    [Field k] [IsAlgClosed k] {f : C →+* A} (hf : f.IsIntegral) (c : C →+* k) (q : Ideal A)
    [q.IsPrime] (hq : ker c = q.comap f) : ∃ h : A →+* k, h.comp f = c ∧ ker h = q := by
  let : Algebra C A := f.toAlgebra
  have : Algebra.IsIntegral C A := ⟨hf⟩
  have : (ker c).IsPrime := ker_isPrime c
  have : q.LiesOver (ker c) := ⟨hq⟩
  let : Algebra (Localization.AtPrime (ker c)) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver (ker c) q
  let cbar : (ker c).ResidueField →+* k := Ideal.ResidueField.lift (ker c) c le_rfl fun x hx ↦
    isUnit_iff_ne_zero.mpr hx
  let : Algebra (ker c).ResidueField k := cbar.toAlgebra
  let α : q.ResidueField →ₐ[(ker c).ResidueField] k := IsAlgClosed.lift
  refine ⟨α.toRingHom.comp (algebraMap A q.ResidueField), RingHom.ext fun x ↦ ?_, ?_⟩
  · have h := α.commutes (algebraMap C (ker c).ResidueField x)
    rw [← IsScalarTower.algebraMap_apply C (ker c).ResidueField q.ResidueField,
      IsScalarTower.algebraMap_apply C A q.ResidueField] at h
    exact h.trans (Ideal.ResidueField.lift_algebraMap _ _ _ _ x)
  · ext x
    exact (map_eq_zero_iff α α.injective).trans Ideal.algebraMap_residueField_eq_zero

/-- Two retractions `A → k` of a ring map from a field agree if the kernel of the one lies in that
of the other. -/
private theorem eq_of_ker_le_of_comp_eq_id {A k : Type u} [CommRing A] [Field k]
    (i : k →+* A) (f g : A →+* k) (hf : f.comp i = RingHom.id k) (hg : g.comp i = RingHom.id k)
    (h : ker f ≤ ker g) : f = g := by
  refine RingHom.ext fun x ↦ ?_
  have hf' : f (i (f x)) = f x := RingHom.congr_fun hf _
  have hg' : g (i (f x)) = f x := RingHom.congr_fun hg _
  have hx : x - i (f x) ∈ ker g := h (by rw [mem_ker, map_sub, hf', sub_self])
  rw [mem_ker, map_sub, hg'] at hx
  exact (sub_eq_zero.mp hx).symm

end RingHom

namespace AlgebraicGeometry

/-- An element of a ring over an algebraically closed field whose linear polynomial has a
descended power is a unit or nilpotent. -/
private theorem isUnit_or_isNilpotent_of_map_eq_pow_X_sub_C {k R : Type u} [Field k]
    [IsAlgClosed k] [CommRing R] (φ : k →+* R) (hφ : Function.Injective φ) (x : R) (n : ℕ)
    (hn : 0 < n) (P : Polynomial k)
    (hP : Polynomial.map φ P = (Polynomial.X - Polynomial.C x) ^ n) :
    IsUnit x ∨ IsNilpotent x := by
  have : Nontrivial R := Function.Injective.nontrivial hφ
  have hnatP : P.natDegree = n := by
    calc
      P.natDegree = (Polynomial.map φ P).natDegree :=
        (Polynomial.natDegree_map_eq_of_injective hφ P).symm
      _ = n := by
        rw [hP, Polynomial.Monic.natDegree_pow (Polynomial.monic_X_sub_C x),
          Polynomial.natDegree_sub_C, Polynomial.natDegree_X]
        lia
  have hdeg : P.degree ≠ 0 :=
    (Polynomial.natDegree_pos_iff_degree_pos.mp (hnatP ▸ hn)).ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P hdeg
  have hnil : IsNilpotent (φ a - x) := by
    refine ⟨n, ?_⟩
    have h := congrArg (fun Q : Polynomial R ↦ Q.eval (φ a)) hP
    rw [Polynomial.eval_map_apply, ha] at h
    simpa only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      map_zero] using h.symm
  by_cases hzero : a = 0
  · exact Or.inr (by simpa using (show IsNilpotent (-x) by simpa [hzero] using hnil).neg)
  · refine Or.inl ?_
    have hunit := hnil.neg.isUnit_add_left_of_commute ((isUnit_iff_ne_zero.mpr hzero).map φ)
      (Commute.all _ _)
    convert hunit using 1
    ring

/-- The determinant of multiplication by an element of a finite projective algebra, evaluated
at a point of the base valued in a field, is the determinant of multiplication on the fibre. -/
private theorem algebraMap_det_lmul {R B k : Type u} [CommRing R] [CommRing B] [Field k]
    [Algebra R B] [Algebra R k] [Module.Finite R B] [Module.Projective R B] (x : B) :
    (algebraMap R k) (ProjectiveDeterminant.det (Algebra.lmul R B x)) =
      LinearMap.det (Algebra.lmul k (k ⊗[R] B) (Algebra.TensorProduct.includeRight x)) := by
  have : Module.Finite k (k ⊗[R] B) := Module.Finite.base_change R k B
  have : Module.Projective k (k ⊗[R] B) := inferInstance
  rw [← Algebra.projectiveNorm_apply, ← Algebra.projectiveNorm_baseChange,
    Algebra.projectiveNorm_apply]
  exact ProjectiveDeterminant.det_eq_linearMap_det_of_basis
    (Module.finBasis k (k ⊗[R] B)) _

/-- The norm of an element `x` of a finite projective `R`-algebra `B` vanishes at a point `a` of `R`
valued in an algebraically closed field exactly when `x` vanishes at a point of `B` above `a`. -/
private theorem map_det_lmul_eq_zero_iff {R B k : Type u} [CommRing R] [CommRing B] [Field k]
    [IsAlgClosed k] [Algebra R B] [Module.Finite R B] [Module.Projective R B] (a : R →+* k)
    (x : B) :
    a (ProjectiveDeterminant.det (Algebra.lmul R B x)) = 0 ↔
      ∃ b : B →+* k, b.comp (algebraMap R B) = a ∧ b x = 0 := by
  let : Algebra R k := a.toAlgebra
  change algebraMap R k _ = 0 ↔ _
  rw [algebraMap_det_lmul, ← not_iff_not, ← ne_eq, ← isUnit_iff_ne_zero,
    ← LinearMap.isUnit_iff_isUnit_det, Algebra.lmul_isUnit_iff]
  refine ⟨?_, not_imp_comm.mp fun hx ↦ ?_⟩
  · rintro hx ⟨b, hb, hbx⟩
    let β : k ⊗[R] B →ₐ[k] k := Algebra.TensorProduct.lift (AlgHom.id k k)
      { b with commutes' := RingHom.congr_fun hb } fun _ _ ↦ Commute.all _ _
    have hβ : β (Algebra.TensorProduct.includeRight x) = b x :=
      DFunLike.congr_fun (Algebra.TensorProduct.lift_comp_includeRight (AlgHom.id k k)
        ({ b with commutes' := RingHom.congr_fun hb } : B →ₐ[R] k) fun _ _ ↦ Commute.all _ _) x
    exact not_isUnit_zero (hbx ▸ hβ ▸ hx.map β)
  · obtain ⟨m, hm, hxm⟩ := exists_max_ideal_of_mem_nonunits hx
    obtain ⟨β, hβ, hβm⟩ := RingHom.IsIntegral.exists_comp_eq_and_ker_eq
      (algebraMap_isIntegral_iff.mpr (Algebra.IsIntegral.of_finite k (k ⊗[R] B)))
      (RingHom.id k) m ((RingHom.ker_eq_bot_iff_eq_zero _).mpr (fun _ h ↦ h) |>.trans
        (Ideal.eq_bot_of_prime _).symm)
    refine ⟨β.comp Algebra.TensorProduct.includeRight.toRingHom, RingHom.ext fun r ↦ ?_, ?_⟩
    · change β (1 ⊗ₜ[R] algebraMap R B r) = a r
      rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
      exact RingHom.congr_fun hβ (a r)
    · exact show β (Algebra.TensorProduct.includeRight x) = 0 from
        RingHom.mem_ker.mp ((congrArg (Algebra.TensorProduct.includeRight x ∈ ·) hβm).mpr hxm)

/-- Let `B` be a finite projective `A`-algebra with a second map `t : A → B` and a common retraction
`e` of both. Let `C ⊆ A` be a subring which contains the norms of all `t(f)` and whose elements are
units or nilpotent. If `f` vanishes at one point of `A` over an algebraically closed field, then
`t(f)` vanishes at a point of `B` above any given point of `A`. -/
private theorem exists_comp_algebraMap_eq_and_map_eq_zero {A B k : Type u} [CommRing A]
    [CommRing B] [Field k] [IsAlgClosed k] [Algebra A B] [Module.Finite A B]
    [Module.Projective A B] (t : A →+* B) (e : B →+* A) (C : Subring A) (a₀ a₁ : A →+* k)
    (hes : e.comp (algebraMap A B) = RingHom.id A) (het : e.comp t = RingHom.id A)
    (hnorm : ∀ f, ProjectiveDeterminant.det (Algebra.lmul A B (t f)) ∈ C)
    (hC : ∀ x : C, IsUnit x ∨ IsNilpotent x) {f : A} (hf : a₀ f = 0) :
    ∃ b : B →+* k, b.comp (algebraMap A B) = a₁ ∧ b (t f) = 0 := by
  have h₀ : a₀ (ProjectiveDeterminant.det (Algebra.lmul A B (t f))) = 0 :=
    (map_det_lmul_eq_zero_iff a₀ (t f)).mpr ⟨a₀.comp e, by rw [RingHom.comp_assoc, hes]; rfl,
      (congrArg a₀ (RingHom.congr_fun het f)).trans hf⟩
  refine (map_det_lmul_eq_zero_iff a₁ (t f)).mp ?_
  rcases hC ⟨_, hnorm f⟩ with hu | hn
  · exact (not_isUnit_zero (h₀ ▸ hu.map (a₀.comp C.subtype))).elim
  · exact (hn.map (a₁.comp C.subtype)).eq_zero

/-- Let `B` be a finite projective `A`-algebra through `s`, with a second map `t : A → B` and a
common retraction `e` of `s` and `t`. Let `C ⊆ A` be a subring which contains the norms of all
`t(f)` and whose elements are units or nilpotent, and let `a₀` and `a₁` be two points of `A`
over an algebraically closed field `k` on whose image in `A` the maps `s` and `t` agree. Then `a₀`
and `a₁` are the restrictions along `t` and `s` of one point of `B`. -/
private theorem exists_ringHom_comp_eq_of_isUnit_or_isNilpotent {A B k : Type u} [CommRing A]
    [CommRing B] [Field k] [IsAlgClosed k] [Algebra A B] [Module.Finite A B]
    [Module.Projective A B] (t : A →+* B) (e : B →+* A) (C : Subring A) (a₀ a₁ : A →+* k)
    (i : k →+* A) (hti : ∀ x, t (i x) = algebraMap A B (i x))
    (hes : e.comp (algebraMap A B) = RingHom.id A) (het : e.comp t = RingHom.id A)
    (ha₀ : a₀.comp i = RingHom.id k) (ha₁ : a₁.comp i = RingHom.id k)
    (hnorm : ∀ f, ProjectiveDeterminant.det (Algebra.lmul A B (t f)) ∈ C)
    (hC : ∀ x : C, IsUnit x ∨ IsNilpotent x) :
    ∃ b : B →+* k, b.comp t = a₀ ∧ b.comp (algebraMap A B) = a₁ := by
  let p₁ : PrimeSpectrum A := ⟨RingHom.ker a₁, RingHom.ker_isPrime a₁⟩
  have hfin : (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p₁}).Finite :=
    Algebra.QuasiFinite.finite_comap_preimage_singleton p₁
  have hsub : (RingHom.ker a₀ : Set A) ⊆
      ⋃ q ∈ PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p₁}, (q.asIdeal.comap t : Set A) := by
    intro f hf
    obtain ⟨b, hb, hbf⟩ :=
      exists_comp_algebraMap_eq_and_map_eq_zero t e C a₀ a₁ hes het hnorm hC hf
    let q : PrimeSpectrum B := ⟨RingHom.ker b, RingHom.ker_isPrime b⟩
    refine Set.mem_biUnion (x := q) (PrimeSpectrum.ext ?_) (RingHom.mem_ker.mpr hbf)
    change (RingHom.ker b).comap (algebraMap A B) = RingHom.ker a₁
    rw [RingHom.comap_ker, hb]
  let q₁ : PrimeSpectrum B := ⟨RingHom.ker (a₁.comp e), RingHom.ker_isPrime _⟩
  obtain ⟨q, hq, hle⟩ := (Ideal.subset_union_prime_finite hfin
    (f := fun q ↦ q.asIdeal.comap t) q₁ q₁ fun q _ _ _ ↦ inferInstance).mp hsub
  obtain ⟨b, hb, hbq⟩ := RingHom.IsIntegral.exists_comp_eq_and_ker_eq
    (algebraMap_isIntegral_iff.mpr (Algebra.IsIntegral.of_finite A B)) a₁ q.asIdeal
    (congrArg PrimeSpectrum.asIdeal hq).symm
  refine ⟨b, (RingHom.eq_of_ker_le_of_comp_eq_id i a₀ _ ha₀ (RingHom.ext fun x ↦ ?_) ?_).symm, hb⟩
  · change b (t (i x)) = x
    rw [hti]
    exact (RingHom.congr_fun hb (i x)).trans (RingHom.congr_fun ha₁ x)
  · rwa [← RingHom.comap_ker, hbq]

/-! ### Points of affine schemes -/

/-- The map on global functions of a point of a scheme valued in a ring. -/
private abbrev pointRingHom {k : Type u} [CommRing k] {X : Scheme.{u}} (x : Spec (.of k) ⟶ X) :
    Γ(X, ⊤) →+* k :=
  (x.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom

/-- A point of an affine scheme valued in a ring is determined by its map on global functions. -/
private theorem pointRingHom_injective {k : Type u} [CommRing k] {X : Scheme.{u}} [IsAffine X]
    {x y : Spec (.of k) ⟶ X} (h : pointRingHom x = pointRingHom y) : x = y :=
  ext_of_isAffine ((cancel_mono (Scheme.ΓSpecIso (.of k)).hom).1 (CommRingCat.hom_ext h))

/-- Every ring map from the global functions of an affine scheme comes from a point. -/
private theorem pointRingHom_specMap {k : Type u} [CommRing k] {X : Scheme.{u}} [IsAffine X]
    (f : Γ(X, ⊤) →+* k) :
    pointRingHom (Spec.map (CommRingCat.ofHom f) ≫ X.isoSpec.inv) = f := by
  refine congrArg CommRingCat.Hom.hom (?_ : _ = CommRingCat.ofHom f)
  have h : X.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).inv := by
    have h1 := congrArg Scheme.Hom.appTop (Scheme.toSpecΓ_isoSpec_inv X)
    rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.Hom.id_appTop] at h1
    exact (cancel_mono (Scheme.ΓSpecIso Γ(X, ⊤)).hom).1 (h1.trans (Iso.inv_hom_id _).symm)
  rw [Scheme.Hom.comp_appTop, h, Category.assoc, Scheme.ΓSpecIso_naturality]
  exact Iso.inv_hom_id_assoc _ _

/-- The map on global functions of a composite. -/
private theorem pointRingHom_comp {k : Type u} [CommRing k] {X Y : Scheme.{u}}
    (x : Spec (.of k) ⟶ X) (f : X ⟶ Y) :
    pointRingHom (x ≫ f) = (pointRingHom x).comp f.appTop.hom :=
  RingHom.ext fun _ ↦ rfl

/-- The map on global functions of a section of a morphism to the spectrum of `k` is a retraction of
the structure map of the global functions. -/
private theorem pointRingHom_comp_eq_id {k : Type u} [CommRing k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} {x : Spec (.of k) ⟶ X} (hx : x ≫ f = 𝟙 _) :
    (pointRingHom x).comp ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom = RingHom.id k := by
  change (pointRingHom (x ≫ f)).comp (Scheme.ΓSpecIso (.of k)).inv.hom = _
  rw [hx]
  exact congrArg CommRingCat.Hom.hom
    (show (Scheme.ΓSpecIso (.of k)).inv ≫ Scheme.Hom.appTop (𝟙 (Spec (.of k))) ≫
      (Scheme.ΓSpecIso (.of k)).hom = 𝟙 _ by simp)

end AlgebraicGeometry

namespace AlgebraicGeometry.GroupoidScheme

/-- On underlying points, the morphism to the invariant spectrum is the contraction of prime
ideals along the inclusion of the invariant ring. -/
theorem objectsToInvariantSpectrum_base {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] (x : G.objects.left) :
    objectsToInvariantSpectrum G x =
      PrimeSpectrum.comap (invariantRing G).subtype (G.objects.left.isoSpec.hom x) := rfl

/-! ### The quotient on points -/

/-- The morphism from the object scheme to the spectrum of the invariant functions is surjective. -/
@[stacks 03BL "part (1), surjectivity", sga "1 V 1.1" "more general"]
theorem surjective_objectsToInvariantSpectrum {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left]
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left] :
    Function.Surjective (objectsToInvariantSpectrum G) :=
  ((isIntegral_invariantRing G).comap_surjective Subtype.val_injective).comp
    G.objects.left.isoSpec.hom.surjective

/-- Let `G'` be the base change of `G` to an algebraically closed field `k` over the invariant ring.
Any two `k`-points of its object scheme over `k` are the target and the source of an arrow. -/
private theorem exists_arrow_of_sections {S : Scheme.{u}} {G : GroupoidScheme S}
    [IsAffine G.objects.left] [IsAffine G.arrows.left]
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    {k : Type u} [Field k] [IsAlgClosed k] [Algebra (invariantRing G) k]
    (G' : AffineInvariantBaseChange G k) (v₀ v₁ : Spec (.of k) ⟶ G'.groupoid.objects.left)
    (hv₀ : v₀ ≫ G'.groupoid.objects.hom = 𝟙 _) (hv₁ : v₁ ≫ G'.groupoid.objects.hom = 𝟙 _) :
    ∃ r : Spec (.of k) ⟶ G'.groupoid.arrows.left,
      r ≫ G'.groupoid.target.left = v₀ ∧ r ≫ G'.groupoid.source.left = v₁ := by
  have : IsAffine G'.groupoid.objects.left := IsAffine.of_isIso G'.objectsIso.hom
  have : IsAffine G'.groupoid.arrows.left := IsAffine.of_isIso G'.arrowsIso.hom
  have : IsFiniteLocallyFree G'.groupoid.source.left := G'.source_isFiniteLocallyFree
  have : IsFiniteLocallyFree G'.groupoid.target.left := G'.target_isFiniteLocallyFree
  have hinj : Function.Injective G'.canonicalMapToInvariantFunctions :=
    (injective_iff_map_eq_zero _).mpr fun x hx ↦
      (isNilpotent_of_mem_ker_canonicalMapToInvariantFunctions G G' x hx).eq_zero
  let : Algebra Γ(G'.groupoid.objects.left, ⊤) Γ(G'.groupoid.arrows.left, ⊤) :=
    (sourceMap G'.groupoid).toAlgebra
  obtain ⟨_, _, -⟩ := det_lmul_targetMap_mem_invariantRing G'.groupoid 0
  obtain ⟨r, hrt, hrs⟩ := exists_ringHom_comp_eq_of_isUnit_or_isNilpotent
    (targetMap G'.groupoid) G'.groupoid.identity.left.appTop.hom (invariantRing G'.groupoid)
    (pointRingHom v₀) (pointRingHom v₁) _ (fun x ↦ (G'.baseRingMap_invariant x).symm)
    (appTop_comp_of_section _ _ (congrArg Over.Hom.left G'.groupoid.source_identity))
    (appTop_comp_of_section _ _ (congrArg Over.Hom.left G'.groupoid.target_identity))
    (pointRingHom_comp_eq_id hv₀) (pointRingHom_comp_eq_id hv₁)
    (fun f ↦ (det_lmul_targetMap_mem_invariantRing G'.groupoid f).2.2)
    fun x ↦ by
      obtain ⟨n, hn, P, hP⟩ := exists_polynomial_map_eq_pow_X_sub_C (G := G) (G' := G') x
      exact isUnit_or_isNilpotent_of_map_eq_pow_X_sub_C _ hinj x n hn P hP
  refine ⟨Spec.map (CommRingCat.ofHom r) ≫ (Scheme.isoSpec _).inv, pointRingHom_injective ?_,
    pointRingHom_injective ?_⟩
  · rw [pointRingHom_comp, pointRingHom_specMap]
    exact hrt
  · rw [pointRingHom_comp, pointRingHom_specMap]
    exact hrs

/-- Over an algebraically closed field, two points of the object scheme have the same image in the
spectrum of the invariant functions exactly when they are the target and the source of a common
arrow. -/
@[stacks 03BL "part (2), fibres"]
theorem comp_objectsToInvariantSpectrum_eq_iff {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left]
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    (k : Type u) [Field k] [IsAlgClosed k] (u₀ u₁ : Spec (.of k) ⟶ G.objects.left) :
    u₀ ≫ objectsToInvariantSpectrum G = u₁ ≫ objectsToInvariantSpectrum G ↔
      ∃ r : Spec (.of k) ⟶ G.arrows.left,
        r ≫ G.target.left = u₀ ∧ r ≫ G.source.left = u₁ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · let : Algebra (invariantRing G) k :=
      (Spec.preimage (u₀ ≫ objectsToInvariantSpectrum G)).hom.toAlgebra
    obtain ⟨G'⟩ := exists_affineInvariantBaseChange G k
    have w₀ : u₀ ≫ objectsToInvariantSpectrum G = 𝟙 (Spec (.of k)) ≫ invariantSpectrumMap G k := by
      rw [Category.id_comp]
      exact (Spec.map_preimage _).symm
    obtain ⟨r, hr₀, hr₁⟩ := exists_arrow_of_sections G'
      (G'.objects_isPullback.lift u₀ (𝟙 _) w₀) (G'.objects_isPullback.lift u₁ (𝟙 _) (h ▸ w₀))
      (G'.objects_isPullback.lift_snd _ _ _) (G'.objects_isPullback.lift_snd _ _ _)
    refine ⟨r ≫ G'.arrowsProjection, ?_, ?_⟩
    · rw [Category.assoc, G'.projection_target, reassoc_of% hr₀, IsPullback.lift_fst]
    · rw [Category.assoc, G'.projection_source, reassoc_of% hr₁, IsPullback.lift_fst]
  · rintro ⟨r, rfl, rfl⟩
    rw [Category.assoc, Category.assoc, source_comp_objectsToInvariantSpectrum]

/-- A homomorphism `c` from the invariant ring to an algebraically closed field `K` whose kernel is
the image of a point `x` of the object scheme lifts to a `K`-point of the object scheme at `x`. -/
private theorem exists_point_of_comap_eq {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left]
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    {K : Type u} [Field K] [IsAlgClosed K] (c : invariantRing G →+* K) (x : G.objects.left)
    (hx : RingHom.ker c = (objectsToInvariantSpectrum G x).asIdeal) :
    ∃ v : Spec (.of K) ⟶ G.objects.left,
      v ≫ objectsToInvariantSpectrum G = Spec.map (CommRingCat.ofHom c) ∧
        v (IsLocalRing.closedPoint K) = x := by
  have := (G.objects.left.isoSpec.hom x).isPrime
  obtain ⟨a, ha, hker⟩ := (isIntegral_invariantRing G).exists_comp_eq_and_ker_eq c
    (G.objects.left.isoSpec.hom x).asIdeal hx
  refine ⟨Spec.map (CommRingCat.ofHom a) ≫ G.objects.left.isoSpec.inv, ?_, ?_⟩
  · change (Spec.map (CommRingCat.ofHom a) ≫ G.objects.left.isoSpec.inv) ≫
      G.objects.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (invariantRing G).subtype) = _
    rw [Category.assoc, Scheme.isoSpec_inv_toSpecΓ_assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ha]
  · have hp : Spec.map (CommRingCat.ofHom a) (IsLocalRing.closedPoint K) =
        G.objects.left.isoSpec.hom x := by
      refine PrimeSpectrum.ext ?_
      change Ideal.comap a (IsLocalRing.maximalIdeal K) = _
      rwa [IsLocalRing.maximalIdeal_eq_bot]
    exact (congrArg G.objects.left.isoSpec.inv hp).trans (Scheme.hom_inv_apply _ _)

/-- Two points of the object scheme have the same image in the spectrum of the invariant functions
exactly when they are the target and the source of a common arrow. -/
@[stacks 03BL "part (1), fibres"]
theorem base_objectsToInvariantSpectrum_eq_iff {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left]
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    (u₀ u₁ : G.objects.left) :
    objectsToInvariantSpectrum G u₀ = objectsToInvariantSpectrum G u₁ ↔
      ∃ r : G.arrows.left, G.target.left r = u₀ ∧ G.source.left r = u₁ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · let q := (objectsToInvariantSpectrum G u₀).asIdeal
    have : q.IsPrime := (objectsToInvariantSpectrum G u₀).isPrime
    let c : invariantRing G →+* AlgebraicClosure q.ResidueField :=
      (algebraMap q.ResidueField _).comp (algebraMap _ q.ResidueField)
    have hc : RingHom.ker c = q := by
      ext x
      exact (map_eq_zero (algebraMap q.ResidueField _)).trans Ideal.algebraMap_residueField_eq_zero
    obtain ⟨v₀, hv₀, hu₀⟩ := exists_point_of_comap_eq G c u₀ hc
    obtain ⟨v₁, hv₁, hu₁⟩ := exists_point_of_comap_eq G c u₁ (h ▸ hc)
    obtain ⟨r, hr₀, hr₁⟩ :=
      (comp_objectsToInvariantSpectrum_eq_iff G _ v₀ v₁).mp (hv₀.trans hv₁.symm)
    refine ⟨r (IsLocalRing.closedPoint _), ?_, ?_⟩
    · exact (congrArg (· (IsLocalRing.closedPoint _)) hr₀).trans hu₀
    · exact (congrArg (· (IsLocalRing.closedPoint _)) hr₁).trans hu₁
  · rintro ⟨r, rfl, rfl⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, source_comp_objectsToInvariantSpectrum]

end AlgebraicGeometry.GroupoidScheme

end

end
