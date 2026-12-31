/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/Glueing/ProjectiveLine.lean
StacksFrontier/AlgebraicGeometry/Scheme/Glueing/ProjectiveLineFiniteType.lean
StacksFrontier/AlgebraicGeometry/Scheme/Glueing/ProjectiveLineSeparated.lean
StacksFrontier/AlgebraicGeometry/Scheme/Glueing/ProjectiveLineUniversallyClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs; the
glueing is Mathlib's pushout.
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Glueing.PushoutOverBase

/-!
# The projective line by glueing

The projective line over a commutative ring `k` is glued from two copies of `Spec k[X]` along
`Spec k[T, T⁻¹]`, by `T ↦ T⁻¹`.  It is proper over `Spec k`.

## Main definitions

* `AlgebraicGeometry.projectiveLine`: the projective line, with the charts
  `AlgebraicGeometry.projectiveLineXChart` and `AlgebraicGeometry.projectiveLineYChart` and the
  structure morphism `projectiveLine k ↘ Spec (.of k)`.

## Main results

* `AlgebraicGeometry.isPullback_projectiveLineCharts`: the intersection of the charts is
  `Spec k[T, T⁻¹]`.
* `AlgebraicGeometry.projectiveLine_isProper`: the projective line is proper.

## References

* [Stacks Project, Tag 01JE](https://stacks.math.columbia.edu/tag/01JE)
* [Stacks Project, Tag 01KG](https://stacks.math.columbia.edu/tag/01KG)
* [Stacks Project, Tag 01KQ](https://stacks.math.columbia.edu/tag/01KQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Polynomial TensorProduct

universe u

namespace AlgebraicGeometry

variable (k : Type u) [CommRing k]

/-! ### The charts -/

/-- The open immersion `Spec k[T, T⁻¹] ⟶ Spec k[X]` given by `X ↦ T`.  It is an abbreviation, so
that the lemmas on `Spec.map` apply. -/
abbrev projectiveLinePuncturedChart : Spec (.of (LaurentPolynomial k)) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.toLaurent (R := k)))

/-- `Spec k[T, T⁻¹] ⟶ Spec k[X]` is an open immersion. -/
instance : IsOpenImmersion (projectiveLinePuncturedChart k) :=
  IsOpenImmersion.of_isLocalization X

/-- The automorphism of `Spec k[T, T⁻¹]` given by `T ↦ T⁻¹`. -/
@[stacks 01JE "projective_line_gluing", ega "I 2.3.2" "partial"]
def projectiveLineInversionIso :
    Spec (.of (LaurentPolynomial k)) ≅ Spec (.of (LaurentPolynomial k)) :=
  Scheme.Spec.mapIso LaurentPolynomial.invert.toRingEquiv.toCommRingCatIso.op

/-- The homomorphism `k[X] ⟶ k[T, T⁻¹]` given by `X ↦ T⁻¹`. -/
def projectiveLineOverlapInverseCoordinate : k[X] →ₐ[k] LaurentPolynomial k :=
  aeval (LaurentPolynomial.T (-1))

/-- The inclusion of `Spec k[T, T⁻¹]` in the second chart is given by `X ↦ T⁻¹`. -/
theorem projectiveLineInversionIso_hom_comp_puncturedChart :
    (projectiveLineInversionIso k).hom ≫ projectiveLinePuncturedChart k =
      Spec.map (CommRingCat.ofHom (projectiveLineOverlapInverseCoordinate k).toRingHom) := by
  refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext ?_))
  refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_ <;>
    simp [projectiveLineOverlapInverseCoordinate]

/-- The projective line over `k`: two copies of `Spec k[X]`, glued along `Spec k[T, T⁻¹]` by
`T ↦ T⁻¹`. -/
@[stacks 01JE "projective_line_gluing", ega "I 2.3.2" "gluing construction"]
def projectiveLine : Scheme.{u} :=
  pushout (projectiveLinePuncturedChart k)
    ((projectiveLineInversionIso k).hom ≫ projectiveLinePuncturedChart k)

/-- The affine chart with coordinate `x` of the projective line. -/
def projectiveLineXChart : Spec (.of k[X]) ⟶ projectiveLine k :=
  pushout.inl _ _

/-- The affine chart with coordinate `y = x⁻¹` of the projective line. -/
def projectiveLineYChart : Spec (.of k[X]) ⟶ projectiveLine k :=
  pushout.inr _ _

/-- The `x`-chart of the projective line is an open immersion. -/
instance : IsOpenImmersion (projectiveLineXChart k) :=
  inferInstanceAs (IsOpenImmersion (pushout.inl _ _))

/-- The `y`-chart of the projective line is an open immersion. -/
instance : IsOpenImmersion (projectiveLineYChart k) :=
  inferInstanceAs (IsOpenImmersion (pushout.inr _ _))

/-- The two charts cover the projective line. -/
theorem opensRange_projectiveLineXChart_sup_opensRange_projectiveLineYChart :
    (projectiveLineXChart k).opensRange ⊔ (projectiveLineYChart k).opensRange = ⊤ :=
  opensRange_pushout_inl_sup_opensRange_pushout_inr _ _

/-- The intersection of the two charts of the projective line is `Spec k[T, T⁻¹]`, with
coordinates `T` and `T⁻¹`. -/
theorem isPullback_projectiveLineCharts :
    IsPullback (projectiveLinePuncturedChart k)
      (Spec.map (CommRingCat.ofHom (projectiveLineOverlapInverseCoordinate k).toRingHom))
      (projectiveLineXChart k) (projectiveLineYChart k) := by
  rw [← projectiveLineInversionIso_hom_comp_puncturedChart]
  exact isPullback_pushout_inl_inr _ _

/-- The intersection of the two charts, in the other order. -/
theorem isPullback_projectiveLineCharts' :
    IsPullback (projectiveLinePuncturedChart k)
      (Spec.map (CommRingCat.ofHom (projectiveLineOverlapInverseCoordinate k).toRingHom))
      (projectiveLineYChart k) (projectiveLineXChart k) := by
  have h : (projectiveLineInversionIso k).hom ≫ (projectiveLineInversionIso k).hom = 𝟙 _ :=
    (projectiveLineInversionIso k).hom_inv_id
  have hp := isPullback_projectiveLineCharts k
  rw [← projectiveLineInversionIso_hom_comp_puncturedChart] at hp ⊢
  exact hp.flip.of_iso (projectiveLineInversionIso k) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp [reassoc_of% h]) (by simp) (by simp)

/-! ### The structure morphism -/

/-- The structure morphism `Spec k[X] ⟶ Spec k` of either chart.  It is an abbreviation, so that
the lemmas on `Spec.map` apply. -/
abbrev projectiveLineAffineStructureMorphism : Spec (.of k[X]) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (C : k →+* k[X]))

/-- The structure morphisms of the charts agree on their intersection. -/
lemma projectiveLinePuncturedChart_comp_structureMorphism :
    projectiveLinePuncturedChart k ≫ projectiveLineAffineStructureMorphism k =
      ((projectiveLineInversionIso k).hom ≫ projectiveLinePuncturedChart k) ≫
        projectiveLineAffineStructureMorphism k := by
  rw [projectiveLineInversionIso_hom_comp_puncturedChart, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext a : 2
  simp [projectiveLineOverlapInverseCoordinate]

/-- The projective line is a scheme over `Spec k`. -/
instance : (projectiveLine k).Over (Spec (.of k)) where
  hom := pushout.desc _ _ (projectiveLinePuncturedChart_comp_structureMorphism k)

/-- The structure morphism of the projective line on the `x`-chart. -/
@[reassoc (attr := simp)]
theorem projectiveLineXChart_comp_structureMorphism :
    projectiveLineXChart k ≫ (projectiveLine k ↘ Spec (.of k)) =
      projectiveLineAffineStructureMorphism k :=
  pushout.inl_desc _ _ _

/-- The structure morphism of the projective line on the `y`-chart. -/
@[reassoc (attr := simp)]
theorem projectiveLineYChart_comp_structureMorphism :
    projectiveLineYChart k ≫ (projectiveLine k ↘ Spec (.of k)) =
      projectiveLineAffineStructureMorphism k :=
  pushout.inr_desc _ _ _

/-! ### Finite type and separatedness -/

/-- The affine line is locally of finite type. -/
instance projectiveLineAffineStructureMorphism_locallyOfFiniteType :
    LocallyOfFiniteType (projectiveLineAffineStructureMorphism k) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)

/-- The projective line is locally of finite type. -/
instance projectiveLine_locallyOfFiniteType :
    LocallyOfFiniteType (projectiveLine k ↘ Spec (.of k)) :=
  locallyOfFiniteType_pushout_desc (projectiveLinePuncturedChart_comp_structureMorphism k)

/-- The homomorphism `k[x] ⊗ k[y] ⟶ k[T, T⁻¹]`, `x ↦ T`, `y ↦ T⁻¹`, is surjective: every Laurent
polynomial is a polynomial in `T` times a power of `T⁻¹`. -/
@[ega "I 5.5.11" "partial"]
theorem surjective_productMap_projectiveLineOverlap :
    Function.Surjective (Algebra.TensorProduct.productMap (toLaurentAlg (R := k))
      (projectiveLineOverlapInverseCoordinate k)) := fun f ↦ by
  obtain ⟨n, g, hg⟩ := LaurentPolynomial.exists_T_pow f
  refine ⟨g ⊗ₜ (X ^ n), ?_⟩
  rw [Algebra.TensorProduct.productMap_apply_tmul, toLaurentAlg_apply, hg, map_pow,
    projectiveLineOverlapInverseCoordinate, aeval_X, LaurentPolynomial.T_pow, mul_assoc,
    ← LaurentPolynomial.T_add]
  simp

/-- Two homomorphisms of `R`-algebras `A ⟶ C` and `B ⟶ C` for which `A ⊗ B ⟶ C` is surjective
give a closed immersion `Spec C ⟶ Spec A × Spec B`. -/
private lemma isClosedImmersion_lift_of_surjective {R A B C : Type u} [CommRing R] [CommRing A]
    [CommRing B] [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C] (a : A →ₐ[R] C)
    (b : B →ₐ[R] C) (h : Function.Surjective (Algebra.TensorProduct.productMap a b))
    (w : Spec.map (CommRingCat.ofHom a.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Spec.map (CommRingCat.ofHom b.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R B))) :
    IsClosedImmersion (pullback.lift _ _ w) := by
  have key : pullback.lift _ _ w =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.productMap a b).toRingHom) ≫
        (pullbackSpecIso R A B).inv := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
      congr 1
      ext x
      simp
    · rw [pullback.lift_snd, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
      congr 1
      ext x
      simp
  have := IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Algebra.TensorProduct.productMap a b).toRingHom) h
  rw [key]
  infer_instance

/-- **The projective line is separated.** -/
@[stacks 01KQ]
instance projectiveLine_isSeparated : IsSeparated (projectiveLine k ↘ Spec (.of k)) := by
  have key (g) (hg : g = Spec.map (CommRingCat.ofHom
      (projectiveLineOverlapInverseCoordinate k).toRingHom))
      (w : projectiveLinePuncturedChart k ≫ projectiveLineAffineStructureMorphism k =
        g ≫ projectiveLineAffineStructureMorphism k) :
      IsClosedImmersion (pullback.lift _ _ w) := by
    subst hg
    exact isClosedImmersion_lift_of_surjective _ _
      (surjective_productMap_projectiveLineOverlap k) w
  exact isSeparated_pushout_desc _
    (key _ (projectiveLineInversionIso_hom_comp_puncturedChart k)
      (projectiveLinePuncturedChart_comp_structureMorphism k))

/-- The projective line is a separated scheme. -/
instance projectiveLine_schemeIsSeparated : Scheme.IsSeparated (projectiveLine k) :=
  ⟨terminal.comp_from (projectiveLine k ↘ Spec (.of k)) ▸ inferInstance⟩

/-! ### Universal closedness -/

/-- The projective line is quasi-compact. -/
@[stacks 01KG "quasi-compactness"]
instance projectiveLine_quasiCompact : QuasiCompact (projectiveLine k ↘ Spec (.of k)) := by
  have : CompactSpace (projectiveLine k) := compactSpace_pushout _ _
  infer_instance

section Valuative

variable {k} {P : Scheme.{u}} {p : P ⟶ Spec (.of k)} {A K : Type u} [CommRing A] [Field K]
  [Algebra A K] {ξ : Spec (.of K) ⟶ P} {φ : Spec (.of A) ⟶ Spec (.of k)}

/-- Let `c : Spec k[X] ⟶ P` be a morphism over `Spec k`.  A `K`-point of `P` which is given by
`g : k[X] ⟶ K` extends to an `A`-point if `g X` lies in `A`. -/
private lemma exists_lift_of_isInteger {c : Spec (.of k[X]) ⟶ P}
    (hc : c ≫ p = projectiveLineAffineStructureMorphism k)
    (hsq : ξ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ φ) {g : k[X] →+* K}
    (hg : Spec.map (CommRingCat.ofHom g) ≫ c = ξ) {x : A} (hx : algebraMap A K x = g X) :
    ∃ l : Spec (.of A) ⟶ P,
      Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ l = ξ ∧ l ≫ p = φ := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective φ
  have hC (a : k) : g (C a) = algebraMap A K (φ.hom a) := by
    rw [← hg, Category.assoc, hc, ← Spec.map_comp, ← Spec.map_comp] at hsq
    exact congrArg (fun f ↦ f.hom a) (Spec.map_injective hsq)
  refine ⟨Spec.map (CommRingCat.ofHom (eval₂RingHom φ.hom x)) ≫ c, ?_, ?_⟩
  · rw [← Spec.map_comp_assoc, ← hg, ← CommRingCat.ofHom_comp]
    congr 3
    exact Polynomial.ringHom_ext (by simp [hC]) (by simp [hx])
  · rw [Category.assoc, hc, ← Spec.map_comp]
    congr 1
    ext a
    simp

/-- Let `c` and `c'` be two charts of `P` over `Spec k` with coordinates inverse to each other.
Every `K`-point of `P` in the first chart extends to an `A`-point, for `A` a valuation ring of
`K`. -/
private lemma exists_lift_of_chart [IsDomain A] [ValuationRing A] [IsFractionRing A K]
    {c c' : Spec (.of k[X]) ⟶ P} (hc : c ≫ p = projectiveLineAffineStructureMorphism k)
    (hc' : c' ≫ p = projectiveLineAffineStructureMorphism k)
    (hcc' : projectiveLinePuncturedChart k ≫ c =
      Spec.map (CommRingCat.ofHom (projectiveLineOverlapInverseCoordinate k).toRingHom) ≫ c')
    (hsq : ξ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ φ)
    (hξ : ∃ g, Spec.map g ≫ c = ξ) :
    ∃ l : Spec (.of A) ⟶ P,
      Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ l = ξ ∧ l ≫ p = φ := by
  obtain ⟨g, hg⟩ := hξ
  by_cases h0 : g.hom X = 0
  · exact exists_lift_of_isInteger hc hsq hg ((map_zero _).trans h0.symm)
  obtain ⟨x, hx⟩ | ⟨x, hx⟩ := ValuationRing.isInteger_or_isInteger A (g.hom X)
  · exact exists_lift_of_isInteger hc hsq hg hx
  let θ : LaurentPolynomial k →+* K :=
    LaurentPolynomial.eval₂ (g.hom.comp C) (Units.mk0 _ h0)
  have h : θ.comp toLaurent = g.hom :=
    Polynomial.ringHom_ext (by simp [θ]) (by simp [θ])
  refine exists_lift_of_isInteger (x := x) hc' hsq
    (g := θ.comp (projectiveLineOverlapInverseCoordinate k).toRingHom) ?_ ?_
  · rw [CommRingCat.ofHom_comp, Spec.map_comp_assoc, ← hcc', ← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp, h, ← hg]
    rfl
  · simp [hx, θ, projectiveLineOverlapInverseCoordinate, LaurentPolynomial.eval₂_T]

/-- A `K`-point whose image lies in an affine open is given by a ring homomorphism. -/
private lemma exists_specMap_comp_eq {R : CommRingCat.{u}} (c : Spec R ⟶ P) [IsOpenImmersion c]
    (h : ξ (IsLocalRing.closedPoint K) ∈ c.opensRange) :
    ∃ g : R ⟶ .of K, Spec.map g ≫ c = ξ := by
  have hr : Set.range ξ ⊆ Set.range c := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y (IsLocalRing.closedPoint K)]
  exact ⟨Spec.preimage (IsOpenImmersion.lift c ξ hr), by
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]⟩

end Valuative

/-- The projective line satisfies the existence part of the valuative criterion: a coordinate or
its inverse lies in the valuation ring. -/
@[stacks 01KG "valuative extension"]
theorem projectiveLine_valuativeCriterion_existence :
    ValuativeCriterion.Existence (projectiveLine k ↘ Spec (.of k)) := by
  rintro ⟨A, K, ξ, φ, hsq⟩
  have hx := projectiveLineXChart_comp_structureMorphism k
  have hy := projectiveLineYChart_comp_structureMorphism k
  obtain ⟨l, h₁, h₂⟩ : ∃ l : Spec (.of A) ⟶ projectiveLine k,
      Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ l = ξ ∧
        l ≫ (projectiveLine k ↘ Spec (.of k)) = φ := by
    obtain h | h : ξ (IsLocalRing.closedPoint K) ∈
        (projectiveLineXChart k).opensRange ⊔ (projectiveLineYChart k).opensRange := by
      rw [opensRange_projectiveLineXChart_sup_opensRange_projectiveLineYChart]
      trivial
    · exact exists_lift_of_chart hx hy (isPullback_projectiveLineCharts k).w hsq.w
        (exists_specMap_comp_eq _ h)
    · exact exists_lift_of_chart hy hx (isPullback_projectiveLineCharts' k).w hsq.w
        (exists_specMap_comp_eq _ h)
  exact ⟨⟨l, h₁, h₂⟩⟩

/-- **The projective line is universally closed.** -/
@[stacks 01KG "universal closedness"]
theorem projectiveLine_universallyClosed :
    UniversallyClosed (projectiveLine k ↘ Spec (.of k)) := by
  rw [UniversallyClosed.eq_valuativeCriterion]
  exact ⟨projectiveLine_valuativeCriterion_existence k, inferInstance⟩

/-- **The projective line is proper.** -/
instance projectiveLine_isProper : IsProper (projectiveLine k ↘ Spec (.of k)) where
  __ := projectiveLine_universallyClosed k

end AlgebraicGeometry
