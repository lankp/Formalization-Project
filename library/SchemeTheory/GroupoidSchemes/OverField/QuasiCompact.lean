/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/OverField/QuasiCompact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.OverField.IdentityComponentGeometric
public import SchemeTheory.GroupoidSchemes.OverField.Multiplication
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Reduction
public import SchemeTheory.Varieties.GroupScheme.OverField.Jacobson
public import SchemeTheory.Varieties.Varieties.ClosedPointResidue

/-!
# Quasi-compactness of irreducible group schemes over fields

An irreducible group scheme over a field is quasi-compact.

## Main definitions

* `AlgebraicGeometry.largeAlgebraicallyClosedField` is an algebraically closed extension of a
  prescribed cardinality.
* `AlgebraicGeometry.rationalPointOfClosedPoint` is the rational point at a closed point with
  algebraic residue field over an algebraically closed base.

## Main results

* `AlgebraicGeometry.exists_isAlgClosed_jacobsonSpace_pullback`: a scheme over a field becomes a
  Jacobson space with rational closed points over some algebraically closed extension.
* `AlgebraicGeometry.compactSpace_of_irreducibleSpace_grpObj` states that the underlying space
  of an irreducible group scheme over a field is compact.

## References

* [Stacks Project, Tag 0B7P](https://stacks.math.columbia.edu/tag/0B7P)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MonObj
open DCAG.AlgebraicGeometry.ClosedPointResidue
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory CategoryTheory.Obj

namespace AlgebraicGeometry

universe u

add_to_ega "IV 17.12.7" CategoryTheory.GrpObj.mulRight
add_to_sga "3 VIB 1.4.1" CategoryTheory.GrpObj.mulRight
add_to_sga "3 VIB 2.1" CategoryTheory.GrpObj.mulRight

/-- The reduction of an irreducible group scheme over a field is geometrically irreducible. -/
@[sga "3 VIA 2.4" "(i), special case", sga "3 VIA 2.6.5" "more general"]
theorem geometricallyIrreducible_nilradical_of_irreducibleSpace
    (k : Type u) [Field k] (G : Over (Spec (.of k))) [GrpObj G]
    [IrreducibleSpace G.left] :
    GeometricallyIrreducible (G.left.nilradical.subschemeι ≫ G.hom) := by
  let : GrpObj (Over.mk G.hom) := inferInstanceAs (GrpObj G)
  have huniv : (Set.univ : Set G.left) ∈ irreducibleComponents G.left := by
    simp [irreducibleComponents_eq_singleton]
  have h := geometricallyIrreducible_irreducibleComponent_of_identity k G.left G.hom
    ⟨_, huniv⟩ (Set.subset_univ _)
  rwa [show (⟨_, isClosed_of_mem_irreducibleComponents _ huniv⟩ :
      TopologicalSpace.Closeds G.left) = ⊤ from rfl,
    Scheme.IdealSheafData.vanishingIdeal_top] at h

/-- Geometric irreducibility of the reduction makes every base change irreducible, because the
reduction is a universal homeomorphism. -/
theorem irreducibleSpace_pullback_of_geometricallyIrreducible_reduction
    {X S : Scheme.{u}} (f : X ⟶ S)
    (hgeom : GeometricallyIrreducible (X.nilradical.subschemeι ≫ f))
    (K : Type u) [Field K] (g : Spec (.of K) ⟶ S) :
    IrreducibleSpace ↥(pullback f g) := by
  let r := X.nilradical.subschemeι
  have hred : IrreducibleSpace ↥(pullback (r ≫ f) g) :=
    pullback_of_geometrically hgeom.geometrically_irreducibleSpace K g
  let : UniversalHomeomorphism r :=
    AlgebraicGeometry.universalHomeomorphism_nilradical_subschemeι X
  have hbase : IrreducibleSpace ↥(pullback r (pullback.fst f g)) :=
    (pullbackRightPullbackFstIso f g r).hom.homeomorph.irreducibleSpace_iff.mpr hred
  have hbase' : IrreducibleSpace ↥(pullback (pullback.fst f g) r) :=
    (pullbackSymmetry r (pullback.fst f g)).hom.homeomorph.irreducibleSpace_iff.mp hbase
  exact (UniversalHomeomorphism.universally_isHomeomorph _ _ _
    (IsPullback.of_hasPullback (pullback.fst f g) r)).homeomorph.irreducibleSpace_iff.mp hbase'

/-- An algebraically closed extension field of cardinality at least `κ`, obtained as the
algebraic closure of a rational function field in `κ` variables. -/
@[ega "IV 10.10.5"]
noncomputable def largeAlgebraicallyClosedField
    (k : Type u) [Field k] (κ : Cardinal.{u}) : Type u :=
  AlgebraicClosure (FractionRing (MvPolynomial κ.out k))

/-- The field structure of `largeAlgebraicallyClosedField`. -/
noncomputable instance instFieldLargeAlgebraicallyClosedField (k : Type u) [Field k]
    (κ : Cardinal.{u}) : Field (largeAlgebraicallyClosedField k κ) :=
  inferInstanceAs (Field (AlgebraicClosure _))

/-- `largeAlgebraicallyClosedField k κ` is an extension of `k`. -/
noncomputable instance instAlgebraLargeAlgebraicallyClosedField (k : Type u) [Field k]
    (κ : Cardinal.{u}) : Algebra k (largeAlgebraicallyClosedField k κ) :=
  inferInstanceAs (Algebra k (AlgebraicClosure (FractionRing (MvPolynomial κ.out k))))

/-- `largeAlgebraicallyClosedField k κ` is algebraically closed. -/
instance isAlgClosed_largeAlgebraicallyClosedField (k : Type u) [Field k] (κ : Cardinal.{u}) :
    IsAlgClosed (largeAlgebraicallyClosedField k κ) :=
  inferInstanceAs (IsAlgClosed (AlgebraicClosure _))

/-- The prescribed cardinal bounds the cardinality of `largeAlgebraicallyClosedField`. -/
theorem cardinal_le_largeAlgebraicallyClosedField
    (k : Type u) [Field k] (κ : Cardinal.{u}) :
    κ ≤ Cardinal.mk (largeAlgebraicallyClosedField k κ) := by
  let F := MvPolynomial κ.out k
  have h : Function.Injective fun a : κ.out ↦
      algebraMap (FractionRing F) (AlgebraicClosure (FractionRing F))
        (algebraMap F (FractionRing F) (MvPolynomial.X a)) :=
    (FaithfulSMul.algebraMap_injective _ _).comp
      ((IsFractionRing.injective F (FractionRing F)).comp MvPolynomial.X_injective)
  exact (Cardinal.mk_out κ).symm.le.trans (Cardinal.mk_le_of_injective h)

/-- Over an algebraically closed field, an algebraic residue field is the field itself. -/
noncomputable def closedPointAlgebraEquiv
    (K : Type u) [Field K] [IsAlgClosed K] (X : Scheme.{u}) (x : X)
    [Algebra K (X.residueField x)]
    (hAlg : Algebra.IsAlgebraic K (X.residueField x)) : K ≃+* X.residueField x := by
  let E := X.residueField x
  have : Algebra.IsIntegral K E := Algebra.isAlgebraic_iff_isIntegral.mp hAlg
  exact RingEquiv.ofBijective (algebraMap K E)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := E))

/-- The `K`-rational point at a closed point whose residue field is algebraic over an
algebraically closed field `K`. -/
noncomputable def rationalPointOfClosedPoint
    (K : Type u) [Field K] [IsAlgClosed K] (X : Scheme.{u}) (x : X)
    [Algebra K (X.residueField x)]
    (hAlg : Algebra.IsAlgebraic K (X.residueField x)) : Spec (.of K) ⟶ X :=
  Spec.map (CommRingCat.ofHom (closedPointAlgebraEquiv K X x hAlg).symm.toRingHom) ≫
    X.fromSpecResidueField x

/-- The rational point at a closed point hits that point. -/
theorem rationalPointOfClosedPoint_apply
    (K : Type u) [Field K] [IsAlgClosed K] (X : Scheme.{u}) (x : X)
    [Algebra K (X.residueField x)]
    (hAlg : Algebra.IsAlgebraic K (X.residueField x)) :
    (rationalPointOfClosedPoint K X x hAlg).base
      (PrimeSpectrum.mk (⊥ : Ideal K) inferInstance) = x := by
  simp only [rationalPointOfClosedPoint]
  exact Scheme.fromSpecResidueField_apply x _

/-- The rational point at a closed point of a `K`-scheme is a section of its structure
morphism. -/
theorem rationalPointOfClosedPoint_comp
    (K : Type u) [Field K] [IsAlgClosed K] (X : Scheme.{u})
    (f : X ⟶ Spec (.of K)) (x : X) [(f x).asIdeal.IsPrime]
    [Algebra K (X.residueField x)]
    (hAlg : Algebra.IsAlgebraic K (X.residueField x))
    (hcanonical : CommRingCat.ofHom (algebraMap K (f x).asIdeal.ResidueField) ≫
        (Scheme.Spec.residueFieldIso (.of K) (f x)).inv ≫ f.residueFieldMap x =
        CommRingCat.ofHom (algebraMap K (X.residueField x))) :
    rationalPointOfClosedPoint K X x hAlg ≫ f = 𝟙 _ := by
  let e := closedPointAlgebraEquiv K X x hAlg
  dsimp [rationalPointOfClosedPoint]
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (f := f) x,
    ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, ← Spec.map_comp,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id, Spec.map_inj]
  change CommRingCat.ofHom (algebraMap K (f x).asIdeal.ResidueField) ≫
      (Scheme.Spec.residueFieldIso (.of K) (f x)).inv ≫ f.residueFieldMap x ≫
        CommRingCat.ofHom e.symm.toRingHom = 𝟙 (CommRingCat.of K)
  calc
    _ = CommRingCat.ofHom (algebraMap K (X.residueField x)) ≫
          CommRingCat.ofHom e.symm.toRingHom :=
      congrArg (fun h : CommRingCat.of K ⟶ CommRingCat.of (X.residueField x) ↦
        h ≫ CommRingCat.ofHom e.symm.toRingHom) hcanonical
    _ = 𝟙 _ := by
      ext a
      exact e.symm_apply_apply a

/-- Let `X` be a scheme over a field `k`. Over some algebraically closed extension `K` of `k` the
base change of `X` is a Jacobson space and all its closed points are `K`-rational. -/
theorem exists_isAlgClosed_jacobsonSpace_pullback {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra k K),
      JacobsonSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) ∧
        ∀ x ∈ closedPoints ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))),
          ∃ p : 𝟙_ (Over (Spec (.of K))) ⟶
              Over.mk (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))),
            p.left (IsLocalRing.closedPoint K) = x := by
  obtain ⟨κJ, hJ⟩ := jacobsonSpace_pullback_of_large_cardinality k X f
  obtain ⟨κR, hR⟩ :=
    exists_cardinal_isAlgebraic_residueField_of_mem_closedPoints_baseChange k X f
  let K := largeAlgebraicallyClosedField k (max κJ κR)
  have hK := cardinal_le_largeAlgebraicallyClosedField k (max κJ κR)
  refine ⟨K, inferInstance, inferInstance, inferInstance, hJ K ((le_max_left _ _).trans hK),
    fun x hx ↦ ?_⟩
  let q := pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  have : (q x).asIdeal.IsPrime := (q x).isPrime
  let : Algebra K (Scheme.residueField _ x) :=
    ((CommRingCat.ofHom (algebraMap K (q x).asIdeal.ResidueField)) ≫
      (Scheme.Spec.residueFieldIso (.of K) (q x)).inv ≫ q.residueFieldMap x).hom.toAlgebra
  have hAlg := hR K ((le_max_right _ _).trans hK) x hx
  exact ⟨Over.homMk (rationalPointOfClosedPoint K (pullback f _) x hAlg)
      (rationalPointOfClosedPoint_comp K _ q x hAlg rfl),
    (congrArg _ (Subsingleton.elim (α := PrimeSpectrum K) _ _)).trans
      (rationalPointOfClosedPoint_apply K _ x hAlg)⟩

section Quotient

variable {K : Type u} [Field K] {G U : Over (Spec (.of K))} [GrpObj G]

/-- The map `U ⊗ U ⟶ G` of an object over a group object, sending `(u, v)` to `u⁻¹ v`. -/
private noncomputable def invMul (i : U ⟶ G) : U ⊗ U ⟶ G :=
  (i ⊗ₘ i) ≫ (ι[G] ⊗ₘ 𝟙 G) ≫ μ[G]

/-- The value of `invMul` on two generalized points. -/
private theorem lift_invMul (i : U ⟶ G) {T : Over (Spec (.of K))} (u v : T ⟶ U) :
    lift u v ≫ invMul i = (u ≫ i)⁻¹ * (v ≫ i) := by
  rw [Hom.mul_def, Hom.inv_def, invMul, lift_map_assoc, lift_map_assoc, Category.comp_id]

/-- The map `(u, v) ↦ u⁻¹ v` on an open subscheme of a group scheme over a field is open. -/
private theorem isOpenMap_invMul_left (i : U ⟶ G) [IsOpenImmersion i.left] :
    IsOpenMap (invMul i).left := by
  have h₁ : IsOpenImmersion (i ⊗ₘ i).left := by
    rw [Over.tensorHom_left]
    infer_instance
  have h₂ : IsIso (ι[G] ⊗ₘ 𝟙 G).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (ι[G] ⊗ₘ 𝟙 G)))
  rw [invMul, Over.comp_left, Over.comp_left, ← Category.assoc, Scheme.Hom.comp_base,
    TopCat.coe_comp]
  exact (isOpenMap_mul G).comp (Scheme.Hom.isOpenMap _)

omit [GrpObj G] in
/-- A rational point of `G` lying in the image of an open immersion factors through it. -/
private theorem exists_comp_eq_of_apply_mem_range (i : U ⟶ G) [IsOpenImmersion i.left]
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ G)
    (h : p.left (IsLocalRing.closedPoint K) ∈ Set.range i.left) :
    ∃ l : 𝟙_ (Over (Spec (.of K))) ⟶ U, l ≫ i = p := by
  have hrange : Set.range p.left ⊆ Set.range i.left := by
    rintro _ ⟨s, rfl⟩
    rwa [show s = IsLocalRing.closedPoint K from Subsingleton.elim (α := PrimeSpectrum K) _ _]
  exact ⟨Over.homMk (IsOpenImmersion.lift i.left p.left hrange)
      (by rw [← Over.w i, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w p]),
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac i.left p.left hrange)⟩

/-- Let `G` be an irreducible group scheme over a field whose space is Jacobson with rational
closed points. Then every point of `G` is `u⁻¹ v` for points of a given nonempty open. -/
private theorem surjective_invMul_left [IrreducibleSpace G.left] [JacobsonSpace G.left]
    (hG : ∀ x ∈ closedPoints G.left, ∃ p : 𝟙_ (Over (Spec (.of K))) ⟶ G,
      p.left (IsLocalRing.closedPoint K) = x)
    (i : U ⟶ G) [IsOpenImmersion i.left] [Nonempty U.left] :
    Function.Surjective (invMul i).left := by
  rw [← Set.range_eq_univ, ← Set.compl_empty_iff, Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨y, hy, hyclosed⟩ := nonempty_inter_closedPoints ⟨x, hx⟩
    (isOpenMap_invMul_left i).isOpen_range.isClosed_compl.isLocallyClosed
  obtain ⟨py, rfl⟩ := hG y hyclosed
  have : IsIso (GrpObj.mulRight py).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (GrpObj.mulRight py).hom))
  have : IsOpenImmersion (i ≫ (GrpObj.mulRight py).hom).left :=
    inferInstanceAs (IsOpenImmersion (i.left ≫ (GrpObj.mulRight py).hom.left))
  have h₁ := i.left.isOpenMap.isOpen_range
  have h₂ := (i ≫ (GrpObj.mulRight py).hom).left.isOpenMap.isOpen_range
  obtain ⟨z, hz, hzclosed⟩ := nonempty_inter_closedPoints
    (nonempty_preirreducible_inter h₁ h₂ (Set.range_nonempty _) (Set.range_nonempty _))
    (h₁.inter h₂).isLocallyClosed
  obtain ⟨pz, rfl⟩ := hG z hzclosed
  obtain ⟨v, hv⟩ := exists_comp_eq_of_apply_mem_range i pz hz.1
  obtain ⟨u, hu⟩ := exists_comp_eq_of_apply_mem_range (i ≫ (GrpObj.mulRight py).hom) pz hz.2
  have huv : lift u v ≫ invMul i = py := by
    rw [lift_invMul, inv_mul_eq_iff_eq_mul, hv, ← hu, Hom.mul_def]
    simp [comp_lift_assoc]
  exact hy ⟨(lift u v).left (IsLocalRing.closedPoint K), congrArg
    (fun f : 𝟙_ (Over (Spec (.of K))) ⟶ G ↦ f.left (IsLocalRing.closedPoint K)) huv⟩

end Quotient

/-- **Stacks Project, Tag 0B7P.** An irreducible group scheme over a field is quasi-compact. -/
@[stacks 0B7P, sga "3 VIA 0.5.1", sga "3 VIA 2.6.5" "more general"]
instance compactSpace_of_irreducibleSpace_grpObj
    (k : Type u) [Field k] (G : Over (Spec (.of k))) [GrpObj G]
    [IrreducibleSpace G.left] : CompactSpace G.left := by
  obtain ⟨K, _, _, _, hJ, hpt⟩ := exists_isAlgClosed_jacobsonSpace_pullback G.hom
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let : GrpObj (Over.mk G.hom) := inferInstanceAs (GrpObj G)
  let H : Over (Spec (.of K)) := Over.mk (pullback.snd G.hom g)
  let : GrpObj H := Over.grpObjMkPullbackSnd
  have : IrreducibleSpace H.left :=
    irreducibleSpace_pullback_of_geometricallyIrreducible_reduction G.hom
      (geometricallyIrreducible_nilradical_of_irreducibleSpace k G) K g
  have : JacobsonSpace H.left := hJ
  obtain ⟨V, hV⟩ := H.left.isBasis_affineOpens.isOpenCover.exists_mem
    ((η[H]).left (IsLocalRing.closedPoint K))
  let U : Over (Spec (.of K)) := Over.mk ((Scheme.Opens.ι V.1) ≫ H.hom)
  let i : U ⟶ H := Over.homMk (Scheme.Opens.ι V.1)
  have : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion (Scheme.Opens.ι V.1))
  have : Nonempty U.left := ⟨⟨_, hV⟩⟩
  have : IsAffine U.left := V.2
  have : IsAffine (U ⊗ U).left := inferInstanceAs (IsAffine (pullback U.hom U.hom))
  have : CompactSpace ↥(pullback G.hom g) :=
    (surjective_invMul_left hpt i).compactSpace (invMul i).left.continuous
  have : Surjective g :=
    ⟨fun x ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  exact (pullback.fst G.hom g).surjective.compactSpace (pullback.fst G.hom g).continuous

end AlgebraicGeometry

end
