/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FiniteFlatAffine/PolynomialDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.FlatInvariants
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.InvariantBaseChange
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.InvariantNorm
import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.IdempotentRank
import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.PolynomialBaseChange
import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.TensorPushout

/-!
# Polynomial descent for invariant functions of a finite locally free affine groupoid

Let `G` be a groupoid scheme with affine object and arrow schemes and with finite locally free
source and target, let `C` be its ring of invariant functions and let `C'` be any `C`-algebra.
An invariant function `f` of the base-changed groupoid then satisfies a monic polynomial with
coefficients in `C'`: a positive power of its linear polynomial `X - f` is the image of a
polynomial over `C'`.

## Main results

* `AlgebraicGeometry.GroupoidScheme.exists_polynomial_map_eq_pow_X_sub_C`: a positive power of
  the linear polynomial of an invariant function after base change comes from the new base
  ring.

## References

* [Stacks Project, Tag 03BK](https://stacks.math.columbia.edu/tag/03BK)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DCAG.Groupoids DCAG.Morphisms
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-! ### The rank along the groupoid -/

/-- The rank of the arrow ring over the object ring agrees at the source and the target of a point
of the arrow scheme. -/
private theorem rankAtStalk_comap_sourceMap {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsFiniteLocallyFree G.source.left]
    (q : PrimeSpectrum Γ(G.arrows.left, ⊤)) :
    letI := (sourceMap G).toAlgebra
    Module.rankAtStalk Γ(G.arrows.left, ⊤) (q.comap (sourceMap G)) =
      Module.rankAtStalk Γ(G.arrows.left, ⊤) (q.comap (targetMap G)) := by
  let := (sourceMap G).toAlgebra
  obtain ⟨_, _⟩ := finite_projective_sourceMap G
  let := (pullback.snd G.source G.target).left.appTop.hom.toAlgebra
  exact (ProjectiveDeterminant.rankAtStalk_of_isPushout _ _
    (composition_source_isPushout G) q).symm.trans
      (ProjectiveDeterminant.rankAtStalk_of_isPushout _ _ (composables_isPushout G) q)

/-- The rank decomposition of the arrow ring over the object ring is cut out by invariant
idempotents, and all ranks are positive. -/
private theorem exists_invariant_idempotent_rank_decomposition {S : Scheme.{u}}
    (G : GroupoidScheme S) [IsAffine G.objects.left] [IsFiniteLocallyFree G.source.left] :
    letI := (sourceMap G).toAlgebra
    ∃ (ι : Type) (_ : Fintype ι) (rank : ι → ℕ) (e : ι → invariantRing G),
      ∑ i, e i = 1 ∧ (∀ i, IsIdempotentElem (e i)) ∧ (∀ i, 0 < rank i) ∧
      ∀ (i : ι) (p : PrimeSpectrum Γ(G.objects.left, ⊤)), (e i).1 ∉ p.asIdeal ↔
        Module.rankAtStalk Γ(G.arrows.left, ⊤) p = rank i := by
  let := (sourceMap G).toAlgebra
  obtain ⟨_, _⟩ := finite_projective_sourceMap G
  obtain ⟨ι, _, rank, e, hsum, hid, hchar, hrange⟩ :=
    Module.exists_idempotent_rankAtStalk_decomposition (R := Γ(G.objects.left, ⊤))
      (M := Γ(G.arrows.left, ⊤))
  have hinv (i : ι) : sourceMap G (e i) = targetMap G (e i) := by
    refine PrimeSpectrum.basicOpen_injOn_isIdempotentElem ((hid i).map (sourceMap G))
      ((hid i).map (targetMap G)) (TopologicalSpace.Opens.ext (Set.ext fun q ↦ ?_))
    change e i ∉ (q.comap (sourceMap G)).asIdeal ↔ e i ∉ (q.comap (targetMap G)).asIdeal
    rw [hchar, hchar, rankAtStalk_comap_sourceMap]
  let ε : Γ(G.arrows.left, ⊤) →ₐ[Γ(G.objects.left, ⊤)] Γ(G.objects.left, ⊤) :=
    { G.identity.left.appTop.hom with
      commutes' := RingHom.congr_fun
        (appTop_comp_of_section _ _ (identity_left_comp_source_left G)) }
  refine ⟨ι, inferInstance, rank, fun i ↦ ⟨e i, hinv i⟩, Subtype.ext (by simpa using hsum),
    fun i ↦ Subtype.ext (hid i), fun i ↦ ?_, hchar⟩
  obtain ⟨p, hp⟩ := hrange i
  exact hp ▸ Module.rankAtStalk_pos_of_algHom ε p

/-! ### Descent over a flat base -/

section FlatBase

variable {S : Scheme.{u}} {G : GroupoidScheme S} [IsAffine G.objects.left] [IsAffine G.arrows.left]
  [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
  {E : Type u} [CommRing E] [Algebra (invariantRing G) E] [Module.Flat (invariantRing G) E]
  (H : AffineInvariantBaseChange G E)

omit [IsAffine G.objects.left] [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
  [IsFiniteLocallyFree G.target.left] in
/-- Over a flat extension `E` of the invariant ring, the idempotents of the rank decomposition come
from `E`. -/
private theorem exists_idempotent_rank_decomposition_of_flat :
    letI := (sourceMap H.groupoid).toAlgebra
    ∃ (ι : Type) (_ : Fintype ι) (rank : ι → ℕ) (d : ι → E),
      ∑ i, d i = 1 ∧ (∀ i, IsIdempotentElem (d i)) ∧ (∀ i, 0 < rank i) ∧
      ∀ (i : ι) (p : PrimeSpectrum Γ(H.groupoid.objects.left, ⊤)),
        (H.canonicalMapToInvariantFunctions (d i)).1 ∉ p.asIdeal ↔
          Module.rankAtStalk Γ(H.groupoid.arrows.left, ⊤) p = rank i := by
  have : IsAffine H.groupoid.objects.left := IsAffine.of_isIso H.objectsIso.hom
  have : IsFiniteLocallyFree H.groupoid.source.left := H.source_isFiniteLocallyFree
  obtain ⟨ι, _, rank, e, hsum, hid, hpos, hchar⟩ :=
    exists_invariant_idempotent_rank_decomposition H.groupoid
  have hb := canonicalMapToInvariantFunctions_bijective_of_flat H
  choose d hd using fun i ↦ hb.2 (e i)
  exact ⟨ι, inferInstance, rank, d, hb.1 (by simpa only [map_sum, hd, map_one] using hsum),
    fun i ↦ hb.1 (by rw [map_mul, hd]; exact hid i), hpos, fun i p ↦ by rw [hd]; exact hchar i p⟩

omit [IsAffine G.objects.left] [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
  [IsFiniteLocallyFree G.target.left] in
/-- Over a flat extension `E` of the invariant ring, the norm along the source of a function pulled
back along the target comes from `E`. -/
private theorem exists_canonicalMap_eq_det_lmul_targetMap (x : Γ(H.groupoid.objects.left, ⊤)) :
    letI := (sourceMap H.groupoid).toAlgebra
    ∃ (_ : Module.Finite Γ(H.groupoid.objects.left, ⊤) Γ(H.groupoid.arrows.left, ⊤))
      (_ : Module.Projective Γ(H.groupoid.objects.left, ⊤) Γ(H.groupoid.arrows.left, ⊤)) (d : E),
      (H.canonicalMapToInvariantFunctions d).1 = ProjectiveDeterminant.det
        (Algebra.lmul Γ(H.groupoid.objects.left, ⊤) Γ(H.groupoid.arrows.left, ⊤)
          (targetMap H.groupoid x)) := by
  have : IsAffine H.groupoid.objects.left := IsAffine.of_isIso H.objectsIso.hom
  have : IsFiniteLocallyFree H.groupoid.source.left := H.source_isFiniteLocallyFree
  obtain ⟨hfin, hproj, hmem⟩ := det_lmul_targetMap_mem_invariantRing H.groupoid x
  obtain ⟨d, hd⟩ := (canonicalMapToInvariantFunctions_bijective_of_flat H).2 ⟨_, hmem⟩
  exact ⟨hfin, hproj, d, congrArg Subtype.val hd⟩

end FlatBase

/-! ### Changing the base of a base change -/

section ChangeBase

variable {S : Scheme.{u}} {G : GroupoidScheme S} {E E' : Type u} [CommRing E] [CommRing E']
  [Algebra (invariantRing G) E] [Algebra (invariantRing G) E'] (H : AffineInvariantBaseChange G E)
  (φ : E →ₐ[invariantRing G] E')

/-- The functions on the object scheme of the base change to `E`, mapped to `A ⊗[C] E'`. -/
private def objectRingMap :
    Γ(H.groupoid.objects.left, ⊤) →+* objectRingBaseChange G E' :=
  (Algebra.TensorProduct.map (AlgHom.id (invariantRing G) Γ(G.objects.left, ⊤)) φ).toRingHom.comp
    H.objectRingEquiv.toRingHom

/-- The functions on the arrow scheme of the base change to `E`, mapped to `B ⊗[C] E'`. -/
private def arrowRingMap :
    Γ(H.groupoid.arrows.left, ⊤) →+* arrowRingBaseChange G E' :=
  letI := invariantRingAlgebraArrow G
  (Algebra.TensorProduct.map (AlgHom.id (invariantRing G) Γ(G.arrows.left, ⊤)) φ).toRingHom.comp
    H.arrowRingEquiv.toRingHom

private theorem objectRingMap_canonicalMap (d : E) :
    objectRingMap H φ (H.canonicalMapToInvariantFunctions d).1 =
      Algebra.TensorProduct.includeRight (φ d) := by
  change Algebra.TensorProduct.map _ φ (H.objectRingEquiv _) = _
  rw [H.objectRingEquiv_canonicalMapToInvariantFunctions]
  simp

private theorem arrowRingMap_targetMap (x : Γ(H.groupoid.objects.left, ⊤)) :
    letI := invariantRingAlgebraArrow G
    arrowRingMap H φ (targetMap H.groupoid x) =
      Algebra.TensorProduct.map (targetAlgHom G) (AlgHom.id (invariantRing G) E')
        (objectRingMap H φ x) := by
  let := invariantRingAlgebraArrow G
  refine (congrArg _ (H.arrowRingEquiv_targetMap x)).trans ?_
  exact DFunLike.congr_fun
    (Algebra.TensorProduct.map_id_comp_map_eq_map_comp_map_id (targetAlgHom G) φ).symm
    (H.objectRingEquiv x)

private theorem isPushout_objectRingMap :
    letI := invariantRingAlgebraArrow G
    CategoryTheory.IsPushout (CommRingCat.ofHom (sourceMap H.groupoid))
      (CommRingCat.ofHom (objectRingMap H φ)) (CommRingCat.ofHom (arrowRingMap H φ))
      (CommRingCat.ofHom (Algebra.TensorProduct.map (sourceAlgHom G)
        (AlgHom.id (invariantRing G) E')).toRingHom) := by
  let := invariantRingAlgebraArrow G
  exact H.isPushout_sourceMap.paste_vert (Algebra.TensorProduct.isPushout_map (sourceAlgHom G) φ)

end ChangeBase

/-- Let `E` be a flat extension of the invariant ring `C` and let `E → E'` be a map of `C`-algebras.
If the image in `A ⊗[C] E'` of an element of `A ⊗[C] E` is invariant, then a positive power of it
comes from `E`. -/
private theorem exists_includeRight_eq_pow {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left]
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    {E E' : Type u} [CommRing E] [CommRing E'] [Algebra (invariantRing G) E]
    [Algebra (invariantRing G) E'] [Module.Flat (invariantRing G) E]
    (φ : E →ₐ[invariantRing G] E') (x : objectRingBaseChange G E) {x' : objectRingBaseChange G E'}
    (hx : Algebra.TensorProduct.map (AlgHom.id (invariantRing G) _) φ x = x')
    (hinv : letI := invariantRingAlgebraArrow G
      Algebra.TensorProduct.map (sourceAlgHom G) (AlgHom.id (invariantRing G) E') x' =
        Algebra.TensorProduct.map (targetAlgHom G) (AlgHom.id (invariantRing G) E') x') :
    ∃ (n : ℕ) (_ : 0 < n) (q : E), Algebra.TensorProduct.includeRight (φ q) = x' ^ n := by
  let := invariantRingAlgebraArrow G
  obtain ⟨H⟩ := exists_affineInvariantBaseChange G E
  let := (sourceMap H.groupoid).toAlgebra
  let : Algebra (objectRingBaseChange G E') (arrowRingBaseChange G E') :=
    (Algebra.TensorProduct.map (sourceAlgHom G)
      (AlgHom.id (invariantRing G) E')).toRingHom.toAlgebra
  obtain ⟨_, _, p, hp⟩ :=
    exists_canonicalMap_eq_det_lmul_targetMap H (H.objectRingEquiv.symm x)
  obtain ⟨ι, _, r, d, hsum, hid, hr, hrank⟩ := exists_idempotent_rank_decomposition_of_flat H
  have hsq := isPushout_objectRingMap H φ
  obtain ⟨_, _⟩ := ProjectiveDeterminant.finite_and_projective_of_isPushout _ _ hsq
  have hobj : objectRingMap H φ (H.objectRingEquiv.symm x) = x' := by simp [objectRingMap, hx]
  have harr : arrowRingMap H φ (targetMap H.groupoid (H.objectRingEquiv.symm x)) =
      algebraMap _ _ x' := by
    rw [arrowRingMap_targetMap, hobj]
    exact hinv.symm
  have hnorm := objectRingMap_canonicalMap H φ p
  rw [hp, ProjectiveDeterminant.map_det_lmul_of_isPushout _ _ hsq, harr] at hnorm
  refine RingHom.exists_pow_eq_map_of_idempotents
    ((Algebra.TensorProduct.includeRight : E' →ₐ[invariantRing G] _).toRingHom.comp φ.toRingHom)
    x' r d p hsum hid hr fun i ↦ ?_
  refine (congrArg (_ * ·) hnorm.symm).trans
    (ProjectiveDeterminant.idempotent_mul_det_lmul_algebraMap ((hid i).map _) _ (fun q hq ↦ ?_) x')
  rw [ProjectiveDeterminant.rankAtStalk_of_isPushout _ _ hsq]
  refine (hrank i _).1 fun h ↦ hq ?_
  exact (objectRingMap_canonicalMap H φ (d i)) ▸ h

/-! ### Linear polynomials in the base-changed object ring -/

/-- The embedding of the polynomials over the invariant functions of a base change along `D`
into the object ring base-changed along `D[X]`. -/
private def invariantPolynomialEmbedding {S : Scheme.{u}} {G : GroupoidScheme S} {D : Type u}
    [CommRing D] [Algebra (invariantRing G) D] (GD : AffineInvariantBaseChange G D) :
    Polynomial GD.invariantFunctions →+* objectRingBaseChange G (Polynomial D) :=
  (Algebra.TensorProduct.polynomialRight (invariantRing G) Γ(G.objects.left, ⊤) D).toRingHom.comp
    (Polynomial.mapRingHom (GD.objectRingEquiv.toRingHom.comp
      (invariantRing GD.groupoid).subtype))

private theorem invariantPolynomialEmbedding_injective {S : Scheme.{u}} {G : GroupoidScheme S}
    {D : Type u} [CommRing D] [Algebra (invariantRing G) D]
    (GD : AffineInvariantBaseChange G D) :
    Function.Injective (invariantPolynomialEmbedding GD) :=
  (Algebra.TensorProduct.polynomialRight (invariantRing G) Γ(G.objects.left, ⊤) D).injective.comp
    (Polynomial.map_injective _ (GD.objectRingEquiv.injective.comp Subtype.val_injective))

private theorem invariantPolynomialEmbedding_map {S : Scheme.{u}} {G : GroupoidScheme S}
    {D : Type u} [CommRing D] [Algebra (invariantRing G) D]
    (GD : AffineInvariantBaseChange G D) (p : Polynomial D) :
    invariantPolynomialEmbedding GD (p.map GD.canonicalMapToInvariantFunctions) =
      Algebra.TensorProduct.includeRight p := by
  have hcoeff : (GD.objectRingEquiv.toRingHom.comp
        (invariantRing GD.groupoid).subtype).comp GD.canonicalMapToInvariantFunctions =
      (Algebra.TensorProduct.includeRight :
        D →ₐ[invariantRing G] objectRingBaseChange G D).toRingHom :=
    RingHom.ext fun d ↦ GD.objectRingEquiv_canonicalMapToInvariantFunctions d
  change (Algebra.TensorProduct.polynomialRight (invariantRing G) Γ(G.objects.left, ⊤) D)
    ((p.map GD.canonicalMapToInvariantFunctions).map
      (GD.objectRingEquiv.toRingHom.comp (invariantRing GD.groupoid).subtype)) = _
  rw [Polynomial.map_map, hcoeff, Algebra.TensorProduct.polynomialRight_map_includeRight]

private theorem invariantPolynomialEmbedding_X_sub_C {S : Scheme.{u}} {G : GroupoidScheme S}
    {D : Type u} [CommRing D] [Algebra (invariantRing G) D]
    (GD : AffineInvariantBaseChange G D) (f : GD.invariantFunctions) :
    invariantPolynomialEmbedding GD (Polynomial.X - Polynomial.C f) =
      Algebra.TensorProduct.includeRight (Polynomial.X : Polynomial D) -
        Algebra.TensorProduct.map (AlgHom.id (invariantRing G) Γ(G.objects.left, ⊤))
          Polynomial.CAlgHom (GD.objectRingEquiv f.val) := by
  simp [invariantPolynomialEmbedding]

/-- A relation between the two scalar extensions of an element of the object ring base-changed
along `E` persists after extending the coefficients to polynomials and subtracting the
variable. -/
private theorem map_sub_includeRight_X_eq {R A B E : Type u} [CommRing R] [CommRing A]
    [CommRing B] [CommRing E] [Algebra R A] [Algebra R B] [Algebra R E] (s t : A →ₐ[R] B)
    (x : A ⊗[R] E)
    (hx : Algebra.TensorProduct.map s (AlgHom.id R E) x =
      Algebra.TensorProduct.map t (AlgHom.id R E) x) :
    Algebra.TensorProduct.map s (AlgHom.id R (Polynomial E))
        (Algebra.TensorProduct.includeRight (Polynomial.X : Polynomial E) -
          Algebra.TensorProduct.map (AlgHom.id R A) Polynomial.CAlgHom x) =
      Algebra.TensorProduct.map t (AlgHom.id R (Polynomial E))
        (Algebra.TensorProduct.includeRight (Polynomial.X : Polynomial E) -
          Algebra.TensorProduct.map (AlgHom.id R A) Polynomial.CAlgHom x) := by
  have hs := congrArg (fun k : A ⊗[R] E →ₐ[R] B ⊗[R] Polynomial E ↦ k x)
    (Algebra.TensorProduct.map_id_comp_map_eq_map_comp_map_id s
      (Polynomial.CAlgHom : E →ₐ[R] Polynomial E))
  have ht := congrArg (fun k : A ⊗[R] E →ₐ[R] B ⊗[R] Polynomial E ↦ k x)
    (Algebra.TensorProduct.map_id_comp_map_eq_map_comp_map_id t
      (Polynomial.CAlgHom : E →ₐ[R] Polynomial E))
  dsimp only [AlgHom.comp_apply] at hs ht
  simp only [map_sub, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
    map_one, AlgHom.id_apply]
  rw [hs, ht, hx]

/-- The lifted linear polynomial maps to the linear polynomial of the given invariant
function. -/
private theorem map_mapAlgHom_sub_eq_invariantPolynomialEmbedding {S : Scheme.{u}}
    {G : GroupoidScheme S} {C' D : Type u} [CommRing C'] [CommRing D]
    [Algebra (invariantRing G) C'] [Algebra (invariantRing G) D]
    (G' : AffineInvariantBaseChange G C') (f : G'.invariantFunctions)
    (φ : D →ₐ[invariantRing G] C') (g : objectRingBaseChange G D)
    (hg : Algebra.TensorProduct.map (AlgHom.id (invariantRing G) Γ(G.objects.left, ⊤)) φ g =
      G'.objectRingEquiv f.val) :
    Algebra.TensorProduct.map (AlgHom.id (invariantRing G) Γ(G.objects.left, ⊤))
        (Polynomial.mapAlgHom φ)
        (Algebra.TensorProduct.includeRight (Polynomial.X : Polynomial D) -
          Algebra.TensorProduct.map (AlgHom.id (invariantRing G) Γ(G.objects.left, ⊤))
            Polynomial.CAlgHom g) =
      invariantPolynomialEmbedding G' (Polynomial.X - Polynomial.C f) := by
  rw [map_sub, Algebra.TensorProduct.map_id_mapAlgHom_comp_map_id_CAlgHom, hg,
    invariantPolynomialEmbedding_X_sub_C]
  congr 1
  simp

/-- The linear polynomial of an invariant function is itself invariant for the two scalar
extensions of the source and the target map. -/
private theorem map_sourceAlgHom_invariantPolynomialEmbedding {S : Scheme.{u}}
    {G : GroupoidScheme S} {C' : Type u} [CommRing C'] [Algebra (invariantRing G) C']
    (G' : AffineInvariantBaseChange G C') (f : G'.invariantFunctions) :
    letI := invariantRingAlgebraArrow G
    Algebra.TensorProduct.map (sourceAlgHom G) (AlgHom.id (invariantRing G) (Polynomial C'))
        (invariantPolynomialEmbedding G' (Polynomial.X - Polynomial.C f)) =
      Algebra.TensorProduct.map (targetAlgHom G) (AlgHom.id (invariantRing G) (Polynomial C'))
        (invariantPolynomialEmbedding G' (Polynomial.X - Polynomial.C f)) := by
  let := invariantRingAlgebraArrow G
  rw [invariantPolynomialEmbedding_X_sub_C]
  refine map_sub_includeRight_X_eq (sourceAlgHom G) (targetAlgHom G) _ ?_
  rw [← G'.arrowRingEquiv_sourceMap, ← G'.arrowRingEquiv_targetMap, f.property]

/-! ### Polynomial descent -/

/-- A positive power of the linear polynomial of an invariant function after base change comes
from the new base ring. -/
@[stacks 03BK "polynomial_descent"]
theorem exists_polynomial_map_eq_pow_X_sub_C {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left]
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    {C' : Type u} [CommRing C'] [Algebra (invariantRing G) C']
    (G' : AffineInvariantBaseChange G C') (f : G'.invariantFunctions) :
    ∃ (n : ℕ) (_hn : 0 < n) (P : Polynomial C'),
      P.map G'.canonicalMapToInvariantFunctions = (Polynomial.X - Polynomial.C f) ^ n := by
  let D := MvPolynomial C' (invariantRing G)
  let φ : D →ₐ[invariantRing G] C' := MvPolynomial.aeval id
  have hφ : Function.Surjective φ := fun a ↦ ⟨MvPolynomial.X a, MvPolynomial.aeval_X _ _⟩
  have : Module.Flat (invariantRing G) (Polynomial D) := Module.Flat.trans _ D _
  obtain ⟨g, hg⟩ := Algebra.TensorProduct.map_surjective
    (f := AlgHom.id (invariantRing G) Γ(G.objects.left, ⊤)) (g := φ)
    Function.surjective_id hφ (G'.objectRingEquiv f.val)
  obtain ⟨n, hn, q, hq⟩ := exists_includeRight_eq_pow G (Polynomial.mapAlgHom φ) _
    (map_mapAlgHom_sub_eq_invariantPolynomialEmbedding G' f φ g hg)
    (map_sourceAlgHom_invariantPolynomialEmbedding G' f)
  exact ⟨n, hn, Polynomial.mapAlgHom φ q, invariantPolynomialEmbedding_injective G'
    (by rw [map_pow, ← hq, invariantPolynomialEmbedding_map])⟩

end AlgebraicGeometry.GroupoidScheme

end

end
