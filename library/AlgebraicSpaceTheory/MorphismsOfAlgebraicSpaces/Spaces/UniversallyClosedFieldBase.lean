/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/UniversallyClosedFieldBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointTopologyEtaleOpen
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.SpecializingSurjection

/-!
# Universally closed morphisms to the spectrum of a field

Let `W ⟶ V` be a universally closed morphism from an algebraic space to a scheme with one point.
Then `|W|` is quasi-compact. The proof is that of Mathlib's
`AlgebraicGeometry.compactSpace_of_universallyClosed`.

## References

* [Stacks Project, Tag 04XW](https://stacks.math.columbia.edu/tag/04XW)
* [Stacks Project, Tag 04XU](https://stacks.math.columbia.edu/tag/04XU)
* [Stacks Project, Tag 000R](https://stacks.math.columbia.edu/tag/000R)
* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
* [Stacks Project, Tag 03HI](https://stacks.math.columbia.edu/tag/03HI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Polynomial rings -/

/-- The spectrum of the polynomial ring `K[a_i ; i ∈ I]` lies in the site if the spectrum of `K`
does and `I` is smaller than the bound of the site. -/
theorem contains_Spec_mvPolynomial {I K : Type u} [CommRing K]
    (hK : B.Contains (Spec (CommRingCat.of K))) (hI : #I < B.cutoff) :
    B.Contains (Spec (CommRingCat.of (MvPolynomial I K))) := by
  have hK' : max ℵ₀ #K < B.cutoff := (Scheme.size_Spec (CommRingCat.of K)).symm.trans_lt hK
  exact (Scheme.size_Spec (CommRingCat.of (MvPolynomial I K))).trans_lt <|
    (max_le_max le_rfl MvPolynomial.cardinalMk_le_max).trans_lt <| max_lt B.aleph0_lt_cutoff
      (max_lt (max_lt ((le_max_right ℵ₀ _).trans_lt hK') hI) B.aleph0_lt_cutoff)

/-! ### Quasi-compact open coverings -/

/-- The points of an algebraic space are covered by a family of quasi-compact open subsets whose
index set is smaller than the bound of the site. -/
theorem exists_isCompact_isOpen_cover_points
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F) :
    ∃ (I : Type u) (O : I → Set (points B S hS F)), #I < B.cutoff ∧
      (∀ i, IsOpen (O i)) ∧ (∀ i, IsCompact (O i)) ∧ ⋃ i, O i = Set.univ := by
  obtain ⟨U, f, hsurj, hetale⟩ := hF.exists_atlas
  let X : Scheme.{u} := (BigFppfOver.toScheme B S hS).obj U
  let e := schemePointsHomeomorph B S hS U
  refine ⟨X.affineOpens,
    fun i ↦ pointsMap B S hS (yoneda.obj U) f '' (e ⁻¹' (i.1 : Set X)),
    (Scheme.mk_affineOpens_le_size X).trans_lt U.left.2,
    fun i ↦ isOpenMap_pointsMap_of_presheafEtale B S hS f hetale _
      (i.1.2.preimage e.continuous),
    fun i ↦ (e.isCompact_preimage.mpr i.2.isCompact).image (continuous_pointsMap B S hS f),
    Set.eq_univ_of_univ_subset fun y _ ↦ ?_⟩
  obtain ⟨w, rfl⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS F hF U f).1 hsurj y
  refine Set.mem_iUnion.2 ⟨⟨(X.affineCover.f (X.affineCover.idx (e w))).opensRange,
    isAffineOpen_opensRange _⟩, ⟨w, ?_, rfl⟩⟩
  simpa using X.affineCover.covers (e w)

/-! ### Bases with one point -/

/-- Let `t` be a point of `D(g)` in the spectrum of a polynomial ring. Then `D(g)` has a point
outside `D(a_i)` for each variable `a_i` that does not occur in `g`. -/
theorem exists_mem_basicOpen_forall_notMem_basicOpen_X {I K : Type*} [CommRing K]
    (t : PrimeSpectrum (MvPolynomial I K)) (g : MvPolynomial I K)
    (hg : t ∈ _root_.PrimeSpectrum.basicOpen g) :
    ∃ t' : PrimeSpectrum (MvPolynomial I K), t' ∈ _root_.PrimeSpectrum.basicOpen g ∧
      ∀ i ∉ g.vars, t' ∉ _root_.PrimeSpectrum.basicOpen (MvPolynomial.X i) := by
  classical
  let φ : MvPolynomial I K →+* MvPolynomial I K :=
    (MvPolynomial.aeval fun i : I ↦ if i ∈ g.vars then MvPolynomial.X i else 0).toRingHom
  refine ⟨_root_.PrimeSpectrum.comap φ t, ?_, fun i hi ↦ ?_⟩
  · rw [_root_.PrimeSpectrum.mem_basicOpen]
    change φ g ∉ t.asIdeal
    rwa [show φ g = g from MvPolynomial.aeval_ite_mem_eq_self g subset_rfl]
  · rw [_root_.PrimeSpectrum.mem_basicOpen, not_not]
    change φ (MvPolynomial.X i) ∈ t.asIdeal
    simp [φ, hi]

/-- Let `Z` be a closed subset of the spectrum of `K[a_i ; i ∈ I]` that contains no point at which
all `a_i` are invertible. Then there are a finite subset `s` of `I` and a point outside `Z` at which
`a_i` vanishes for each `i` not in `s`. -/
private theorem exists_finset_notMem_basicOpen_X {I K : Type u} [Field K]
    {Z : Set (PrimeSpectrum (MvPolynomial I K))} (hZ : _root_.IsClosed Z)
    (h : ∀ t, (∀ i, t ∈ _root_.PrimeSpectrum.basicOpen (MvPolynomial.X i)) → t ∉ Z) :
    ∃ (s : Finset I) (t : PrimeSpectrum (MvPolynomial I K)), t ∉ Z ∧
      ∀ i ∉ s, t ∉ _root_.PrimeSpectrum.basicOpen (MvPolynomial.X i) := by
  let ψ : MvPolynomial I K →ₐ[K] K := MvPolynomial.aeval (fun _ ↦ 1)
  let t : PrimeSpectrum (MvPolynomial I K) := PrimeSpectrum.comap ψ.toRingHom ⊥
  have ht (i : I) : t ∈ _root_.PrimeSpectrum.basicOpen (MvPolynomial.X i) :=
    show ψ (.X i) ≠ 0 by simp [ψ]
  obtain ⟨_, ⟨g, rfl⟩, hg, hgZ⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    _root_.PrimeSpectrum.isBasis_basic_opens (U := ⟨Zᶜ, hZ.isOpen_compl⟩) (h t ht)
  obtain ⟨t', ht', hX⟩ := exists_mem_basicOpen_forall_notMem_basicOpen_X t g hg
  exact ⟨g.vars, t', hgZ ht', hX⟩

/-- Let `h : W ⟶ V` be universally closed, where `V` has one point, and let `P i ⊆ |T|` and
`O i ⊆ |W|` be families of open subsets, where `T` is a scheme over `V`. The points `t` for which
the `O i` with `t ∈ P i` do not cover `|W|` form a closed subset of `|T|`. -/
private theorem isClosed_setOf_exists_forall_notMem {T V : BigFppfOver B S hS}
    (hV : Subsingleton (points B S hS (yoneda.obj V))) (q : T ⟶ V)
    {W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (h : W ⟶ yoneda.obj V)
    (hh : UniversallyClosed B S hS h) {I : Type*} (P : I → Set (points B S hS (yoneda.obj T)))
    (O : I → Set (points B S hS W)) (hP : ∀ i, IsOpen (P i)) (hO : ∀ i, IsOpen (O i)) :
    _root_.IsClosed {t | ∃ x, ∀ i, t ∈ P i → x ∉ O i} := by
  let a := pullback.fst (yoneda.map q) h
  let b := pullback.snd (yoneda.map q) h
  have ha : IsClosedMap (pointsMap B S hS _ a) :=
    hh (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T) (yoneda.map q)
  have hZ : _root_.IsClosed
      (⋃ i, pointsMap B S hS _ a ⁻¹' P i ∩ pointsMap B S hS _ b ⁻¹' O i)ᶜ :=
    (isOpen_iUnion fun i ↦ ((hP i).preimage (continuous_pointsMap B S hS a)).inter
      ((hO i).preimage (continuous_pointsMap B S hS b))).isClosed_compl
  convert ha _ hZ using 1
  ext t
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨z, rfl, rfl⟩ := exists_points_of_isPullback B S hS
      (IsPullback.of_hasPullback (yoneda.map q) h) t x (Subsingleton.elim _ _)
    exact ⟨z, by simpa using hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨pointsMap B S hS _ b z, by simpa using hz⟩

/-- Let `W ⟶ V` be a universally closed morphism from an algebraic space to a scheme with one point,
to which the spectrum of a field maps. Then `|W|` is quasi-compact. -/
theorem compactSpace_points_of_universallyClosed_of_subsingleton_base
    (V : BigFppfOver B S hS) (K : Type u) [Field K]
    (hK : B.Contains (Spec (CommRingCat.of K)))
    (c : Spec (CommRingCat.of K) ⟶ (BigFppfOver.toScheme B S hS).obj V)
    (hVsub : Subsingleton (points B S hS (yoneda.obj V)))
    {W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hW : IsAlgebraicSpace B S hS W)
    (h : W ⟶ yoneda.obj V)
    (hh : UniversallyClosed B S hS h) :
    CompactSpace (points B S hS W) := by
  obtain ⟨I, O, hI, hO, hOc, hcover⟩ := exists_isCompact_isOpen_cover_points B S hS hW
  let a : B.inclusion.obj (B.obj (contains_Spec_mvPolynomial B hK hI)) ⟶
      B.inclusion.obj V.left :=
    Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := K) (σ := I))) ≫ c
  let T : BigFppfOver B S hS := Over.mk ((B.inclusion.preimage a) ≫ V.hom)
  let q : T ⟶ V := Over.homMk (B.inclusion.preimage a)
  let e := schemePointsHomeomorph B S hS T
  let D (i : I) : ((BigFppfOver.toScheme B S hS).obj T).Opens :=
    _root_.PrimeSpectrum.basicOpen (MvPolynomial.X i)
  let Z : Set (PrimeSpectrum (MvPolynomial I K)) := e '' {t | ∃ x, ∀ i, e t ∈ D i → x ∉ O i}
  have hZ : _root_.IsClosed Z := e.isClosedMap _
    (isClosed_setOf_exists_forall_notMem B S hS hVsub q h hh (fun i ↦ e ⁻¹' D i) O
      (fun i ↦ (D i).2.preimage e.continuous) hO)
  obtain ⟨s, t, ht, hs⟩ := exists_finset_notMem_basicOpen_X hZ (by
    rintro _ hD ⟨t, ⟨x, hx⟩, rfl⟩
    obtain ⟨i, hi⟩ := Set.iUnion_eq_univ_iff.1 hcover x
    exact hx i (hD i) hi)
  suffices hs : ⋃ i ∈ s, O i = Set.univ from ⟨hs ▸ s.isCompact_biUnion fun i _ ↦ hOc i⟩
  refine Set.iUnion₂_eq_univ_iff.2 fun x ↦ ?_
  by_contra hx
  refine ht ⟨e.symm t, ⟨x, fun i hi hxi ↦ hs i (fun his ↦ hx ⟨i, his, hxi⟩) ?_⟩,
    e.apply_symm_apply t⟩
  exact (congrArg (· ∈ D i) (e.apply_symm_apply t)).mp hi

end AlgebraicGeometry.Space

end
