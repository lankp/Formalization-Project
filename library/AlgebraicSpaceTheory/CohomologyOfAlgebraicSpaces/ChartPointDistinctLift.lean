/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/ChartPointDistinctLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.DiagonalComplementDistinct
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.FieldExtensionDescent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.SelfProdPresheafLift

/-!
# Distinct lifts of a field-valued point and the complement of the diagonals

## Main results

* `AlgebraicGeometry.Space.SpacesEtale.exists_comp_diagonalComplementProj_eq`: `n + 1` distinct
  `K`-points of a separated étale chart over one `K`-point of `X` are the projections of a `K`-point
  of the complement of the diagonals.

## References

* [Stacks Project, Tag 03BU](https://stacks.math.columbia.edu/tag/03BU)
* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Extensions of fields -/

/-- A morphism between spectra of fields is quasi-compact, surjective and flat. -/
theorem quasiCompact_surjective_flat_of_fieldSpecHom {Om K : Type u} [Field Om] [Field K]
    (g : Spec (CommRingCat.of Om) ⟶ Spec (CommRingCat.of K)) :
    QuasiCompact g ∧ Surjective g ∧ Flat g := by
  have hpre : Spec.map (Spec.fullyFaithful.preimage g).unop = g :=
    Spec.fullyFaithful.map_preimage _
  set φ : CommRingCat.of K ⟶ CommRingCat.of Om := (Spec.fullyFaithful.preimage g).unop with hφ
  let : Algebra K Om := (CommRingCat.Hom.hom φ).toAlgebra
  have hff : (CommRingCat.Hom.hom φ).FaithfullyFlat :=
    Module.FaithfullyFlat.instOfNontrivialOfFree K Om
  obtain ⟨hflat, hsurj⟩ := (AlgebraicGeometry.flat_and_surjective_SpecMap_iff φ).2 hff
  refine ⟨?_, ?_, ?_⟩ <;> rw [← hpre]
  · infer_instance
  · exact hsurj
  · exact hflat

/-- Two morphisms from the spectrum of a field that agree after an extension of the field are equal.
-/
theorem eq_of_comp_eq_fieldSpecSite {Om K : Type u} [Field Om] [Field K]
    (hOm : B.Contains (Spec (CommRingCat.of Om))) (hK : B.Contains (Spec (CommRingCat.of K)))
    (bOm : Spec (CommRingCat.of Om) ⟶ S) (bK : Spec (CommRingCat.of K) ⟶ S)
    (ε : siteObject B S hS hOm bOm ⟶ siteObject B S hS hK bK)
    {Z : BigFppfOver B S hS} (a a' : siteObject B S hS hK bK ⟶ Z)
    (h : ε ≫ a = ε ≫ a') : a = a' := by
  obtain ⟨hqc, hsurj, hflat⟩ :=
    quasiCompact_surjective_flat_of_fieldSpecHom (Om := Om) (K := K)
      ((BigFppfOver.toScheme B S hS).map ε)
  exact eq_of_comp_eq_of_flat_surjective_quasiCompact B S hS ε hqc hsurj hflat a a' h

namespace SpacesEtale

/-- Let `a` be a `K`-point of `G` whose point is in the image of `d : F ⟶ G`. After an extension of
`K`, the point `a` lifts to `F`. -/
theorem exists_fieldExtension_comp_eq {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {K : Type u} [Field K]
    (hK : B.Contains (Spec (CommRingCat.of K))) (b : Spec (CommRingCat.of K) ⟶ S)
    (a : yoneda.obj (siteObject B S hS hK b) ⟶ G) (d : F ⟶ G)
    (h : pointsMap B S hS _ a (fieldSpecPoint B S hS hK b) ∈ Set.range (pointsMap B S hS F d)) :
    ∃ (Om : Type u) (_ : Field Om) (hOm : B.Contains (Spec (CommRingCat.of Om)))
      (bOm : Spec (CommRingCat.of Om) ⟶ S)
      (ε : siteObject B S hS hOm bOm ⟶ siteObject B S hS hK b)
      (v : yoneda.obj (siteObject B S hS hOm bOm) ⟶ F), yoneda.map ε ≫ a = v ≫ d := by
  obtain ⟨y, hy⟩ := h
  induction y using Quot.ind with | _ q =>
  obtain ⟨r, ⟨δ, hδ⟩, ⟨ε, hε⟩⟩ := (FieldValuedPoint.class_eq_class_iff B S hS _
    (FieldValuedPoint.map B S hS _ d q) (FieldValuedPoint.map B S hS _ a
      ({ carrier := K, contained := hK, toBase := b, value := 𝟙 _ } :
        FieldValuedPoint B S hS (yoneda.obj (siteObject B S hS hK b))))).1 hy
  let ε' : r.siteObject ⟶ siteObject B S hS hK b := ε
  let δ' : r.siteObject ⟶ q.siteObject := δ
  have h₁ : yonedaEquiv (yoneda.map ε' ≫ a) = r.value :=
    (yonedaEquiv_naturality a ε').symm.trans hε
  have h₂ : yonedaEquiv (yonedaEquiv.symm (F.map δ'.op q.value) ≫ d) = r.value := by
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (NatTrans.naturality_apply d δ'.op q.value).trans hδ
  exact ⟨r.carrier, inferInstance, r.contained, r.toBase, ε', _,
    yonedaEquiv.injective (h₁.trans h₂.symm)⟩

variable (X : AlgebraicSpaces B S hS)

/-! ### The lift -/

/-- Let `f` be a `K`-point of the power `Wᵐ` over `X` with projections `w k`. If `w i ≠ w j`, then
the point of `f` is not on the diagonal of the factors `i` and `j`. -/
theorem notMem_collisionPoints_of_ne
    (W : BigFppfOver B S hS) (c : yoneda.obj W ⟶ X.obj) (hc : IsEtale B S hS c)
    (m : ℕ) {K : Type u} [Field K] (hK : B.Contains (Spec (CommRingCat.of K)))
    (b : Spec (CommRingCat.of K) ⟶ S)
    (w : Fin m → (siteObject B S hS hK b ⟶ W))
    (f : yoneda.obj (siteObject B S hS hK b) ⟶
      (underlying B S hS X (selfProd B S hS X (chartObj B S hS X W c hc) m)).obj)
    (hf : ∀ k, f ≫ ((toSpaces B S hS X).map
        (Pi.π (fun _ : Fin m ↦ chartObj B S hS X W c hc) k)).hom = yoneda.map (w k))
    {i j : Fin m} (hne : w i ≠ w j) :
    pointsMap B S hS _ f (fieldSpecPoint B S hS hK b) ∉
      collisionPoints B S hS X (chartObj B S hS X W c hc) m i j := by
  intro hmem
  rw [collisionPoints, Set.mem_preimage, ← pointsMap_comp_apply] at hmem
  obtain ⟨Om, _, hOm, bOm, ε, v, hv⟩ := exists_fieldExtension_comp_eq B S hS hK b _ _ hmem
  obtain ⟨hi, hj⟩ := (comp_projPair_eq_iff B S hS X (chartObj B S hS X W c hc) m i j
    (yoneda.map ε ≫ f) v).1 ((Category.assoc _ _ _).trans hv)
  refine hne (eq_of_comp_eq_fieldSpecSite B S hS hOm hK bOm b ε (w i) (w j)
    (yoneda.map_injective ?_))
  rw [Functor.map_comp, Functor.map_comp, ← hf i, ← hf j]
  exact ((Category.assoc _ _ _).symm.trans (hi.trans hj.symm)).trans (Category.assoc _ _ _)

/-- A `K`-point of the power `Wᵐ` over `X` with distinct projections lies in the complement of the
diagonals. -/
theorem mem_diagonalComplementPoints_of_injective
    (W : BigFppfOver B S hS) (c : yoneda.obj W ⟶ X.obj) (hc : IsEtale B S hS c)
    (m : ℕ) {K : Type u} [Field K] (hK : B.Contains (Spec (CommRingCat.of K)))
    (b : Spec (CommRingCat.of K) ⟶ S)
    (w : Fin m → (siteObject B S hS hK b ⟶ W)) (hinj : Function.Injective w)
    (f : yoneda.obj (siteObject B S hS hK b) ⟶
      (underlying B S hS X (selfProd B S hS X (chartObj B S hS X W c hc) m)).obj)
    (hf : ∀ k, f ≫ ((toSpaces B S hS X).map
        (Pi.π (fun _ : Fin m ↦ chartObj B S hS X W c hc) k)).hom = yoneda.map (w k))
    (y : points B S hS (yoneda.obj (siteObject B S hS hK b))) :
    pointsMap B S hS _ f y ∈
      diagonalComplementPoints B S hS X (chartObj B S hS X W c hc) m := by
  have hsub : Subsingleton (points B S hS (yoneda.obj (siteObject B S hS hK b))) :=
    subsingleton_points_yoneda_siteObject B S hS
      ({ carrier := K, contained := hK, toBase := b, value := 𝟙 _ } :
        FieldValuedPoint B S hS (yoneda.obj (siteObject B S hS hK b)))
  rw [Subsingleton.elim y (fieldSpecPoint B S hS hK b), mem_diagonalComplementPoints_iff]
  exact fun i j hij ↦
    notMem_collisionPoints_of_ne B S hS X W c hc m hK b w f hf (fun h ↦ hij (hinj h))

/-- Let `V` represent the complement of the diagonals in the `(m + 1)`-fold fibre product of the
chart `W` over `X`. Every family of `m + 1` distinct `K`-points of `W` over one `K`-point of `X`
consists of the projections of a `K`-point of `V`. -/
theorem exists_comp_diagonalComplementProj_eq
    (W : BigFppfOver B S hS) (c : yoneda.obj W ⟶ X.obj) (hc : IsEtale B S hS c)
    (hsep : IsSeparated B S hS c) (m : ℕ) (V : BigFppfOver B S hS)
    (e : yoneda.obj V ≅ (underlying B S hS X
      (diagonalComplement B S hS X (chartObj B S hS X W c hc) (m + 1) hsep)).obj)
    {K : Type u} [Field K] (hK : B.Contains (Spec (CommRingCat.of K)))
    (b : Spec (CommRingCat.of K) ⟶ S)
    (w : Fin (m + 1) → (siteObject B S hS hK b ⟶ W)) (hinj : Function.Injective w)
    (hover : ∀ k, yoneda.map (w k) ≫ c = yoneda.map (w 0) ≫ c) :
    ∃ t₀ : siteObject B S hS hK b ⟶ V,
      ∀ k, t₀ ≫ diagonalComplementProj B S hS X W c hc hsep (m + 1) V e k = w k := by
  obtain ⟨f, hf, -⟩ := exists_lift_underlying_selfProd B S hS X (chartObj B S hS X W c hc)
    (F := yoneda.obj (siteObject B S hS hK b)) (yoneda.map (w 0) ≫ c) m
    (fun k ↦ yoneda.map (w k)) hover
  have hle : Subfunctor.range f ≤
      (diagonalComplementSubspace B S hS X (chartObj B S hS X W c hc) (m + 1) hsep).1 :=
    range_le_openSubspaceOfPoints B S hS f _
      (mem_diagonalComplementPoints_of_injective B S hS X W c hc (m + 1) hK b w hinj f hf)
  let lf : yoneda.obj (siteObject B S hS hK b) ⟶ (underlying B S hS X
      (diagonalComplement B S hS X (chartObj B S hS X W c hc) (m + 1) hsep)).obj :=
    Subfunctor.lift f hle
  have hlfι : lf ≫ ((toSpaces B S hS X).map
      (diagonalComplementι B S hS X (chartObj B S hS X W c hc) (m + 1) hsep)).hom = f :=
    Subfunctor.lift_ι f hle
  refine ⟨yoneda.preimage (lf ≫ e.inv), fun k ↦ ?_⟩
  refine yoneda.map_injective ?_
  have hπ : ((toSpaces B S hS X).map (diagonalComplementπ B S hS X
        (chartObj B S hS X W c hc) (m + 1) hsep k)).hom =
      ((toSpaces B S hS X).map
        (diagonalComplementι B S hS X (chartObj B S hS X W c hc) (m + 1) hsep)).hom ≫
      ((toSpaces B S hS X).map
        (Pi.π (fun _ : Fin (m + 1) ↦ chartObj B S hS X W c hc) k)).hom :=
    hom_toSpaces_map_comp B S hS X _ _
  rw [Functor.map_comp, yoneda.map_preimage,
    yoneda_map_diagonalComplementProj B S hS X W c hc hsep (m + 1) V e k, Category.assoc]
  refine Eq.trans (congrArg (fun z ↦ lf ≫ z) (e.inv_hom_id_assoc _)) ?_
  refine Eq.trans (congrArg (fun z ↦ lf ≫ z) hπ) ?_
  refine Eq.trans (Category.assoc lf _ _).symm ?_
  exact Eq.trans (congrArg (fun z ↦ z ≫ ((toSpaces B S hS X).map
    (Pi.π (fun _ : Fin (m + 1) ↦ chartObj B S hS X W c hc) k)).hom) hlfι) (hf k)

end SpacesEtale

end AlgebraicGeometry.Space

end
