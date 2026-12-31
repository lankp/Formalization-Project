/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/FilteredComplex/Basic/StablePage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Refinements
public import Preliminaries.HomologicalAlgebra.Boundedness
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.PageComplex

/-!
# The spectral sequence of a filtered complex

The pages `E_r` form a spectral sequence. Its page zero is the graded object of the filtration,
and its limit term is computed under conditions on the filtration.

## Main definitions

* `FilteredComplexSpectralSequence.pageHomologyIso`: the homology of the page `r` is the page
  `r + 1`.
* `FilteredComplexSpectralSequence.spectralSequence`: the spectral sequence.

## Main results

* `FilteredComplexSpectralSequence.exists_iso_gradedPiece_zeroPage`: the page zero is the graded
  object, and the first page is its cohomology.
* `CochainComplex.exists_iso_stablePage_iff_and_isGLB_isLUB_inducedFiltration_iff`: the criterion
  for weak convergence, and the conditions for the induced filtration to be separated and
  exhaustive.

## References

* [Stacks Project, Tag 012K](https://stacks.math.columbia.edu/tag/012K)
* [Stacks Project, Tag 012M](https://stacks.math.columbia.edu/tag/012M)
* [Stacks Project, Tag 012Q](https://stacks.math.columbia.edu/tag/012Q)
* [Stacks Project, Tag 012V](https://stacks.math.columbia.edu/tag/012V)
-/

@[expose] public section

universe v u

open CategoryTheory Limits Preadditive Opposite

namespace FilteredComplexSpectralSequence

open Subobject

variable {A : Type u} [Category.{v} A] [Abelian A]

section Generic

variable (K : CochainComplex A ℤ) (F : ℤ → ∀ n : ℤ, Subobject (K.X n))

/-- The left homology data of the page `r` at the position `pq`, given by the kernel `pageCycles`
and its projection to the page `r + 1`. Implicitly reducible, so that its fields are seen in the
types of the homology. -/
@[simps K H i π, implicit_reducible]
noncomputable def pageLeftHomologyData (hanti : ∀ p p' n : ℤ, p ≤ p' → F p' n ≤ F p n)
    (r : ℤ) (pq : ℤ × ℤ) :
    ((pageComplex K F r).sc' (pq - (r, 1 - r)) pq (pq + (r, 1 - r))).LeftHomologyData where
  K := pageCycles K F hanti r pq.1 (pq.1 + pq.2)
  H := pageObj K F (r + 1) pq.1 (pq.1 + pq.2)
  i := pageCyclesι K F hanti r pq.1 (pq.1 + pq.2)
  π := pageπ K F hanti r pq.1 (pq.1 + pq.2)
  wi := (comp_d_eq_zero_iff K F r pq _).2 (pageCyclesι_comp_pageMap K F hanti r _ _)
  hi := KernelFork.isLimitOfIsLimitOfIff' (pageCyclesιIsKernel K F hanti r pq.1 (pq.1 + pq.2))
    ((pageComplex K F r).d pq (pq + (r, 1 - r)))
    (fun _ φ ↦ (comp_d_eq_zero_iff K F r pq φ).symm)
  wπ := comp_pageπ_eq_zero K F hanti r pq _ (Fork.IsLimit.lift_ι _)
  hπ := pageπIsCokernel K F hanti r pq _ (Fork.IsLimit.lift_ι _)

/-- The homology of the page `r` is the page `r + 1`. -/
noncomputable def pageHomologyIso (hanti : ∀ p p' n : ℤ, p ≤ p' → F p' n ≤ F p n)
    (r : ℤ) (pq : ℤ × ℤ) :
    (pageComplex K F r).homology pq ≅ pageObj K F (r + 1) pq.1 (pq.1 + pq.2) :=
  (pageComplex K F r).homologyIsoSc' (pq - (r, 1 - r)) pq (pq + (r, 1 - r))
      ((ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).prev_eq'
        (by rw [ComplexShape.up'_Rel]; abel))
      ((ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).next_eq' (by rw [ComplexShape.up'_Rel]))
    ≪≫ (pageLeftHomologyData K F hanti r pq).homologyIso
    ≪≫ eqToIso (pageLeftHomologyData_H K F hanti r pq)

/-- Let the cycle `y` of the page `r` be the class of `x`. Then `y`, as a morphism to the kernel of
`pageLeftHomologyData`, is the class of `x`. -/
private lemma comp_cyclesIso_hom_eq (hanti : ∀ p p' n : ℤ, p ≤ p' → F p' n ≤ F p n) (r : ℤ)
    (pq : ℤ × ℤ) (hprev : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).prev pq = pq - (r, 1 - r))
    (hnext : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).next pq = pq + (r, 1 - r)) {T : A}
    (y : T ⟶ (pageComplex K F r).cycles pq) (x : T ⟶ pageCycles K F hanti r pq.1 (pq.1 + pq.2))
    (hy : y ≫ (pageComplex K F r).iCycles pq = x ≫ pageCyclesι K F hanti r pq.1 (pq.1 + pq.2)) :
    y ≫ ((pageComplex K F r).cyclesIsoSc' _ pq _ hprev hnext).hom ≫
      (pageLeftHomologyData K F hanti r pq).cyclesIso.hom = x :=
  (cancel_mono (pageLeftHomologyData K F hanti r pq).i).1 <|
    (Category.assoc _ _ _).trans <| (congrArg (y ≫ ·) <| (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (pageLeftHomologyData K F hanti r pq).cyclesIso_hom_comp_i).trans
        ((pageComplex K F r).cyclesIsoSc'_hom_iCycles _ pq _ hprev hnext)).trans hy

/-- Let the cycle `y` of the page `r` be the class of an element `x` of `Z_{r+1}^{p,q}`. Then
`pageHomologyIso` maps the class of `y` to the class of `x`. -/
lemma homologyπ_comp_pageHomologyIso_hom
    (hanti : ∀ p p' n : ℤ, p ≤ p' → F p' n ≤ F p n) (r : ℤ) (pq : ℤ × ℤ) {T : A}
    (y : T ⟶ (pageComplex K F r).cycles pq)
    (x : T ⟶ (cycles K F (r + 1) pq.1 (pq.1 + pq.2) : A))
    (x' : T ⟶ (cycles K F r pq.1 (pq.1 + pq.2) : A))
    (hx : x' ≫ (cycles K F r pq.1 (pq.1 + pq.2)).arrow =
      x ≫ (cycles K F (r + 1) pq.1 (pq.1 + pq.2)).arrow)
    (hy : y ≫ (pageComplex K F r).iCycles pq = x' ≫ cokernel.π (den K F r pq.1 (pq.1 + pq.2))) :
    y ≫ (pageComplex K F r).homologyπ pq ≫ (pageHomologyIso K F hanti r pq).hom =
      x ≫ cokernel.π (den K F (r + 1) pq.1 (pq.1 + pq.2)) := by
  have hprev : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).prev pq = pq - (r, 1 - r) :=
    (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).prev_eq' (by rw [ComplexShape.up'_Rel]; abel)
  have hnext : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).next pq = pq + (r, 1 - r) :=
    (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).next_eq' (by rw [ComplexShape.up'_Rel])
  have hx' : x' = x ≫ Subobject.ofLE _ _ (cycles_succ_le_kernelNumerator K F hanti r pq.1 _) ≫
      Subobject.ofLE _ _ (kernelNumerator_le_cycles K F r pq.1 _) := by
    rw [← cancel_mono (cycles K F r pq.1 (pq.1 + pq.2)).arrow, hx, Category.assoc,
      Category.assoc, Subobject.ofLE_arrow, Subobject.ofLE_arrow]
  have key := comp_cyclesIso_hom_eq K F hanti r pq hprev hnext y
    (x ≫ Subobject.ofLE _ _ (cycles_succ_le_kernelNumerator K F hanti r pq.1 _) ≫
      cokernel.π (Subobject.ofLE _ _ (den_le_kernelNumerator K F hanti r pq.1 _)))
    (hy.trans (by simp [hx']))
  have hπ : cokernel.π (Subobject.ofLE _ _ (den_le_kernelNumerator K F hanti r pq.1 _)) ≫
      pageπ K F hanti r pq.1 (pq.1 + pq.2) =
      cokernel.π (Subobject.ofLE _ _ (sup_exists_cycles_le_kernelNumerator K F hanti r pq.1 _)) ≫
        (exists_pageTurn K F hanti r pq.1 (pq.1 + pq.2)).choose.hom := by
    rw [pageπ, ← Category.assoc, Subobject.π_enlargeDen]
  have hturn := (exists_pageTurn K F hanti r pq.1 (pq.1 + pq.2)).choose_spec
  calc y ≫ (pageComplex K F r).homologyπ pq ≫ (pageHomologyIso K F hanti r pq).hom
      = (y ≫ ((pageComplex K F r).cyclesIsoSc' _ pq _ hprev hnext).hom ≫
          (pageLeftHomologyData K F hanti r pq).cyclesIso.hom) ≫
            pageπ K F hanti r pq.1 (pq.1 + pq.2) := by
        simp only [pageHomologyIso, Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id,
          HomologicalComplex.π_homologyIsoSc'_hom_assoc, Category.assoc]
        exact congrArg (fun t ↦ y ≫ _ ≫ t)
          (pageLeftHomologyData K F hanti r pq).homologyπ_comp_homologyIso_hom
    _ = x ≫ cokernel.π (den K F (r + 1) pq.1 (pq.1 + pq.2)) := by
        rw [key, Category.assoc, Category.assoc, hπ, hturn]

/-- The spectral sequence of a filtered complex. Reducible, so that its pages are seen by `simp`. -/
noncomputable abbrev spectralSequence (hanti : ∀ p p' n : ℤ, p ≤ p' → F p' n ≤ F p n) :
    CohomologicalSpectralSequence A 0 where
  page r _ := pageComplex K F r
  iso r r' pq hrr' hr := by
    subst hrr'
    exact pageHomologyIso K F hanti r pq

/-- The term `E_r^{p,q}` of the spectral sequence is `Z_r^{p,q}/(D_r^{p,q} ∩ Z_r^{p,q})`, for an
index `n = p + q`. -/
noncomputable def pageXIso (hanti : ∀ p p' n : ℤ, p ≤ p' → F p' n ≤ F p n)
    (r p q n : ℤ) (hr : 0 ≤ r) (hn : n = p + q) :
    ((spectralSequence K F hanti).page r hr).X (p, q) ≅ cokernel (den K F r p n) :=
  eqToIso (by subst hn; rfl)

/-- For `n = p + q`, the isomorphism `pageXIso` is the identity. -/
@[simp]
lemma pageXIso_hom (hanti : ∀ p p' n : ℤ, p ≤ p' → F p' n ≤ F p n) (r p q : ℤ)
    (hr : 0 ≤ r) : (pageXIso K F hanti r p q (p + q) hr rfl).hom = 𝟙 _ := by
  simp [pageXIso]

/-- For `n = p + q`, the inverse of `pageXIso` is the identity. -/
@[simp]
lemma pageXIso_inv (hanti : ∀ p p' n : ℤ, p ≤ p' → F p' n ≤ F p n) (r p q : ℤ)
    (hr : 0 ≤ r) : (pageXIso K F hanti r p q (p + q) hr rfl).inv = 𝟙 _ := by
  simp [pageXIso]

/-- The differential of the spectral sequence at `(p, q)` is `pageMap`. -/
lemma spectralSequence_d (hanti : ∀ p p' n : ℤ, p ≤ p' → F p' n ≤ F p n)
    (r p q : ℤ) (hr : 0 ≤ r) :
    ((spectralSequence K F hanti).page r hr).d (p, q) (p + r, q - r + 1) =
      pageMap K F r p (p + q) ≫
        (pageXIso K F hanti r (p + r) (q - r + 1) (p + q + 1) hr (by lia)).inv := by
  rw [pageComplex_d K F r (pq := (p, q)) (pq' := (p + r, q - r + 1))
    (Prod.ext rfl (by simp only [Prod.snd_add]; lia))]
  simp [pageMap', pageXIso]

end Generic

section GradedPiece

/-- The inclusion `F^p K ⟶ K`. Reducible: it is a name for a component of the filtration. -/
abbrev filtrationIncl (K : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ) (p : ℤ) :
    K.filtration.obj (op p) ⟶ K.X :=
  K.filtration.ι.app (op p)

/-- For `r = 0`, `Z_0^{p,q} = F^p K^n`. -/
lemma cycles_zero_eq (K : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ)
    (F : ℤ → ∀ n : ℤ, Subobject (K.X.X n))
    (hF : ∀ p n : ℤ, F p n = Subobject.mk ((K.filtration.ι.app (op p)).f n)) (p n : ℤ) :
    cycles K.X F 0 p n = F p n :=
  CochainComplex.Filtered.cycles_eq_subobject K F hF (cycles K.X F) (fun _ _ _ ↦ by rw [cycles])
    le_rfl p n

/-- For `r = 0`, `D_0^{p,q} ∩ Z_0^{p,q} = F^{p+1} K^n`. -/
lemma boundaries_zero_inf_cycles_zero (K : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ)
    (F : ℤ → ∀ n : ℤ, Subobject (K.X.X n))
    (hF : ∀ p n : ℤ, F p n = Subobject.mk ((K.filtration.ι.app (op p)).f n)) (p n : ℤ) :
    boundaries K.X F 0 p n ⊓ cycles K.X F 0 p n = F (p + 1) n := by
  rw [CochainComplex.Filtered.boundaries_zero_eq K F hF (cycles K.X F) (fun _ _ _ ↦ by rw [cycles])
      (boundaries K.X F) (fun _ _ _ ↦ by rw [boundaries]) p n,
    cycles_zero_eq K F hF p n, inf_eq_left]
  exact CochainComplex.Filtered.subobject_antitone K F hF (by lia) n

/-- The term `gr^p K^n` is the cokernel of `F^{p+1} K^n ⟶ F^p K^n`. -/
noncomputable def gradedPieceXIso
    (K : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ) (p n : ℤ) :
    ((FilteredObject.gr p).obj K).X n ≅
      cokernel ((K.filtration.diagram.map
        (homOfLE (Int.le_add_one le_rfl) : (p : ℤ) ⟶ p + 1).op).f n) :=
  PreservesCokernel.iso (HomologicalComplex.eval A (ComplexShape.up ℤ) n) _

/-- The isomorphism `gradedPieceXIso` is compatible with the projections from `F^p K^n`. -/
lemma gradedPieceπ_f_gradedPieceXIso_hom
    (K : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ) (p n : ℤ) :
    (FilteredObject.grMapπ (FilteredObject.succHom p) K).f n ≫ (gradedPieceXIso K p n).hom =
      cokernel.π ((K.filtration.diagram.map
        (homOfLE (Int.le_add_one le_rfl) : (p : ℤ) ⟶ p + 1).op).f n) :=
  PreservesCokernel.π_iso_hom (HomologicalComplex.eval A (ComplexShape.up ℤ) n) _

/-- The term `E_0^{p,q}` is `gr^p K^n`, compatibly with the projections from `F^p K^n`. -/
lemma exists_iso_zeroPage_gradedPiece
    (K : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ) (F : ℤ → ∀ n : ℤ, Subobject (K.X.X n))
    (hF : ∀ p n : ℤ, F p n = Subobject.mk ((K.filtration.ι.app (op p)).f n)) (p n : ℤ) :
    ∃ e : cokernel (den K.X F 0 p n) ≅
        ((FilteredObject.gr p).obj K).X n,
      ∀ u : (cycles K.X F 0 p n : A) ⟶ (K.filtration.obj (op p)).X n,
        u ≫ (K.filtration.ι.app (op p)).f n = (cycles K.X F 0 p n).arrow →
        cokernel.π (den K.X F 0 p n) ≫ e.hom =
          u ≫ (FilteredObject.grMapπ (FilteredObject.succHom p) K).f n := by
  obtain ⟨e, he⟩ := exists_iso_cokernel_ofLE_of_eq
    (inf_le_right : boundaries K.X F 0 p n ⊓ cycles K.X F 0 p n ≤ _)
    ((K.filtration.ι.app (op (p + 1))).f n) ((K.filtration.ι.app (op p)).f n)
    ((K.filtration.diagram.map (homOfLE (Int.le_add_one le_rfl) : (p : ℤ) ⟶ p + 1).op).f n)
    (by rw [← HomologicalComplex.comp_f, K.filtration.diagram_map_comp_ι_app])
    (by rw [boundaries_zero_inf_cycles_zero K F hF p n, hF])
    (by rw [cycles_zero_eq K F hF p n, hF])
  have hπ : cokernel.π ((K.filtration.diagram.map
      (homOfLE (Int.le_add_one le_rfl) : (p : ℤ) ⟶ p + 1).op).f n) ≫
      (gradedPieceXIso K p n).inv = (FilteredObject.grMapπ (FilteredObject.succHom p) K).f n :=
    (Iso.comp_inv_eq _).2 (gradedPieceπ_f_gradedPieceXIso_hom K p n).symm
  refine ⟨e ≪≫ (gradedPieceXIso K p n).symm, fun u hu ↦ ?_⟩
  rw [Iso.trans_hom, ← Category.assoc, he u hu, Category.assoc, Iso.symm_hom, hπ]

variable (K : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ) (F : ℤ → ∀ n : ℤ, Subobject (K.X.X n))

/-- For `r = 0`, the inclusion of `Z_0^{p,q}` factors through `F^p K^n`. -/
private lemma exists_comp_ι_eq_cycles_zero_arrow
    (hF : ∀ p n : ℤ, F p n = Subobject.mk ((K.filtration.ι.app (op p)).f n)) (p n : ℤ) :
    ∃ w : (cycles K.X F 0 p n : A) ⟶ (K.filtration.obj (op p)).X n,
      w ≫ (K.filtration.ι.app (op p)).f n = (cycles K.X F 0 p n).arrow :=
  ⟨Subobject.ofLE _ _ (by rw [cycles_zero_eq K F hF p n, hF]) ≫ (Subobject.underlyingIso _).hom, by
    rw [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk, Subobject.ofLE_arrow]⟩

/-- Isomorphisms of `E_0^{p,q}` with `gr^p K^n` that are compatible with the projections from
`F^p K^n` are compatible with the differentials. -/
private lemma zeroPage_d_comp_pageXIso_hom
    (hF : ∀ p n : ℤ, F p n = Subobject.mk ((K.filtration.ι.app (op p)).f n))
    (hanti : ∀ p p' n : ℤ, p ≤ p' → F p' n ≤ F p n)
    (e : ∀ p n : ℤ, cokernel (den K.X F 0 p n) ≅ ((FilteredObject.gr p).obj K).X n)
    (he : ∀ (p n : ℤ) (u : (cycles K.X F 0 p n : A) ⟶ (K.filtration.obj (op p)).X n),
      u ≫ (K.filtration.ι.app (op p)).f n = (cycles K.X F 0 p n).arrow →
      cokernel.π (den K.X F 0 p n) ≫ (e p n).hom =
        u ≫ (FilteredObject.grMapπ (FilteredObject.succHom p) K).f n)
    (p q n q' n' : ℤ) (hn : n = p + q) (hn' : n' = p + q') (hq' : q' = q + 1) :
    ((spectralSequence K.X F hanti).page 0 le_rfl).d (p, q) (p, q') ≫
        (pageXIso K.X F hanti 0 p q' n' le_rfl hn' ≪≫ e p n').hom =
      (pageXIso K.X F hanti 0 p q n le_rfl hn ≪≫ e p n).hom ≫
        ((FilteredObject.gr p).obj K).d n n' := by
  subst hq'; subst hn; subst hn'
  obtain ⟨v, hv⟩ := exists_comp_ι_eq_cycles_zero_arrow K F hF p (p + q)
  obtain ⟨v', hv'⟩ := exists_comp_ι_eq_cycles_zero_arrow K F hF p (p + (q + 1))
  have hstep : deltaCycles' K.X F 0 p (p + q) p (p + (q + 1)) (by lia) (by lia) ≫ v' =
      v ≫ (K.filtration.obj (op p)).d (p + q) (p + (q + 1)) := by
    rw [← cancel_mono ((filtrationIncl K p).f (p + (q + 1))), Category.assoc,
      Category.assoc, hv', deltaCycles'_arrow, ← (filtrationIncl K p).comm, ← Category.assoc,
      hv]
  rw [Iso.trans_hom, Iso.trans_hom, pageXIso_hom, pageXIso_hom, Category.id_comp,
    Category.id_comp, pageComplex_d K.X F 0 (pq := (p, q)) (pq' := (p, q + 1))
      (Prod.ext (by simp) (by simp)),
    ← cancel_epi (cokernel.π (den K.X F 0 p (p + q))), ← Category.assoc, π_comp_pageMap',
    Category.assoc, he p (p + (q + 1)) _ hv', ← Category.assoc, hstep,
    Category.assoc, ← (FilteredObject.grMapπ (FilteredObject.succHom p) K).comm, ← Category.assoc,
    ← he p (p + q) _ hv, Category.assoc]

/-- The page zero is the graded object of the filtration, compatibly with the projections from
`F^p K^n` and with the differentials, and the first page is the cohomology of the graded object.
-/
lemma exists_iso_gradedPiece_zeroPage
    (hF : ∀ p n : ℤ, F p n = Subobject.mk ((K.filtration.ι.app (op p)).f n))
    (hanti : ∀ p p' n : ℤ, p ≤ p' → F p' n ≤ F p n) :
    ∃ α : ∀ (p q n : ℤ), n = p + q →
        (((spectralSequence K.X F hanti).page 0 le_rfl).X (p, q) ≅
          ((FilteredObject.gr p).obj K).X n),
      (∀ (p q n : ℤ) (hn : n = p + q)
          (u : (cycles K.X F 0 p n : A) ⟶ (K.filtration.obj (op p)).X n),
        u ≫ (K.filtration.ι.app (op p)).f n = (cycles K.X F 0 p n).arrow →
        cokernel.π (den K.X F 0 p n) ≫ (pageXIso K.X F hanti 0 p q n le_rfl hn).inv ≫
            (α p q n hn).hom = u ≫ (FilteredObject.grMapπ (FilteredObject.succHom p) K).f n) ∧
      (∀ (p q n : ℤ) (hn : n = p + q),
        ((spectralSequence K.X F hanti).page 0 le_rfl).d (p, q) (p, q + 1) ≫
            (α p (q + 1) (n + 1) (by lia)).hom =
          (α p q n hn).hom ≫
            ((FilteredObject.gr p).obj K).d n (n + 1)) ∧
      (∀ p q n : ℤ, n = p + q →
        Nonempty (((spectralSequence K.X F hanti).page 1).X (p, q) ≅
          ((FilteredObject.gr p).obj K).homology n)) := by
  choose e he using exists_iso_zeroPage_gradedPiece K F hF
  have key := zeroPage_d_comp_pageXIso_hom K F hF hanti e he
  refine ⟨fun p q n hn ↦ pageXIso K.X F hanti 0 p q n le_rfl hn ≪≫ e p n,
    fun p q n hn u hu ↦ by rw [Iso.trans_hom, Iso.inv_hom_id_assoc]; exact he p n u hu,
    fun p q n hn ↦ key p q n (q + 1) (n + 1) hn (by lia) rfl, fun p q n hn ↦ ⟨?_⟩⟩
  have hsc : ((spectralSequence K.X F hanti).page 0 le_rfl).sc' (p, q - 1) (p, q) (p, q + 1) ≅
      ((FilteredObject.gr p).obj K).sc' (n - 1) n (n + 1) :=
    ShortComplex.isoMk
      (pageXIso K.X F hanti 0 p (q - 1) (n - 1) le_rfl (by lia) ≪≫ e p (n - 1))
      (pageXIso K.X F hanti 0 p q n le_rfl hn ≪≫ e p n)
      (pageXIso K.X F hanti 0 p (q + 1) (n + 1) le_rfl (by lia) ≪≫ e p (n + 1))
      (key p (q - 1) (n - 1) q n (by lia) hn (by lia)).symm
      (key p q n (q + 1) (n + 1) hn (by lia) rfl).symm
  exact ((spectralSequence K.X F hanti).iso 0 1 (p, q)).symm ≪≫
    ((spectralSequence K.X F hanti).page 0 le_rfl).homologyIsoSc' (p, q - 1) (p, q) (p, q + 1)
      (ComplexShape.prev_eq' _ (by simp [ComplexShape.up'_Rel]))
      (ComplexShape.next_eq' _ (by simp [ComplexShape.up'_Rel])) ≪≫
    ShortComplex.homologyMapIso hsc ≪≫
    (((FilteredObject.gr p).obj K).homologyIsoSc' (n - 1) n (n + 1)
      (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n)).symm

end GradedPiece

end FilteredComplexSpectralSequence

namespace CochainComplex

section HomologyControl

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- If a subcomplex `L` of `X` injects on `H^n`, then `d(L^{n-1})` is the intersection of the
boundaries of `X` with `L^n`. -/
lemma image_d_eq_inf_of_mono_homologyMap {L X : CochainComplex C ℤ}
    (f : L ⟶ X) [Mono f] (n : ℤ) [Mono (HomologicalComplex.homologyMap f n)] :
    (Subobject.exists (X.d (n - 1) n)).obj (Subobject.mk (f.f (n - 1))) =
      imageSubobject (X.d (n - 1) n) ⊓ Subobject.mk (f.f n) := by
  have him : (Subobject.exists (X.d (n - 1) n)).obj (Subobject.mk (f.f (n - 1))) =
      (Subobject.exists (f.f n)).obj (imageSubobject (L.d (n - 1) n)) := by
    rw [Subobject.exists_mk_eq_imageSubobject, f.comm, Subobject.imageSubobject_comp_eq_exists]
  rw [him]
  refine le_antisymm ?_ ?_
  · rw [← Subobject.imageSubobject_comp_eq_exists, ← f.comm]
    exact le_inf (imageSubobject_comp_le _ _) (by
      rw [f.comm]; exact (imageSubobject_comp_le _ _).trans (by rw [imageSubobject_mono]))
  · let V := imageSubobject (X.d (n - 1) n) ⊓ Subobject.mk (f.f n)
    obtain ⟨l, hl, hlπ⟩ := CochainComplex.exists_comp_iCycles_eq_arrow_of_le_imageSubobject
      (X := X) (D := V) inf_le_left
    obtain ⟨l', hl'⟩ := CochainComplex.exists_comp_cyclesMap_eq f n l (by
      rw [hl]; exact Subobject.inf_arrow_factors_right _ _)
    have hz : l' ≫ L.homologyπ n = 0 := by
      rw [← cancel_mono (HomologicalComplex.homologyMap f n), zero_comp, Category.assoc,
        HomologicalComplex.homologyπ_naturality, ← Category.assoc, hl', hlπ]
    have hb := Subobject.exists_factors (L.iCycles n) (kernelSubobject_factors _ _ hz)
    rw [CochainComplex.exists_iCycles_kernelSubobject_homologyπ] at hb
    refine Subobject.le_of_factors ?_
    have hh := Subobject.exists_factors (f.f n) hb
    rwa [Category.assoc, ← HomologicalComplex.cyclesMap_i, ← Category.assoc, hl', hl] at hh

/-- If a subcomplex `L` of `X` injects on `H^{n+1}`, then `d⁻¹(L^{n+1}) = L^n + Ker(d)`. -/
lemma pullback_eq_sup_kernel_of_mono_homologyMap {L X : CochainComplex C ℤ}
    (f : L ⟶ X) [Mono f] (n : ℤ) [Mono (HomologicalComplex.homologyMap f (n + 1))] :
    (Subobject.pullback (X.d n (n + 1))).obj (Subobject.mk (f.f (n + 1))) =
      Subobject.mk (f.f n) ⊔ kernelSubobject (X.d n (n + 1)) := by
  have hb := image_d_eq_inf_of_mono_homologyMap f (n + 1)
  rw [show n + 1 - 1 = n by lia] at hb
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · have hh : (Subobject.exists (X.d n (n + 1))).obj
        ((Subobject.pullback (X.d n (n + 1))).obj (Subobject.mk (f.f (n + 1)))) ≤
        (Subobject.exists (X.d n (n + 1))).obj (Subobject.mk (f.f n)) := by
      rw [Abelian.Subobject.exists_pullback_eq_inf, inf_comm, hb]
    have hh' := (Subobject.exists_le_iff_le_pullback _ _ _).mp hh
    rwa [Abelian.Subobject.pullback_exists_eq_sup] at hh'
  · exact Subobject.mk_le_of_factors _ ((pullback_factors_iff _ _ _).mpr (by
      rw [f.comm]; exact Subobject.factors_of_factors_right _ (Subobject.mk_factors_self _)))
  · rw [← Subobject.pullback_bot]
    exact (Subobject.pullback _).monotone bot_le

/-- If `L ⟶ X` is surjective on `H^n`, then every cycle of `X` is the sum of an element of the
image of `L^n` and a boundary. -/
lemma kernel_le_sup_image_of_epi_homologyMap {L X : CochainComplex C ℤ}
    (f : L ⟶ X) (n : ℤ) [Epi (HomologicalComplex.homologyMap f n)] :
    kernelSubobject (X.d n (n + 1)) ≤
      imageSubobject (f.f n) ⊔ imageSubobject (X.d (n - 1) n) := by
  obtain ⟨T, e, he, x, hx, y, hxy⟩ :=
    (HomologicalComplex.epi_homologyMap_iff_up_to_refinements f (n - 1) n (n + 1)
      (by simp) (by simp)).mp inferInstance
      (kernelSubobject (X.d n (n + 1))).arrow (kernelSubobject_arrow_comp _)
  refine Subobject.le_of_factors (Subobject.factors_of_epi_comp e _ ?_)
  rw [hxy]
  exact Subobject.factors_add _ _
    (Subobject.sup_factors_of_factors_left (imageSubobject_factors_comp_self _ _))
    (Subobject.sup_factors_of_factors_right (imageSubobject_factors_comp_self _ _))

/-- If a subcomplex `L` of `X` is surjective on `H^n` and injective on `H^{n+1}`, then
`d⁻¹(L^{n+1}) ≤ L^n + Im(d)`. -/
lemma pullback_le_sup_image_of_epi_of_mono_homologyMap {L X : CochainComplex C ℤ}
    (f : L ⟶ X) [Mono f] (n : ℤ) [Epi (HomologicalComplex.homologyMap f n)]
    [Mono (HomologicalComplex.homologyMap f (n + 1))] :
    (Subobject.pullback (X.d n (n + 1))).obj (Subobject.mk (f.f (n + 1))) ≤
      Subobject.mk (f.f n) ⊔ imageSubobject (X.d (n - 1) n) := by
  rw [pullback_eq_sup_kernel_of_mono_homologyMap]
  refine sup_le le_sup_left ?_
  simpa only [imageSubobject_mono] using kernel_le_sup_image_of_epi_homologyMap f n

end HomologyControl

section EventualFiltration

variable {A : Type u} [Category.{v} A] [Abelian A]
  (K : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ)
  (F : ∀ (_p n : ℤ), Subobject (K.X.X n))
  (hF : ∀ p n : ℤ, F p n = Subobject.mk ((K.filtration.ι.app (op p)).f n))

include hF

/-- If `F^s K` injects on `H^{n+1}`, then
`F^p K^n ∩ d⁻¹(F^s K^{n+1}) + F^{p+1} K^n = Ker(d) ∩ F^p K^n + F^{p+1} K^n` for `s > p`. -/
lemma cycles_sup_eq_of_mono_homologyMap (p s n : ℤ) (hps : p + 1 ≤ s)
    [Mono (HomologicalComplex.homologyMap (K.filtration.ι.app (op s)) (n + 1))] :
    F p n ⊓ (Subobject.pullback (K.X.d n (n + 1))).obj (F s (n + 1)) ⊔ F (p + 1) n =
      kernelSubobject (K.X.d n (n + 1)) ⊓ F p n ⊔ F (p + 1) n := by
  rw [hF s (n + 1), pullback_eq_sup_kernel_of_mono_homologyMap, ← hF s n]
  have hs := CochainComplex.Filtered.subobject_antitone K F hF hps n
  have hp := CochainComplex.Filtered.subobject_antitone K F hF (show p ≤ p + 1 by lia) n
  apply le_antisymm
  · calc
      _ ≤ F p n ⊓ (F (p + 1) n ⊔ kernelSubobject (K.X.d n (n + 1))) ⊔ F (p + 1) n :=
        sup_le_sup_right (inf_le_inf_left _ (sup_le_sup_right hs _)) _
      _ ≤ (F (p + 1) n ⊔ kernelSubobject (K.X.d n (n + 1)) ⊓ F p n) ⊔ F (p + 1) n :=
        sup_le_sup_right (by rw [inf_comm]; exact sup_inf_le_assoc_of_le _ hp) _
      _ = _ := by simp [sup_comm]
  · exact sup_le_sup_right (le_inf inf_le_right (inf_le_left.trans le_sup_right)) _

/-- If `F^s K` injects on `H^n`, then `F^p K^n ∩ d(F^s K^{n-1}) = Im(d) ∩ F^p K^n` for `s ≤ p`. -/
lemma boundaries_inf_eq_of_mono_homologyMap (p s n : ℤ) (hsp : s ≤ p)
    [Mono (HomologicalComplex.homologyMap (K.filtration.ι.app (op s)) n)] :
    F p n ⊓ (Subobject.exists (K.X.d (n - 1) n)).obj (F s (n - 1)) =
      imageSubobject (K.X.d (n - 1) n) ⊓ F p n := by
  rw [hF s (n - 1), image_d_eq_inf_of_mono_homologyMap, ← hF s n]
  exact le_antisymm (le_inf (inf_le_right.trans inf_le_left) inf_le_left)
    (le_inf inf_le_right (le_inf inf_le_left (inf_le_right.trans
      (CochainComplex.Filtered.subobject_antitone K F hF hsp n))))

/-- If `H^{n+1}(F^s K) = 0` for all large `s`, then `Z_∞ = Ker(d) ∩ F^p K^n + F^{p+1} K^n`. -/
lemma isGLB_stableCycles_of_eventually_isZero (p n : ℤ)
    (hzero : ∃ b : ℤ, ∀ s : ℤ, b ≤ s → IsZero ((K.filtration.obj (op s)).homology (n + 1))) :
    IsGLB (Set.range fun r : ℕ ↦
      F p n ⊓ (Subobject.pullback (K.X.d n (n + 1))).obj (F (p + r) (n + 1)) ⊔ F (p + 1) n)
      (kernelSubobject (K.X.d n (n + 1)) ⊓ F p n ⊔ F (p + 1) n) := by
  obtain ⟨b, hb⟩ := hzero
  let r := (max 1 (b - p)).toNat
  have hr : p + 1 ≤ p + (r : ℤ) := by dsimp [r]; lia
  have : Mono (HomologicalComplex.homologyMap (K.filtration.ι.app (op (p + (r : ℤ))))
      (n + 1)) := (hb _ (by dsimp [r]; lia)).mono _
  refine IsLeast.isGLB ⟨⟨r, cycles_sup_eq_of_mono_homologyMap K F hF p _ n hr⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  refine sup_le_sup_right (le_inf inf_le_right (inf_le_left.trans ?_)) _
  rw [← Subobject.pullback_bot]
  exact (Subobject.pullback _).monotone bot_le

/-- If `H^n(F^s K) ⟶ H^n(K)` is an isomorphism for all small `s`, then
`B_∞ = Im(d) ∩ F^p K^n + F^{p+1} K^n`. -/
lemma isLUB_stableBoundaries_of_eventually_isIso (p n : ℤ)
    (hiso : ∃ a : ℤ, ∀ s : ℤ, s ≤ a →
      IsIso (HomologicalComplex.homologyMap (K.filtration.ι.app (op s)) n)) :
    IsLUB (Set.range fun r : ℕ ↦
      F p n ⊓ (Subobject.exists (K.X.d (n - 1) n)).obj (F (p - r) (n - 1)) ⊔ F (p + 1) n)
      (imageSubobject (K.X.d (n - 1) n) ⊓ F p n ⊔ F (p + 1) n) := by
  obtain ⟨a, ha⟩ := hiso
  let r := (p - a).toNat
  have : IsIso (HomologicalComplex.homologyMap (K.filtration.ι.app (op (p - (r : ℤ)))) n) :=
    ha _ (by dsimp [r]; lia)
  refine IsGreatest.isLUB ⟨⟨r, ?_⟩, ?_⟩
  · dsimp only
    rw [boundaries_inf_eq_of_mono_homologyMap K F hF p (p - (r : ℤ)) n (by lia)]
  · rintro _ ⟨i, rfl⟩
    exact sup_le_sup_right
      (le_inf (inf_le_right.trans (Subobject.exists_le_imageSubobject _ _)) inf_le_left) _

/-- If `F^{p+1} K ⟶ F^p K` is surjective on `H^n` and injective on `H^{n+1}`, then
`Z_1^{p,q} ≤ D_1^{p,q}`. -/
lemma firstPage_cycles_le_boundaries (p n : ℤ)
    (hepi : Epi (HomologicalComplex.homologyMap (K.filtration.diagram.map
      (homOfLE (Int.le_add_one le_rfl) : (p : ℤ) ⟶ p + 1).op) n))
    (hmono : Mono (HomologicalComplex.homologyMap (K.filtration.diagram.map
      (homOfLE (Int.le_add_one le_rfl) : (p : ℤ) ⟶ p + 1).op) (n + 1))) :
    F p n ⊓ (Subobject.pullback (K.X.d n (n + 1))).obj (F (p + 1) (n + 1)) ≤
      F (p + 1) n ⊔ (Subobject.exists (K.X.d (n - 1) n)).obj (F p (n - 1)) := by
  let f : K.filtration.obj (op p) ⟶ K.X := K.filtration.ι.app (op p)
  let g := K.filtration.diagram.map
    (homOfLE (Int.le_add_one le_rfl) : (p : ℤ) ⟶ p + 1).op
  have hgf : g ≫ f = K.filtration.ι.app (op (p + 1)) := Filtration.diagram_map_comp_ι_app _ _
  have hgf' (i : ℤ) : g.f i ≫ f.f i = (K.filtration.ι.app (op (p + 1))).f i :=
    congrArg (fun φ ↦ HomologicalComplex.Hom.f φ i) hgf
  let V := F p n ⊓ (Subobject.pullback (K.X.d n (n + 1))).obj (F (p + 1) (n + 1))
  obtain ⟨(x : (V : A) ⟶ (K.filtration.obj (op p)).X n), (hx : x ≫ f.f n = V.arrow)⟩ :=
    (Subobject.mk_factors_iff (f.f n) V.arrow).1 (by
      rw [← hF p n]; exact Subobject.inf_arrow_factors_left _ _)
  obtain ⟨(y : (V : A) ⟶ (K.filtration.obj (op (p + 1))).X (n + 1)),
      (hy : y ≫ (K.filtration.ι.app (op (p + 1))).f (n + 1) = V.arrow ≫ K.X.d n (n + 1))⟩ :=
    (Subobject.mk_factors_iff _ (V.arrow ≫ K.X.d n (n + 1))).1 (by
      rw [← hF]; exact (pullback_factors_iff _ _ _).mp (Subobject.inf_arrow_factors_right _ _))
  have hxy : y ≫ g.f (n + 1) = x ≫ (K.filtration.obj (op p)).d n (n + 1) := by
    rw [← cancel_mono (f.f (n + 1)), Category.assoc, hgf', hy, Category.assoc,
      ← f.comm, ← Category.assoc, hx]
  have hh := Subobject.factors_of_le _ (pullback_le_sup_image_of_epi_of_mono_homologyMap g n)
    (show ((Subobject.pullback ((K.filtration.obj (op p)).d n (n + 1))).obj
      (Subobject.mk (g.f (n + 1)))).Factors x from
    (pullback_factors_iff _ _ _).mpr ⟨y, hxy⟩)
  have hh' := Subobject.exists_factors (f.f n) hh
  rw [(Subobject.existsPullbackAdj (f.f n)).gc.l_sup,
    ← imageSubobject_mono (g.f n), ← Subobject.imageSubobject_comp_eq_exists, hgf',
    imageSubobject_mono, ← Subobject.imageSubobject_comp_eq_exists, ← f.comm, hx] at hh'
  refine Subobject.le_of_factors ?_
  rw [hF (p + 1) n, hF p (n - 1), Subobject.exists_mk_eq_imageSubobject]
  exact hh'

end EventualFiltration

/-- Let `K` be a filtered complex. The quotient `Z_∞/B_∞` is `gr^p H^n(K)`, compatibly with the
maps from `Ker(d) ∩ F^p K^n`, if and only if `Z_∞ = Ker(d) ∩ F^p K^n + F^{p+1} K^n` and
`B_∞ = Im(d) ∩ F^p K^n + F^{p+1} K^n`. The filtration of `H^n(K)` is separated if and only if the
subobjects `Ker(d) ∩ F^{p'} K^n + Im(d)` have the greatest lower bound `Im(d)`, and exhaustive if
and only if they have the least upper bound `Ker(d)`. -/
@[stacks 012V]
theorem exists_iso_stablePage_iff_and_isGLB_isLUB_inducedFiltration_iff
    {C : Type u} [Category.{v} C] [Abelian C]
    (K : FilteredObject (CochainComplex C ℤ) ℤᵒᵖ) (p n : ℤ)
    (F : ℤ → ∀ m : ℤ, Subobject (K.X.X m))
    (hF : ∀ p' m : ℤ, F p' m = Subobject.mk ((K.filtration.ι.app (op p')).f m))
    (A : Subobject (K.X.cycles n))
    (hA : A = (Subobject.pullback (K.X.iCycles n)).obj (F p n))
    (N D : Subobject (K.X.X n))
    (hN : N = kernelSubobject (K.X.d n (n + 1)) ⊓ F p n ⊔ F (p + 1) n)
    (hD : D = imageSubobject (K.X.d (n - 1) n) ⊓ F p n ⊔ F (p + 1) n)
    (FH : ℤ → Subobject (K.X.homology n))
    (hFH : ∀ p' : ℤ, FH p' =
      Subobject.mk (image.ι (HomologicalComplex.homologyMap (K.filtration.ι.app (op p')) n))) :
    (∀ Z B : Subobject (K.X.X n),
        IsGLB (Set.range fun r : ℕ ↦
          F p n ⊓ (Subobject.pullback (K.X.d n (n + 1))).obj (F (p + r) (n + 1)) ⊔ F (p + 1) n) Z →
        IsLUB (Set.range fun r : ℕ ↦
          F p n ⊓ (Subobject.«exists» (K.X.d (n - 1) n)).obj (F (p - r) (n - 1)) ⊔
            F (p + 1) n) B →
        ∀ a : (A : C) ⟶ (Z : C), a ≫ Z.arrow = A.arrow ≫ K.X.iCycles n →
        ∀ b : (A : C) ⟶ image (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n),
          b ≫ image.ι (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n) =
            A.arrow ≫ K.X.homologyπ n →
        ((∃ e : cokernel (Subobject.ofLE (B ⊓ Z) Z inf_le_right) ≅
              cokernel (image.preComp
                (HomologicalComplex.homologyMap (K.filtration.diagram.map
                  (homOfLE (Int.le_add_one le_rfl) : (p : ℤ) ⟶ p + 1).op) n)
                (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n)),
            a ≫ cokernel.π (Subobject.ofLE (B ⊓ Z) Z inf_le_right) ≫ e.hom =
              b ≫ cokernel.π (image.preComp
                (HomologicalComplex.homologyMap (K.filtration.diagram.map
                  (homOfLE (Int.le_add_one le_rfl) : (p : ℤ) ⟶ p + 1).op) n)
                (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n))) ↔
          Z = N ∧ B = D)) ∧
      (IsGLB (Set.range FH) ⊥ ↔
        IsGLB (Set.range fun p' : ℤ ↦ kernelSubobject (K.X.d n (n + 1)) ⊓ F p' n ⊔
          imageSubobject (K.X.d (n - 1) n)) (imageSubobject (K.X.d (n - 1) n))) ∧
      (IsLUB (Set.range FH) ⊤ ↔
        IsLUB (Set.range fun p' : ℤ ↦ kernelSubobject (K.X.d n (n + 1)) ⊓ F p' n ⊔
          imageSubobject (K.X.d (n - 1) n)) (kernelSubobject (K.X.d n (n + 1)))) := by
  have hT : ∀ p' : ℤ, kernelSubobject (K.X.d n (n + 1)) ⊓ F p' n ⊔
      imageSubobject (K.X.d (n - 1) n) =
      (Subobject.exists (K.X.iCycles n)).obj
        ((Subobject.pullback (K.X.homologyπ n)).obj (FH p')) := by
    intro p'
    rw [hFH p', CochainComplex.exists_iCycles_pullback_homologyπ_image K n F hF p']
  refine ⟨fun Z B hZ hB a ha bb hbb ↦
      CochainComplex.exists_iso_gr_homology_iff K p n F hF A hA N D hN hD Z B hZ hB a ha bb hbb,
      ?_, ?_⟩
  · rw [Subobject.isGLB_bot_iff_isGLB_exists_kernelSubobject (K.X.iCycles n) (K.X.homologyπ n) FH _
      hT,
      CochainComplex.exists_iCycles_kernelSubobject_homologyπ]
  · rw [Subobject.isLUB_top_iff_isLUB_mk (K.X.iCycles n) (K.X.homologyπ n) FH _ hT,
      CochainComplex.mk_iCycles]

end CochainComplex
