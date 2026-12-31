/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/FilteredComplex/Functoriality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.StablePage
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Functoriality of the spectral sequence of a filtered complex

## Main definitions

* `CochainComplex.filteredSpectralSequence`: the spectral sequence of a filtered complex.
* `CochainComplex.filteredSpectralSequenceMap`: the morphism of spectral sequences given by a
  morphism of filtered complexes.

## Main results

* `CochainComplex.filteredSpectralSequenceMap_id`,
  `CochainComplex.filteredSpectralSequenceMap_comp`: this is a functor.

## References

* [Stacks Project, Tag 012M](https://stacks.math.columbia.edu/tag/012M)
* [Stacks Project, Tag 012O](https://stacks.math.columbia.edu/tag/012O)
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite Subobject

namespace FilteredComplexSpectralSequence

variable {A : Type u} [Category.{v} A] [Abelian A]
  {K L : CochainComplex A ℤ} {FK : ℤ → ∀ n : ℤ, Subobject (K.X n)}
  {FL : ℤ → ∀ n : ℤ, Subobject (L.X n)}

/-- If `P ≤ R` and `f(R) ≤ Q`, then the restriction of `f` to `P` factors through `Q`. -/
private lemma factors_arrow_comp_of_le {X Y : A} {P R : Subobject X} {Q : Subobject Y} (f : X ⟶ Y)
    (hP : P ≤ R) (hf : («exists» f).obj R ≤ Q) : Q.Factors (P.arrow ≫ f) :=
  factors_arrow_comp_of_exists_le _ (((Subobject.exists _).monotone hP).trans hf)

section Map

variable (φ : K ⟶ L) (hφ : ∀ p n : ℤ, («exists» (φ.f n)).obj (FK p n) ≤ FL p n)

include hφ

/-- A morphism `φ` compatible with the filtrations maps `Z_r^{p,q}(K)` into `Z_r^{p,q}(L)`. -/
lemma exists_cycles_le_cycles_map (r p n : ℤ) :
    («exists» (φ.f n)).obj (cycles K FK r p n) ≤ cycles L FL r p n := by
  rw [exists_le_iff_le_pullback, le_pullback_iff]
  refine cycles_factors L FL _ (factors_arrow_comp_of_le _ (cycles_le_F K FK r p n) (hφ p n)) ?_
  rw [Category.assoc, φ.comm, ← Category.assoc, ← deltaCycles_arrow K FK r p n, Category.assoc]
  exact factors_of_factors_right _
    (factors_arrow_comp_of_le _ (cycles_le_F K FK r (p + r) (n + 1)) (hφ (p + r) (n + 1)))

/-- A morphism `φ` compatible with the filtrations maps `D_r^{p,q}(K)` into `D_r^{p,q}(L)`. -/
lemma exists_boundaries_le_boundaries_map (r p n : ℤ) :
    («exists» (φ.f n)).obj (boundaries K FK r p n) ≤ boundaries L FL r p n := by
  rw [exists_le_iff_le_pullback, boundaries]
  refine sup_le ?_ ?_
  · rw [← exists_le_iff_le_pullback, boundaries]
    exact (exists_cycles_le_cycles_map φ hφ _ _ _).trans le_sup_left
  · rw [← exists_le_iff_le_pullback, ← Subobject.exists_comp, ← φ.comm, Subobject.exists_comp,
      boundaries]
    exact ((Subobject.exists _).monotone (exists_cycles_le_cycles_map φ hφ _ _ _)).trans
      le_sup_right

/-- A morphism `φ` compatible with the filtrations maps `D_r^{p,q}(K) ⊓ Z_r^{p,q}(K)` into
`D_r^{p,q}(L) ⊓ Z_r^{p,q}(L)`. -/
lemma exists_den_le_den_map (r p n : ℤ) :
    («exists» (φ.f n)).obj (boundaries K FK r p n ⊓ cycles K FK r p n) ≤
      boundaries L FL r p n ⊓ cycles L FL r p n :=
  le_inf (((Subobject.exists _).monotone inf_le_left).trans
      (exists_boundaries_le_boundaries_map φ hφ r p n))
    (((Subobject.exists _).monotone inf_le_right).trans (exists_cycles_le_cycles_map φ hφ r p n))

/-- The morphism `Z_r^{p,q}(K) ⟶ Z_r^{p,q}(L)` given by `φ`. -/
noncomputable def cyclesMap (r p n : ℤ) :
    ((cycles K FK r p n : Subobject (K.X n)) : A) ⟶ ((cycles L FL r p n : Subobject (L.X n)) : A) :=
  factorThru _ ((cycles K FK r p n).arrow ≫ φ.f n)
    (factors_arrow_comp_of_exists_le _ (exists_cycles_le_cycles_map φ hφ r p n))

/-- The morphism `cyclesMap φ hφ r p n` is the restriction of `φ`. -/
@[reassoc (attr := simp)]
lemma cyclesMap_arrow (r p n : ℤ) :
    cyclesMap φ hφ r p n ≫ (cycles L FL r p n).arrow = (cycles K FK r p n).arrow ≫ φ.f n :=
  factorThru_arrow _ _ _

/-- The morphism `E_r^{p,q}(K) ⟶ E_r^{p,q}(L)` given by `φ`. -/
noncomputable def pageObjMap (r p n : ℤ) : pageObj K FK r p n ⟶ pageObj L FL r p n :=
  cokernel.desc _ (cyclesMap φ hφ r p n ≫ cokernel.π (den L FL r p n)) (by
    rw [← Category.assoc, comp_cokernel_π_eq_zero_iff _ (den_arrow L FL r p n), Category.assoc,
      cyclesMap_arrow, ← Category.assoc, den_arrow]
    exact factors_arrow_comp_of_exists_le _ (exists_den_le_den_map φ hφ r p n))

/-- The morphism `E_r^{p,q}(K) ⟶ E_r^{p,q}(L)` is induced by `Z_r^{p,q}(K) ⟶ Z_r^{p,q}(L)`. -/
@[reassoc (attr := simp)]
lemma π_pageObjMap (r p n : ℤ) :
    cokernel.π (den K FK r p n) ≫ pageObjMap φ hφ r p n =
      cyclesMap φ hφ r p n ≫ cokernel.π (den L FL r p n) :=
  cokernel.π_desc _ _ _

/-- The morphisms `Z_r(K) ⟶ Z_r(L)` commute with the maps `Z_r^{p,q} ⟶ Z_r^{p+r,q-r+1}` given by
the differentials. -/
@[reassoc]
lemma cyclesMap_deltaCycles (r p n : ℤ) :
    cyclesMap φ hφ r p n ≫ deltaCycles L FL r p n =
      deltaCycles K FK r p n ≫ cyclesMap φ hφ r (p + r) (n + 1) := by
  rw [← cancel_mono (cycles L FL r (p + r) (n + 1)).arrow, Category.assoc, deltaCycles_arrow,
    cyclesMap_arrow_assoc, Category.assoc, cyclesMap_arrow,
    reassoc_of% deltaCycles_arrow K FK r p n,
    φ.comm]

/-- The morphisms `E_r(K) ⟶ E_r(L)` commute with the differentials. -/
@[reassoc]
lemma pageObjMap_pageMap (r p n : ℤ) :
    pageObjMap φ hφ r p n ≫ pageMap L FL r p n =
      pageMap K FK r p n ≫ pageObjMap φ hφ r (p + r) (n + 1) := by
  rw [← cancel_epi (cokernel.π (den K FK r p n)), π_pageObjMap_assoc, π_comp_pageMap,
    reassoc_of% π_comp_pageMap K FK r p n, π_pageObjMap, cyclesMap_deltaCycles_assoc]

/-- The morphisms `E_r(K) ⟶ E_r(L)` commute with the identities `E_r^{p,n} = E_r^{p',n'}` for
`p = p'` and `n = n'`. -/
@[reassoc]
lemma pageObjMap_eqToHom (r p p' n n' : ℤ) (hp : p = p') (hn : n = n') :
    pageObjMap φ hφ r p n ≫ eqToHom (by rw [hp, hn]) =
      eqToHom (by rw [hp, hn]) ≫ pageObjMap φ hφ r p' n' := by
  subst hp hn
  simp

/-- The morphism of complexes `E_r(K) ⟶ E_r(L)` given by `φ`. -/
@[ega "0 13.6.5" "special case"]
noncomputable def pageHom (r : ℤ) : pageComplex K FK r ⟶ pageComplex L FL r where
  f pq := pageObjMap φ hφ r pq.1 (pq.1 + pq.2)
  comm' pq pq' h := by
    rw [ComplexShape.up'_Rel] at h
    rw [pageComplex_d K FK r h, pageComplex_d L FL r h, pageMap', pageMap',
      pageObjMap_pageMap_assoc, Category.assoc, pageObjMap_eqToHom]
    · rw [← h, Prod.fst_add]
    · rw [← h, Prod.fst_add, Prod.snd_add]; dsimp only; lia

/-- The component of `pageHom φ hφ r` at `(p, q)` is `pageObjMap φ hφ r p (p + q)`. -/
@[simp]
lemma pageHom_f (r : ℤ) (pq : ℤ × ℤ) :
    (pageHom φ hφ r).f pq = pageObjMap φ hφ r pq.1 (pq.1 + pq.2) := rfl

variable (hantiK : ∀ p p' n : ℤ, p ≤ p' → FK p' n ≤ FK p n)
  (hantiL : ∀ p p' n : ℤ, p ≤ p' → FL p' n ≤ FL p n)

/-- The morphism from `Z_{r+1}` to the cycles of the page `r`. -/
noncomputable def liftSucc (r : ℤ) (pq : ℤ × ℤ) :
    ((cycles K FK (r + 1) pq.1 (pq.1 + pq.2) : Subobject _) : A) ⟶
      (pageComplex K FK r).cycles pq :=
  (pageComplex K FK r).liftCycles
    (Subobject.ofLE _ _ (cycles_succ_le_kernelNumerator K FK hantiK r pq.1 _) ≫
      cokernel.π (Subobject.ofLE _ _ (den_le_kernelNumerator K FK hantiK r pq.1 _)) ≫
        pageCyclesι K FK hantiK r pq.1 (pq.1 + pq.2))
    (pq + (r, 1 - r)) ((ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).next_eq'
      (by rw [ComplexShape.up'_Rel]))
    (by
      rw [comp_d_eq_zero_iff, Category.assoc, Category.assoc, pageCyclesι_comp_pageMap,
        comp_zero, comp_zero])

omit hφ in
/-- Under `H(E_r) ≅ E_{r+1}`, the class in `H(E_r)` of an element of `Z_{r+1}` is its class in
`E_{r+1}`. -/
lemma liftSucc_homologyπ_pageHomologyIso (r : ℤ) (pq : ℤ × ℤ) :
    liftSucc hantiK r pq ≫ (pageComplex K FK r).homologyπ pq ≫
        (pageHomologyIso K FK hantiK r pq).hom =
      cokernel.π (den K FK (r + 1) pq.1 (pq.1 + pq.2)) := by
  have := homologyπ_comp_pageHomologyIso_hom K FK hantiK r pq (liftSucc hantiK r pq) (𝟙 _)
    (Subobject.ofLE _ _ (cycles_succ_le_kernelNumerator K FK hantiK r pq.1 _) ≫
      Subobject.ofLE _ _ (kernelNumerator_le_cycles K FK r pq.1 _))
    (by simp) (by rw [liftSucc, HomologicalComplex.liftCycles_i, Category.assoc,
      π_comp_pageCyclesι, ← Category.assoc])
  rwa [Category.id_comp] at this

/-- Under `H(E_r) ≅ E_{r+1}`, the morphism that `pageHom φ hφ r` gives on homology is
`pageObjMap φ hφ (r + 1)`. -/
lemma homologyMap_pageHom_comp_pageHomologyIso (r : ℤ) (pq : ℤ × ℤ) :
    HomologicalComplex.homologyMap (pageHom φ hφ r) pq ≫
        (pageHomologyIso L FL hantiL r pq).hom =
      (pageHomologyIso K FK hantiK r pq).hom ≫ pageObjMap φ hφ (r + 1) pq.1 (pq.1 + pq.2) := by
  rw [← cancel_epi (pageHomologyIso K FK hantiK r pq).inv, Iso.inv_hom_id_assoc,
    ← cancel_epi (cokernel.π (den K FK (r + 1) pq.1 (pq.1 + pq.2))), π_pageObjMap,
    ← liftSucc_homologyπ_pageHomologyIso hantiK r pq]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [HomologicalComplex.homologyπ_naturality_assoc]
  have := homologyπ_comp_pageHomologyIso_hom L FL hantiL r pq
    (liftSucc hantiK r pq ≫ HomologicalComplex.cyclesMap (pageHom φ hφ r) pq)
    (cyclesMap φ hφ (r + 1) pq.1 (pq.1 + pq.2))
    ((Subobject.ofLE _ _ (cycles_succ_le_kernelNumerator K FK hantiK r pq.1 _) ≫
      Subobject.ofLE _ _ (kernelNumerator_le_cycles K FK r pq.1 _)) ≫
        cyclesMap φ hφ r pq.1 (pq.1 + pq.2))
    (by simp)
    (by
      rw [Category.assoc, HomologicalComplex.cyclesMap_i, liftSucc,
        HomologicalComplex.liftCycles_i_assoc, pageHom_f, Category.assoc, Category.assoc,
        reassoc_of% π_comp_pageCyclesι K FK hantiK r pq.1 (pq.1 + pq.2), Category.assoc,
        Category.assoc, π_pageObjMap])
  simpa only [Category.assoc] using this

/-- The morphism of spectral sequences given by a morphism of complexes `φ` with `φ(F^pK) ≤ F^pL`.
-/
@[stacks 012O, ega "0 11.2.3" "existence of E(u)", ega "0 11.2.2" "functoriality"]
noncomputable def spectralSequenceMap :
    spectralSequence K FK hantiK ⟶ spectralSequence L FL hantiL where
  hom r _ := pageHom φ hφ r
  comm r r' pq hrr' hr := by
    subst hrr'
    exact homologyMap_pageHom_comp_pageHomologyIso φ hφ hantiK hantiL r pq

/-- The morphism `spectralSequenceMap` is `pageHom φ hφ r` on the page `r`. -/
@[simp]
lemma spectralSequenceMap_hom (r : ℤ) (hr : 0 ≤ r) :
    (spectralSequenceMap φ hφ hantiK hantiL).hom r hr = pageHom φ hφ r := rfl

end Map

section Laws

/-- The image of a subobject under the identity is contained in it. -/
lemma exists_id_le (X : A) (P : Subobject X) : («exists» (𝟙 X)).obj P ≤ P := by
  rw [exists_le_iff_le_pullback, pullback_id]

/-- The identity of `K` is compatible with the filtration. -/
lemma exists_id_f_le (p n : ℤ) : («exists» ((𝟙 K : K ⟶ K).f n)).obj (FK p n) ≤ FK p n := by
  rw [HomologicalComplex.id_f]
  exact exists_id_le _ _

/-- The identity gives the identity on `Z_r^{p,q}`. -/
@[simp]
lemma cyclesMap_id (r p n : ℤ) :
    cyclesMap (FK := FK) (FL := FK) (𝟙 K) exists_id_f_le r p n = 𝟙 _ := by
  rw [← cancel_mono (cycles K FK r p n).arrow, cyclesMap_arrow, HomologicalComplex.id_f,
    Category.comp_id, Category.id_comp]

/-- On `Z_r^{p,q}`, a composition gives the composition. -/
lemma cyclesMap_comp {M : CochainComplex A ℤ} {FM : ℤ → ∀ n : ℤ, Subobject (M.X n)}
    (φ : K ⟶ L) (hφ : ∀ p n : ℤ, («exists» (φ.f n)).obj (FK p n) ≤ FL p n)
    (ψ : L ⟶ M) (hψ : ∀ p n : ℤ, («exists» (ψ.f n)).obj (FL p n) ≤ FM p n)
    (hφψ : ∀ p n : ℤ, («exists» ((φ ≫ ψ).f n)).obj (FK p n) ≤ FM p n) (r p n : ℤ) :
    cyclesMap (φ ≫ ψ) hφψ r p n = cyclesMap φ hφ r p n ≫ cyclesMap ψ hψ r p n := by
  rw [← cancel_mono (cycles M FM r p n).arrow, cyclesMap_arrow, Category.assoc, cyclesMap_arrow,
    cyclesMap_arrow_assoc, HomologicalComplex.comp_f]

variable (hantiK : ∀ p p' n : ℤ, p ≤ p' → FK p' n ≤ FK p n)
  (hantiL : ∀ p p' n : ℤ, p ≤ p' → FL p' n ≤ FL p n)

/-- The identity gives the identity of spectral sequences. -/
lemma spectralSequenceMap_id :
    spectralSequenceMap (𝟙 K) exists_id_f_le hantiK hantiK =
      𝟙 (spectralSequence K FK hantiK) := by
  ext r hr pq : 3
  change cokernel.π _ ≫ pageObjMap _ _ r pq.1 (pq.1 + pq.2) = cokernel.π _ ≫ 𝟙 _
  rw [π_pageObjMap, cyclesMap_id, Category.id_comp, Category.comp_id]

/-- A composition gives the composition of the morphisms of spectral sequences. -/
lemma spectralSequenceMap_comp {M : CochainComplex A ℤ} {FM : ℤ → ∀ n : ℤ, Subobject (M.X n)}
    (hantiM : ∀ p p' n : ℤ, p ≤ p' → FM p' n ≤ FM p n)
    (φ : K ⟶ L) (hφ : ∀ p n : ℤ, («exists» (φ.f n)).obj (FK p n) ≤ FL p n)
    (ψ : L ⟶ M) (hψ : ∀ p n : ℤ, («exists» (ψ.f n)).obj (FL p n) ≤ FM p n)
    (hφψ : ∀ p n : ℤ, («exists» ((φ ≫ ψ).f n)).obj (FK p n) ≤ FM p n) :
    spectralSequenceMap (φ ≫ ψ) hφψ hantiK hantiM =
      spectralSequenceMap φ hφ hantiK hantiL ≫ spectralSequenceMap ψ hψ hantiL hantiM := by
  ext r hr pq : 3
  change cokernel.π _ ≫ pageObjMap _ _ r pq.1 (pq.1 + pq.2) =
    cokernel.π _ ≫ (pageObjMap φ hφ r pq.1 (pq.1 + pq.2) ≫ pageObjMap ψ hψ r pq.1 (pq.1 + pq.2))
  rw [π_pageObjMap, π_pageObjMap_assoc, π_pageObjMap, cyclesMap_comp φ hφ ψ hψ hφψ,
    Category.assoc]

end Laws

end FilteredComplexSpectralSequence

namespace CochainComplex

open FilteredComplexSpectralSequence Subobject

section FilteredMaps

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The subobject `F^pK^n` of `K^n` for a filtered complex `K`. Reducible, so that the lemmas on
subobjects given by monomorphisms apply. -/
noncomputable abbrev filtrationSubobject (M : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ) (p n : ℤ) :
    Subobject (M.X.X n) :=
  Subobject.mk ((M.filtration.ι.app (op p)).f n)

/-- The subobjects `F^pK^n` decrease with `p`. -/
lemma filtrationSubobject_antitone (M : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ) :
    ∀ p p' n : ℤ, p ≤ p' → filtrationSubobject M p' n ≤ filtrationSubobject M p n :=
  fun _ _ n hp ↦ CochainComplex.Filtered.subobject_antitone M _ (fun _ _ ↦ rfl) hp n

/-- The spectral sequence of a filtered complex. Reducible, so that the lemmas on
`spectralSequence` apply. -/
noncomputable abbrev filteredSpectralSequence (M : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ) :
    CohomologicalSpectralSequence A 0 :=
  spectralSequence M.X (filtrationSubobject M) (filtrationSubobject_antitone M)

/-- If `g ≫ f` factors through a monomorphism `g'`, then `f` maps the subobject given by `g` into
that given by `g'`. -/
lemma exists_mk_le_mk {X Y S S' : A} (f : X ⟶ Y) (g : S ⟶ X) [Mono g] (g' : S' ⟶ Y) [Mono g']
    (t : S ⟶ S') (h : t ≫ g' = g ≫ f) :
    («exists» f).obj (Subobject.mk g) ≤ Subobject.mk g' :=
  exists_le_of_comm f ((Subobject.underlyingIso g).hom ≫ t ≫ (Subobject.underlyingIso g').inv)
    (by rw [← Subobject.underlyingIso_hom_comp_eq_mk g', ← Subobject.underlyingIso_hom_comp_eq_mk g,
      Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, h, Category.assoc])

/-- A morphism of filtered complexes maps `F^pM^n` into `F^pN^n`. -/
lemma exists_filtrationSubobject_le {M N : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ} (φ : M ⟶ N)
    (p n : ℤ) :
    («exists» (φ.hom.f n)).obj (filtrationSubobject M p n) ≤ filtrationSubobject N p n :=
  exists_mk_le_mk _ _ _ ((φ.natTrans.app (op p)).f n)
    (HomologicalComplex.congr_hom (φ.comm (op p)) n)

/-- The morphism of spectral sequences given by a morphism of filtered complexes. Reducible, so
that the lemmas on `spectralSequenceMap` apply. -/
noncomputable abbrev filteredSpectralSequenceMap {M N : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ}
    (φ : M ⟶ N) : filteredSpectralSequence M ⟶ filteredSpectralSequence N :=
  spectralSequenceMap φ.hom (exists_filtrationSubobject_le φ) _ _

/-- The identity of a filtered complex gives the identity of spectral sequences. -/
lemma filteredSpectralSequenceMap_id (M : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ) :
    filteredSpectralSequenceMap (𝟙 M) = 𝟙 _ :=
  spectralSequenceMap_id _

/-- A composition of morphisms of filtered complexes gives the composition of the morphisms of
spectral sequences. -/
lemma filteredSpectralSequenceMap_comp {M N P : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ}
    (φ : M ⟶ N) (ψ : N ⟶ P) :
    filteredSpectralSequenceMap (φ ≫ ψ) =
      filteredSpectralSequenceMap φ ≫ filteredSpectralSequenceMap ψ :=
  spectralSequenceMap_comp _ _ _ _ _ _ _ _

end FilteredMaps

end CochainComplex
