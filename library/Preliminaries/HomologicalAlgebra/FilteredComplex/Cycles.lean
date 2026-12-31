/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/FilteredComplex/Cycles.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Preliminaries.Categories.Subobject.Quotient

/-!
# Cycles and boundaries of a filtered complex

For a complex `K` with a decreasing filtration `F`, the spectral sequence is given by the
subobjects `Z_r^{p,n} = F^p ∩ d⁻¹(F^{p+r})` and
`D_r^{p,n} = Z_{r-1}^{p+1,n} + d(Z_{r-1}^{p-r+1,n-1})` of `K^n`.

## Main definitions

* `FilteredComplexSpectralSequence.cycles`, `FilteredComplexSpectralSequence.boundaries`: the
  subobjects `Z_r^{p,n}` and `D_r^{p,n}`.
* `FilteredComplexSpectralSequence.kernelNumerator`: the elements of `Z_r^{p,n}` whose
  differential is in `D_r ∩ Z_r`.

## Main results

* `FilteredComplexSpectralSequence.kernelNumerator_eq`: the kernel of the differential of the page
  `r` is given by `Z_{r+1} + (D_r ∩ Z_r)`.
* `FilteredComplexSpectralSequence.boundaries_succ_inf_eq`:
  `Z_{r+1} ∩ ((D_r ∩ Z_r) + d(Z_r^{p-r,n-1})) = D_{r+1} ∩ Z_{r+1}`.

## References

* [Stacks Project, Tag 012K](https://stacks.math.columbia.edu/tag/012K)
-/

@[expose] public section

section

universe v u

namespace CategoryTheory.Subobject

open Limits ZeroObject

variable {C : Type u} [Category.{v} C] [Abelian C]

section GaloisConnection

variable {X Y Z : C}

/-- The preimage of a subobject under the zero morphism is the whole object. -/
lemma pullback_zero_obj (Q : Subobject Y) : (Subobject.pullback (0 : X ⟶ Y)).obj Q = ⊤ := by
  have hsub : ∀ P : Subobject (0 : C), P = ⊤ := fun P ↦
    top_le_iff.1 (Subobject.le_of_factors ((Subobject.factors_iff _ _).2
      ⟨0, (isZero_zero C).eq_of_tgt _ _⟩))
  have h : (0 : X ⟶ Y) = (0 : X ⟶ (0 : C)) ≫ (0 : (0 : C) ⟶ Y) := by simp
  rw [h, Subobject.pullback_comp, hsub ((Subobject.pullback (0 : (0 : C) ⟶ Y)).obj Q),
    Subobject.pullback_top]

/-- The subobject `P` lies in the preimage of `Q` under `f` if and only if the restriction of `f`
to `P` factors through `Q`. -/
lemma le_pullback_iff (f : X ⟶ Y) (P : Subobject X) (Q : Subobject Y) :
    P ≤ (Subobject.pullback f).obj Q ↔ Q.Factors (P.arrow ≫ f) :=
  ⟨fun h ↦ (pullback_factors_iff f Q _).mp
      (Subobject.factors_of_le _ h (Subobject.factors_self P)),
   fun h ↦ Subobject.le_of_factors ((pullback_factors_iff f Q _).mpr h)⟩

/-- If `f(P) ≤ Q`, then the restriction of `f` to `P` factors through `Q`. -/
lemma factors_arrow_comp_of_exists_le (f : X ⟶ Y) {P : Subobject X} {Q : Subobject Y}
    (h : (Subobject.exists f).obj P ≤ Q) : Q.Factors (P.arrow ≫ f) :=
  (le_pullback_iff f P Q).1 ((Subobject.exists_le_iff_le_pullback f P Q).1 h)

/-- The restriction of `f` to `P` factors through `f(P)`. -/
lemma factors_arrow_comp (f : X ⟶ Y) (P : Subobject X) :
    ((Subobject.exists f).obj P).Factors (P.arrow ≫ f) :=
  factors_arrow_comp_of_exists_le f le_rfl

/-- If `f ≫ g = 0`, then `f(P)` lies in the preimage under `g` of every subobject. -/
lemma exists_le_pullback_of_comp_eq_zero {f : X ⟶ Y} {g : Y ⟶ Z} (h : f ≫ g = 0)
    (P : Subobject X) (Q : Subobject Z) :
    (Subobject.exists f).obj P ≤ (Subobject.pullback g).obj Q := by
  rw [Subobject.exists_le_iff_le_pullback, ← Subobject.pullback_comp, h, pullback_zero_obj]
  exact le_top

end GaloisConnection

end CategoryTheory.Subobject

namespace FilteredComplexSpectralSequence

open CategoryTheory Limits Subobject

variable {C : Type u} [Category.{v} C] [Abelian C]

section Cycles

variable (K : CochainComplex C ℤ) (F : ∀ (_p n : ℤ), Subobject (K.X n))

/-- The subobject `Z_r^{p,n} = F^p ∩ d⁻¹(F^{p+r})` of `K^n`. -/
noncomputable def cycles (r p n : ℤ) : Subobject (K.X n) :=
  F p n ⊓ (Subobject.pullback (K.d n (n + 1))).obj (F (p + r) (n + 1))

/-- The subobject `D_r^{p,n} = Z_{r-1}^{p+1,n} + d(Z_{r-1}^{p-r+1,n-1})` of `K^n`. -/
noncomputable def boundaries (r p n : ℤ) : Subobject (K.X n) :=
  cycles K F (r - 1) (p + 1) n ⊔
    (Subobject.exists (K.d (n - 1) n)).obj (cycles K F (r - 1) (p - r + 1) (n - 1))

/-- A subobject of `F^p` whose differential lies in `F^{p+r}` is contained in `Z_r^{p,n}`. -/
lemma le_cycles {r p n : ℤ} {P : Subobject (K.X n)} (h₁ : P ≤ F p n)
    (h₂ : P ≤ (Subobject.pullback (K.d n (n + 1))).obj (F (p + r) (n + 1))) :
    P ≤ cycles K F r p n := by
  rw [cycles]
  exact _root_.le_inf h₁ h₂

/-- The differential maps `Z_r^{p,n}` to `Z_r^{p+r,n+1}`. -/
lemma exists_cycles_le (r p n : ℤ) :
    (Subobject.exists (K.d n (n + 1))).obj (cycles K F r p n)
      ≤ cycles K F r (p + r) (n + 1) := by
  simp only [cycles]
  refine _root_.le_inf ?_ ?_
  · rw [Subobject.exists_le_iff_le_pullback]
    exact _root_.inf_le_right
  · exact exists_le_pullback_of_comp_eq_zero (K.d_comp_d _ _ _) _ _

/-- The differential maps `D_r^{p,n}` to `D_r^{p+r,n+1}`. -/
lemma exists_boundaries_le (r p n : ℤ) :
    (Subobject.exists (K.d n (n + 1))).obj (boundaries K F r p n)
      ≤ boundaries K F r (p + r) (n + 1) := by
  have e1 : n + 1 - 1 = n := by lia
  have e2 : p + r - r + 1 = p + 1 := by lia
  have hb : boundaries K F r (p + r) (n + 1) =
      cycles K F (r - 1) (p + r + 1) (n + 1) ⊔
        (Subobject.exists (K.d n (n + 1))).obj (cycles K F (r - 1) (p + 1) n) := by
    unfold boundaries
    rw [e1, e2]
  rw [hb]
  unfold boundaries
  rw [(Subobject.existsPullbackAdj (K.d n (n + 1))).gc.l_sup]
  refine _root_.sup_le _root_.le_sup_right ?_
  rw [Subobject.exists_le_iff_le_pullback]
  exact exists_le_pullback_of_comp_eq_zero (K.d_comp_d _ _ _) _ _

end Cycles

end FilteredComplexSpectralSequence

end

section

universe v u

namespace CategoryTheory.Subobject

open Limits Preadditive

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- If `f ≫ g = 0`, then `g` is zero on `f(P)`. -/
theorem exists_arrow_comp_eq_zero {X Y Z : A} {f : X ⟶ Y} {g : Y ⟶ Z} (h : f ≫ g = 0)
    (P : Subobject X) : ((Subobject.exists f).obj P).arrow ≫ g = 0 :=
  (Subobject.bot_factors_iff_zero _).1
    ((le_pullback_iff g _ _).1 (exists_le_pullback_of_comp_eq_zero h P ⊥))

/-- For `W ≤ N ≤ Z`, the composition `W ⟶ N ⟶ Z ⟶ Z/W` is zero. -/
theorem quotientMap_wellDef {X : A} {W N Z : Subobject X} (hWN : W ≤ N) (hNZ : N ≤ Z) :
    Subobject.ofLE W N hWN ≫ Subobject.ofLE N Z hNZ
        ≫ cokernel.π (Subobject.ofLE W Z (hWN.trans hNZ)) = 0 := by
  rw [← Category.assoc, Subobject.ofLE_comp_ofLE, cokernel.condition]

/-- The morphism `N/W ⟶ Z/W` for `W ≤ N ≤ Z`. -/
noncomputable def quotientMap {X : A} {W N Z : Subobject X} (hWN : W ≤ N) (hNZ : N ≤ Z) :
    cokernel (Subobject.ofLE W N hWN) ⟶ cokernel (Subobject.ofLE W Z (hWN.trans hNZ)) :=
  cokernel.desc _ (Subobject.ofLE N Z hNZ ≫ cokernel.π _) (quotientMap_wellDef hWN hNZ)

/-- The projection to `N/W` followed by `N/W ⟶ Z/W` is `N ⟶ Z ⟶ Z/W`. -/
@[reassoc (attr := simp)]
theorem π_quotientMap {X : A} {W N Z : Subobject X} (hWN : W ≤ N) (hNZ : N ≤ Z) :
    cokernel.π (Subobject.ofLE W N hWN) ≫ quotientMap hWN hNZ =
      Subobject.ofLE N Z hNZ ≫ cokernel.π (Subobject.ofLE W Z (hWN.trans hNZ)) := by
  rw [quotientMap, cokernel.π_desc]

/-- The morphism `N/W ⟶ Z/W` is a monomorphism. -/
instance mono_quotientMap {X : A} {W N Z : Subobject X} (hWN : W ≤ N) (hNZ : N ≤ Z) :
    Mono (quotientMap hWN hNZ) := by
  rw [Preadditive.mono_iff_cancel_zero]
  intro R g hg
  obtain ⟨R', w, hw, t, fac⟩ := surjective_up_to_refinements_of_epi
    (cokernel.π (Subobject.ofLE W N hWN)) g
  refine zero_of_epi_comp w ?_
  rw [fac]
  refine (comp_cokernel_π_eq_zero_iff _ (Subobject.ofLE_arrow hWN) t).2 ?_
  have h2 : (t ≫ Subobject.ofLE N Z hNZ)
      ≫ cokernel.π (Subobject.ofLE W Z (hWN.trans hNZ)) = 0 := by
    rw [Category.assoc, ← π_quotientMap hWN hNZ, ← Category.assoc, ← fac, Category.assoc, hg,
      comp_zero]
  have h3 := (comp_cokernel_π_eq_zero_iff _ (Subobject.ofLE_arrow (hWN.trans hNZ)) _).1 h2
  rwa [Category.assoc, Subobject.ofLE_arrow] at h3

/-- For `W ≤ W' ≤ N`, the composition `W ⟶ N ⟶ N/W'` is zero. -/
theorem enlargeDen_wellDef {X : A} {W W' N : Subobject X} (hWW' : W ≤ W') (hW'N : W' ≤ N) :
    Subobject.ofLE W N (hWW'.trans hW'N) ≫ cokernel.π (Subobject.ofLE W' N hW'N) = 0 := by
  rw [← Subobject.ofLE_comp_ofLE _ _ _ hWW' hW'N, Category.assoc, cokernel.condition, comp_zero]

/-- The morphism `N/W ⟶ N/W'` for `W ≤ W' ≤ N`. -/
noncomputable def enlargeDen {X : A} {W W' N : Subobject X} (hWW' : W ≤ W') (hW'N : W' ≤ N) :
    cokernel (Subobject.ofLE W N (hWW'.trans hW'N)) ⟶ cokernel (Subobject.ofLE W' N hW'N) :=
  cokernel.desc _ (cokernel.π (Subobject.ofLE W' N hW'N)) (enlargeDen_wellDef hWW' hW'N)

/-- The projection to `N/W` followed by `N/W ⟶ N/W'` is the projection to `N/W'`. -/
@[reassoc (attr := simp)]
theorem π_enlargeDen {X : A} {W W' N : Subobject X} (hWW' : W ≤ W') (hW'N : W' ≤ N) :
    cokernel.π (Subobject.ofLE W N (hWW'.trans hW'N)) ≫ enlargeDen hWW' hW'N =
      cokernel.π (Subobject.ofLE W' N hW'N) := by
  rw [enlargeDen, cokernel.π_desc]

/-- The morphism `N/W ⟶ N/W'` is an epimorphism. -/
instance epi_enlargeDen {X : A} {W W' N : Subobject X} (hWW' : W ≤ W') (hW'N : W' ≤ N) :
    Epi (enlargeDen hWW' hW'N) :=
  epi_of_epi_fac (π_enlargeDen hWW' hW'N)

/-- A morphism to `N/W` is zero in `N/W'` if every lift of it to `N`, after an epimorphism,
factors through `W'`. -/
theorem comp_enlargeDen_eq_zero_of_factors {X : A} {W W' N : Subobject X}
    (hWW' : W ≤ W') (hW'N : W' ≤ N) {T : A}
    (y : T ⟶ cokernel (Subobject.ofLE W N (hWW'.trans hW'N)))
    (h : ∀ {T' : A} (t : T' ⟶ (N : A)) (w : T' ⟶ T), Epi w →
      w ≫ y = t ≫ cokernel.π (Subobject.ofLE W N (hWW'.trans hW'N)) →
      W'.Factors (t ≫ N.arrow)) :
    y ≫ enlargeDen hWW' hW'N = 0 := by
  obtain ⟨T', w, hw, t, fac⟩ := surjective_up_to_refinements_of_epi
    (cokernel.π (Subobject.ofLE W N (hWW'.trans hW'N))) y
  refine zero_of_epi_comp w ?_
  rw [← Category.assoc, fac, Category.assoc, π_enlargeDen]
  exact (comp_cokernel_π_eq_zero_iff _ (Subobject.ofLE_arrow hW'N) t).2 (h t w hw fac)

end CategoryTheory.Subobject

namespace FilteredComplexSpectralSequence

open CategoryTheory Limits Preadditive Subobject

variable {A : Type u} [Category.{v} A] [Abelian A] (K : CochainComplex A ℤ)
  (F : ∀ (_p n : ℤ), Subobject (K.X n))

/-- The subobject of the elements of `Z_r^{p,n}` whose differential lies in
`D_r^{p+r,n+1} ∩ Z_r^{p+r,n+1}`. -/
noncomputable def kernelNumerator (r p n : ℤ) : Subobject (K.X n) :=
  cycles K F r p n ⊓
    (Subobject.pullback (K.d n (n + 1))).obj
      (boundaries K F r (p + r) (n + 1) ⊓ cycles K F r (p + r) (n + 1))

/-- The differential maps `Z_{r+1}^{p,n}` to `Z_{r-1}^{p+r+1,n+1}`. -/
lemma exists_cycles_succ_le (r p n : ℤ) :
    (Subobject.exists (K.d n (n + 1))).obj (cycles K F (r + 1) p n) ≤
      cycles K F (r - 1) (p + r + 1) (n + 1) := by
  have hix : p + (r + 1) = p + r + 1 := by lia
  refine le_cycles K F ?_ ?_
  · rw [Subobject.exists_le_iff_le_pullback, cycles, hix]
    exact _root_.inf_le_right
  · exact exists_le_pullback_of_comp_eq_zero (K.d_comp_d _ _ _) _ _

/-- The differential maps `Z_{r+1}^{p,n}` to `D_r^{p+r,n+1}`. -/
lemma exists_cycles_succ_le_boundaries (r p n : ℤ) :
    (Subobject.exists (K.d n (n + 1))).obj (cycles K F (r + 1) p n) ≤
      boundaries K F r (p + r) (n + 1) := by
  refine (exists_cycles_succ_le K F r p n).trans ?_
  unfold boundaries
  exact _root_.le_sup_left

/-- For a decreasing filtration, `Z_{r'}^{p',n} ≤ Z_r^{p,n}` if `p ≤ p'` and `p + r ≤ p' + r'`. -/
theorem cycles_mono (hanti : ∀ p p' m : ℤ, p ≤ p' → F p' m ≤ F p m) {r r' p p' : ℤ} (n : ℤ)
    (hp : p ≤ p') (hpr : p + r ≤ p' + r') : cycles K F r' p' n ≤ cycles K F r p n := by
  simp only [cycles]
  exact _root_.le_inf (_root_.inf_le_left.trans (hanti _ _ _ hp))
    (_root_.inf_le_right.trans ((Subobject.pullback _).monotone (hanti _ _ _ hpr)))

/-- For a decreasing filtration, `Z_{r+1}^{p,n} ≤ Z_r^{p,n}`. -/
lemma cycles_succ_le (hanti : ∀ p p' m : ℤ, p ≤ p' → F p' m ≤ F p m) (r p n : ℤ) :
    cycles K F (r + 1) p n ≤ cycles K F r p n :=
  cycles_mono K F hanti n le_rfl (by lia)

/-- The subobjects `Z_{r+1}` and `D_r ∩ Z_r` lie in the kernel of the differential of the page
`r`. -/
lemma le_kernelNumerator (hanti : ∀ p p' m : ℤ, p ≤ p' → F p' m ≤ F p m) (r p n : ℤ) :
    cycles K F (r + 1) p n ⊔ (boundaries K F r p n ⊓ cycles K F r p n) ≤
      kernelNumerator K F r p n := by
  rw [kernelNumerator]
  refine
    _root_.sup_le (_root_.le_inf (cycles_succ_le K F hanti r p n) ?_)
      (_root_.le_inf _root_.inf_le_right ?_)
  · rw [← Subobject.exists_le_iff_le_pullback]
    exact
      _root_.le_inf (exists_cycles_succ_le_boundaries K F r p n)
        (((Subobject.exists _).monotone (cycles_succ_le K F hanti r p n)).trans
          (exists_cycles_le K F r p n))
  · rw [← Subobject.exists_le_iff_le_pullback]
    exact
      _root_.le_inf
        (((Subobject.exists _).monotone _root_.inf_le_left).trans (exists_boundaries_le K F r p n))
        (((Subobject.exists _).monotone _root_.inf_le_right).trans (exists_cycles_le K F r p n))

/-- A morphism `g` to `K^n` factors through `Z_r^{p,n}` if `g` factors through `F^p` and `g ≫ d`
factors through `F^{p+r}`. -/
theorem cycles_factors {r p n : ℤ} {T : A} (g : T ⟶ K.X n) (h1 : (F p n).Factors g)
    (h2 : (F (p + r) (n + 1)).Factors (g ≫ K.d n (n + 1))) : (cycles K F r p n).Factors g := by
  rw [cycles]
  exact (Subobject.inf_factors _).2 ⟨h1, (pullback_factors_iff _ _ _).2 h2⟩

/-- The subobject `Z_r^{p,n}` lies in `F^p`. -/
theorem cycles_le_F (r p n : ℤ) : cycles K F r p n ≤ F p n := by
  rw [cycles]; exact _root_.inf_le_left

/-- For a decreasing filtration, `Z_{r-1}^{p+1,n} ≤ Z_r^{p,n}`. -/
theorem cycles_pred_succ_le (hanti : ∀ p p' m : ℤ, p ≤ p' → F p' m ≤ F p m) (r p n : ℤ) :
    cycles K F (r - 1) (p + 1) n ≤ cycles K F r p n :=
  cycles_mono K F hanti n (by lia) (by lia)

/-- The subobject `kernelNumerator` lies in `Z_r^{p,n}`. -/
theorem kernelNumerator_le_cycles (r p n : ℤ) : kernelNumerator K F r p n ≤ cycles K F r p n := by
  rw [kernelNumerator]; exact _root_.inf_le_left

/-- The kernel of the differential of the page `r` lies in `Z_{r+1} + (D_r ∩ Z_r)`. -/
theorem kernelNumerator_le (hanti : ∀ p p' m : ℤ, p ≤ p' → F p' m ≤ F p m) (r p n : ℤ) :
    kernelNumerator K F r p n ≤
      cycles K F (r + 1) p n ⊔ (boundaries K F r p n ⊓ cycles K F r p n) := by
  have h : boundaries K F r (p + r) (n + 1) = cycles K F (r - 1) (p + r + 1) (n + 1) ⊔
      (Subobject.exists (K.d n (n + 1))).obj (cycles K F (r - 1) (p + 1) n) := by
    rw [boundaries, show n + 1 - 1 = n by lia, show p + r - r + 1 = p + 1 by lia]
  have hB := cycles_pred_succ_le K F hanti r p n
  calc kernelNumerator K F r p n
      ≤ cycles K F r p n ⊓ (Subobject.pullback (K.d n (n + 1))).obj
          (boundaries K F r (p + r) (n + 1)) :=
        inf_le_inf_left _ ((Subobject.pullback _).monotone _root_.inf_le_left)
    _ = (cycles K F r p n ⊓ (Subobject.pullback (K.d n (n + 1))).obj
          (cycles K F (r - 1) (p + r + 1) (n + 1))) ⊔ cycles K F (r - 1) (p + 1) n := by
        rw [h, Abelian.Subobject.pullback_sup_exists, inf_sup_assoc_of_le _ hB]
    _ ≤ _ := sup_le_sup
        (le_cycles K F (_root_.inf_le_left.trans (cycles_le_F K F r p n))
          (_root_.inf_le_right.trans ((Subobject.pullback _).monotone
            ((cycles_le_F K F _ _ _).trans (hanti _ _ _ (by lia))))))
        (_root_.le_inf (by rw [boundaries]; exact _root_.le_sup_left) hB)

/-- For a decreasing filtration, the kernel of the differential of the page `r` is given by
`Z_{r+1} + (D_r ∩ Z_r)`. -/
theorem kernelNumerator_eq (hanti : ∀ p p' m : ℤ, p ≤ p' → F p' m ≤ F p m) (r p n : ℤ) :
    kernelNumerator K F r p n =
      cycles K F (r + 1) p n ⊔ (boundaries K F r p n ⊓ cycles K F r p n) :=
  le_antisymm (kernelNumerator_le K F hanti r p n) (le_kernelNumerator K F hanti r p n)

/-- The subobject `D_{r+1}^{p,n}` is `Z_r^{p+1,n} + d(Z_r^{p-r,n-1})`. -/
theorem boundaries_succ_eq (r p n : ℤ) :
    boundaries K F (r + 1) p n =
      cycles K F r (p + 1) n ⊔
        (Subobject.exists (K.d (n - 1) n)).obj (cycles K F r (p - r) (n - 1)) := by
  rw [boundaries, show r + 1 - 1 = r from by lia, show p - (r + 1) + 1 = p - r from by lia]

/-- The subobject `D_{r+1} ∩ Z_{r+1}` lies in `(D_r ∩ Z_r) + d(Z_r^{p-r,n-1})`. -/
theorem boundaries_succ_inf_le (hanti : ∀ p p' m : ℤ, p ≤ p' → F p' m ≤ F p m) (r p n : ℤ) :
    boundaries K F (r + 1) p n ⊓ cycles K F (r + 1) p n ≤
      (boundaries K F r p n ⊓ cycles K F r p n) ⊔
        (Subobject.exists (K.d (n - 1) n)).obj (cycles K F r (p - r) (n - 1)) := by
  rw [boundaries_succ_eq]
  refine _root_.inf_le_left.trans (_root_.sup_le ?_ _root_.le_sup_right)
  refine _root_.le_sup_of_le_left (_root_.le_inf ?_ ?_)
  · rw [boundaries]
    exact _root_.le_sup_of_le_left (cycles_mono K F hanti n (by lia) (by lia))
  · exact cycles_mono K F hanti n (by lia) (by lia)

/-- The differential maps `Z_r^{p,n}` to `Z_r^{p+r,n'}` for `n' = n + 1`. -/
theorem exists_cycles_le' (r p n n' : ℤ) (h : n' = n + 1) :
    (Subobject.exists (K.d n n')).obj (cycles K F r p n) ≤ cycles K F r (p + r) n' := by
  subst h; exact exists_cycles_le K F r p n

/-- The subobject `d(Z_r^{p-r,n-1})` lies in `Z_{r+1}^{p,n}`. -/
theorem exists_cycles_le_cycles_succ (r p n : ℤ) :
    (Subobject.exists (K.d (n - 1) n)).obj (cycles K F r (p - r) (n - 1))
      ≤ cycles K F (r + 1) p n := by
  refine le_cycles K F ?_ ?_
  · have h := exists_cycles_le' K F r (p - r) (n - 1) n (by lia)
    rw [show p - r + r = p by lia] at h
    exact h.trans (cycles_le_F K F r p n)
  · rw [le_pullback_iff, exists_arrow_comp_eq_zero (K.d_comp_d _ _ _)]
    exact Subobject.factors_zero

/-- The subobject `Z_{r+1} ∩ ((D_r ∩ Z_r) + d(Z_r^{p-r,n-1}))` lies in `D_{r+1}`. -/
theorem le_boundaries_succ (hanti : ∀ p p' m : ℤ, p ≤ p' → F p' m ≤ F p m) (r p n : ℤ) :
    cycles K F (r + 1) p n ⊓
        ((boundaries K F r p n ⊓ cycles K F r p n) ⊔
          (Subobject.exists (K.d (n - 1) n)).obj (cycles K F r (p - r) (n - 1))) ≤
      boundaries K F (r + 1) p n := by
  have hV := exists_cycles_le_cycles_succ K F r p n
  have hV' : (Subobject.exists (K.d (n - 1) n)).obj (cycles K F (r - 1) (p - r + 1) (n - 1)) ≤
      (Subobject.exists (K.d (n - 1) n)).obj (cycles K F r (p - r) (n - 1)) :=
    (Subobject.exists _).monotone (cycles_mono K F hanti (n - 1) (by lia) (by lia))
  rw [boundaries_succ_eq, ← inf_sup_assoc_of_le _ hV]
  refine _root_.sup_le ((inf_le_inf_left _ _root_.inf_le_left).trans ?_) _root_.le_sup_right
  rw [boundaries, ← inf_sup_assoc_of_le _ (hV'.trans hV)]
  refine sup_le_sup (le_cycles K F (_root_.inf_le_right.trans (cycles_le_F K F _ _ _)) ?_) hV'
  rw [show p + 1 + r = p + (r + 1) by lia]
  exact _root_.inf_le_left.trans (by rw [cycles]; exact _root_.inf_le_right)

/-- For a decreasing filtration, `Z_{r+1} ∩ ((D_r ∩ Z_r) + d(Z_r^{p-r,n-1})) = D_{r+1} ∩ Z_{r+1}`.
-/
theorem boundaries_succ_inf_eq (hanti : ∀ p p' m : ℤ, p ≤ p' → F p' m ≤ F p m) (r p n : ℤ) :
    cycles K F (r + 1) p n ⊓
        ((boundaries K F r p n ⊓ cycles K F r p n) ⊔
          (Subobject.exists (K.d (n - 1) n)).obj (cycles K F r (p - r) (n - 1))) =
      boundaries K F (r + 1) p n ⊓ cycles K F (r + 1) p n :=
  le_antisymm (_root_.le_inf (le_boundaries_succ K F hanti r p n) _root_.inf_le_left)
    (_root_.le_inf _root_.inf_le_right (boundaries_succ_inf_le K F hanti r p n))

/-- The sum of `Z_{r+1}`, `D_r ∩ Z_r` and `d(Z_r^{p-r,n-1})` is the kernel of the differential of
the page `r`. -/
theorem cycles_succ_sup_eq_kernelNumerator (hanti : ∀ p p' m : ℤ, p ≤ p' → F p' m ≤ F p m)
    (r p n : ℤ) :
    cycles K F (r + 1) p n
        ⊔ ((boundaries K F r p n ⊓ cycles K F r p n)
          ⊔ (Subobject.exists (K.d (n - 1) n)).obj (cycles K F r (p - r) (n - 1)))
      = kernelNumerator K F r p n := by
  rw [kernelNumerator_eq K F hanti r p n, ← _root_.sup_assoc]
  exact _root_.sup_eq_left.2
    ((exists_cycles_le_cycles_succ K F r p n).trans _root_.le_sup_left)

end FilteredComplexSpectralSequence

end
