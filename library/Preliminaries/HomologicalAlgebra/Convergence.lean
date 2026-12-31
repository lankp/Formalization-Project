/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/Convergence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Tactic.Ring
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Canonical
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.Tower
import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Categories.Subobject.Quotient
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.Convergence
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Defs
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality

/-!
# The stable pages of the spectral sequence of a filtered complex

Let `K` be a filtered complex. If the differentials from and to the position `(p, q)` are zero
from the page `R` on, for reasons of the filtration, then `E_R^{p,q}` is `gr^p H^{p+q}(K)`.

## Main definitions

* `CochainComplex.Filtered.IsStableFrom`: the page `R` is stable at the position `(p, q)`.
* `CochainComplex.Filtered.canonicalPageIsoGr`: the isomorphism of `E_R^{p,q}` with
  `gr^p H^{p+q}(K)`.

## Main results

* `CochainComplex.Filtered.exists_iso_cokernel_inducedFiltrationStep`: a criterion for a quotient
  of subobjects of `F^p K^n` to be `gr^p H^n(K)`.

## References

* [Stacks Project, Tag 012Q](https://stacks.math.columbia.edu/tag/012Q)
* [Stacks Project, Tag 012W](https://stacks.math.columbia.edu/tag/012W)
-/

@[expose] public section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite FilteredComplexSpectralSequence

namespace CochainComplex.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The differentials from and to the position `(p, q)` are zero from the page `R` on: the
filtration of `K^{p+q+1}` is zero at `p + r` and that of `K^{p+q-1}` is everything at `p - r + 1`,
for all `r ≥ R`. -/
def IsStableFrom (K : Filtered C) (F : ∀ (_p n : ℤ), Subobject (K.X.X n)) (p q R : ℤ) : Prop :=
  1 ≤ R ∧ (∀ r : ℤ, R ≤ r → F (p + r) (p + q + 1) = ⊥) ∧
    (∀ r : ℤ, R ≤ r → F (p - r + 1) (p + q - 1) = ⊤)

namespace IsStableFrom

variable {K : Filtered C} {F : ∀ (_p n : ℤ), Subobject (K.X.X n)} {p q R : ℤ}

/-- The page `R` is not negative. -/
lemma zero_le (h : IsStableFrom K F p q R) : 0 ≤ R := zero_le_one.trans h.1

/-- The filtration of `K^{p+q+1}` is zero at `p + R`. -/
lemma eq_bot (h : IsStableFrom K F p q R) : F (p + R) (p + q + 1) = ⊥ := h.2.1 R le_rfl

/-- The filtration of `K^{p+q-1}` is everything at `p - R + 1`. -/
lemma eq_top (h : IsStableFrom K F p q R) : F (p - R + 1) (p + q - 1) = ⊤ := h.2.2 R le_rfl

end IsStableFrom

/-- The step `F^{p+1} H^n(K)` lies in the step `F^p H^n(K)`. -/
lemma inducedFiltrationStep_succ_le (K : Filtered C) (n p : ℤ) :
    K.inducedFiltrationStep n (p + 1) ≤ K.inducedFiltrationStep n p :=
  K.inducedFiltrationStep_antitone n (Int.le_add_one le_rfl)

/-- The inclusion of the image of `H^n(F^p K)` in `H^n(K)` is that of `F^p H^n(K)`. -/
private lemma imageSubobjectIso_inv_comp_arrow (K : Filtered C) (n p : ℤ) :
    (imageSubobjectIso (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n)).inv ≫
      (K.inducedFiltrationStep n p).arrow =
      image.ι (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n) :=
  imageSubobject_arrow' _

/-- A subobject of `F^p K^n` on which the differential is zero maps to the cycles of `K` and to
`F^p H^n(K)`, compatibly. -/
lemma exists_liftCycles_toInducedFiltrationStep (K : Filtered C) (n p : ℤ)
    (F : ∀ (_p n : ℤ), Subobject (K.X.X n))
    (hF : ∀ p n : ℤ, F p n = Subobject.mk ((K.filtration.ι.app (op p)).f n))
    (P : Subobject (K.X.X n)) (hPF : P ≤ F p n) (hPd : P.arrow ≫ K.X.d n (n + 1) = 0) :
    ∃ (t : (P : C) ⟶ K.X.cycles n) (β : (P : C) ⟶ (K.inducedFiltrationStep n p : C)),
      t ≫ K.X.iCycles n = P.arrow ∧
        β ≫ (K.inducedFiltrationStep n p).arrow = t ≫ K.X.homologyπ n := by
  obtain ⟨w, hw⟩ : ∃ w : (P : C) ⟶ ((Subobject.pullback (K.X.iCycles n)).obj (F p n) : C),
      w ≫ ((Subobject.pullback (K.X.iCycles n)).obj (F p n)).arrow =
        K.X.liftCycles P.arrow (n + 1) (by simp) hPd :=
    ⟨_, Subobject.factorThru_arrow _ _ ((pullback_factors_iff _ _ _).2 (by
      rw [K.X.liftCycles_i _ (n + 1) (by simp) hPd]
      exact Subobject.factors_of_le _ hPF (Subobject.factors_self P)))⟩
  obtain ⟨b, -, hb⟩ := exists_epi_comp_image_ι_homologyMap (X := K.X)
    (K.filtration.ι.app (op p)) n ((Subobject.pullback (K.X.iCycles n)).obj (F p n)) (by rw [hF])
  refine ⟨K.X.liftCycles P.arrow (n + 1) (by simp) hPd,
    w ≫ b ≫ (imageSubobjectIso _).inv, by simp, ?_⟩
  rw [Category.assoc, Category.assoc, imageSubobjectIso_inv_comp_arrow, hb, ← Category.assoc, hw]

/-- Let `Q ≤ P` be subobjects of `F^p K^n` with `P = Ker(d) ∩ F^p K^n + Q` and
`Ker(d) ∩ Q = Ker(d) ∩ F^{p+1} K^n + Im(d) ∩ F^p K^n`. Then `P/Q` is `gr^p H^n(K)`: the class of a
cycle that lies in `P` is mapped to its class in the homology. -/
lemma exists_iso_cokernel_inducedFiltrationStep (K : Filtered C) (n p : ℤ)
    {P Q : Subobject (K.X.X n)} (h : Q ≤ P) (hP : P ≤ filtrationSubobject K p n)
    (hP₁ : kernelSubobject (K.X.d n (n + 1)) ⊓ filtrationSubobject K p n ≤ P)
    (hP₂ : P ≤ kernelSubobject (K.X.d n (n + 1)) ⊓ filtrationSubobject K p n ⊔ Q)
    (hQ : kernelSubobject (K.X.d n (n + 1)) ⊓ Q =
      kernelSubobject (K.X.d n (n + 1)) ⊓ filtrationSubobject K (p + 1) n ⊔
        imageSubobject (K.X.d (n - 1) n) ⊓ filtrationSubobject K p n) :
    ∃ e : cokernel (Subobject.ofLE Q P h) ≅
        cokernel (Subobject.ofLE (K.inducedFiltrationStep n (p + 1))
          (K.inducedFiltrationStep n p) (K.inducedFiltrationStep_succ_le n p)),
      ∀ {T : C} (x : T ⟶ (P : C)) (t : T ⟶ K.X.cycles n)
        (β : T ⟶ (K.inducedFiltrationStep n p : C)), t ≫ K.X.iCycles n = x ≫ P.arrow →
        β ≫ (K.inducedFiltrationStep n p).arrow = t ≫ K.X.homologyπ n →
        x ≫ cokernel.π (Subobject.ofLE Q P h) ≫ e.hom =
          β ≫ cokernel.π (Subobject.ofLE _ _ (K.inducedFiltrationStep_succ_le n p)) := by
  let A := (Subobject.pullback (K.X.iCycles n)).obj (filtrationSubobject K p n)
  obtain ⟨b, hb, hb'⟩ := exists_epi_comp_image_ι_homologyMap (X := K.X)
    (K.filtration.ι.app (op p)) n A rfl
  let b' : (A : C) ⟶ (K.inducedFiltrationStep n p : C) := b ≫ (imageSubobjectIso _).inv
  have hb'' : b' ≫ (K.inducedFiltrationStep n p).arrow = A.arrow ≫ K.X.homologyπ n := by
    rw [← hb', Category.assoc, imageSubobjectIso_inv_comp_arrow]
  have : Epi b' := epi_comp _ _
  have hA : P.Factors (A.arrow ≫ K.X.iCycles n) :=
    Subobject.factors_of_le _ hP₁ (mk_arrow_comp_iCycles (A := A) rfl ▸ Subobject.mk_factors_self _)
  obtain ⟨e, he⟩ := exists_iso_cokernel_gr_homology K.X n
    (filtrationSubobject_antitone K p (p + 1) n (by lia)) rfl h hP₂ hQ
    (m := (K.inducedFiltrationStep n p).arrow) (m' := (K.inducedFiltrationStep n (p + 1)).arrow)
    ((Subobject.mk_arrow _).trans (mk_image_ι_homologyMap K n (p + 1)))
    (Subobject.ofLE_arrow (K.inducedFiltrationStep_succ_le n p)) (P.factorThru _ hA)
    (P.factorThru_arrow _ hA) hb''
  refine ⟨e, fun x t β ht hβ ↦ ?_⟩
  have hw : A.Factors t := by
    rw [pullback_factors_iff, ht]
    exact Subobject.factors_of_le _ hP (Subobject.factors_comp_arrow x)
  have hx : A.factorThru t hw ≫ P.factorThru _ hA = x := by
    rw [← cancel_mono P.arrow, Category.assoc, P.factorThru_arrow, ← Category.assoc,
      A.factorThru_arrow, ht]
  have hβ' : A.factorThru t hw ≫ b' = β := by
    rw [← cancel_mono (K.inducedFiltrationStep n p).arrow, Category.assoc, hb'', ← Category.assoc,
      A.factorThru_arrow, hβ]
  rw [← hx, ← hβ', Category.assoc, Category.assoc, he]

section StablePage

variable {K : Filtered C} {p q R : ℤ} (hR : IsStableFrom K (filtrationSubobject K) p q R)

include hR

/-- On a stable page, `Z_R^{p,q} = Ker(d) ∩ F^p K^{p+q}`. -/
lemma cycles_eq_of_isStableFrom :
    cycles K.X (filtrationSubobject K) R p (p + q) =
      kernelSubobject (K.X.d (p + q) (p + q + 1)) ⊓ filtrationSubobject K p (p + q) :=
  cycles_eq_kernelSubobject_inf K _ _ (fun _ _ _ ↦ rfl) hR.eq_bot

/-- On a stable page, `D_R^{p,q} = Ker(d) ∩ F^{p+1} K^{p+q} + Im(d) ∩ F^p K^{p+q}`. -/
lemma boundaries_eq_of_isStableFrom :
    boundaries K.X (filtrationSubobject K) R p (p + q) =
      kernelSubobject (K.X.d (p + q) (p + q + 1)) ⊓ filtrationSubobject K (p + 1) (p + q) ⊔
        imageSubobject (K.X.d (p + q - 1) (p + q)) ⊓ filtrationSubobject K p (p + q) :=
  boundaries_eq_sup K _ _ (fun _ _ _ ↦ rfl) _ (fun _ _ _ ↦ rfl) hR.eq_bot hR.eq_top

/-- On a stable page, the differential of `K` is zero on `Z_R^{p,q}`. -/
lemma arrow_comp_d_eq_zero_of_isStableFrom :
    (cycles K.X (filtrationSubobject K) R p (p + q)).arrow ≫ K.X.d (p + q) (p + q + 1) = 0 :=
  Subobject.arrow_comp_eq_zero_of_le_kernelSubobject
    ((cycles_eq_of_isStableFrom hR).le.trans inf_le_left)

/-- On a stable page, `Z_R^{p,q}/(D_R^{p,q} ∩ Z_R^{p,q})` is `gr^p H^{p+q}(K)`, compatibly with the
classes of cycles. -/
lemma exists_iso_cokernel_den :
    ∃ e : cokernel (den K.X (filtrationSubobject K) R p (p + q)) ≅
        cokernel (Subobject.ofLE (K.inducedFiltrationStep (p + q) (p + 1))
          (K.inducedFiltrationStep (p + q) p) (K.inducedFiltrationStep_succ_le (p + q) p)),
      ∀ {T : C} (x : T ⟶ (cycles K.X (filtrationSubobject K) R p (p + q) : C))
        (t : T ⟶ K.X.cycles (p + q)) (β : T ⟶ (K.inducedFiltrationStep (p + q) p : C)),
        t ≫ K.X.iCycles (p + q) =
          x ≫ (cycles K.X (filtrationSubobject K) R p (p + q)).arrow →
        β ≫ (K.inducedFiltrationStep (p + q) p).arrow = t ≫ K.X.homologyπ (p + q) →
        x ≫ cokernel.π (den K.X (filtrationSubobject K) R p (p + q)) ≫ e.hom =
          β ≫ cokernel.π
            (Subobject.ofLE _ _ (K.inducedFiltrationStep_succ_le (p + q) p)) := by
  have hZ := cycles_eq_of_isStableFrom hR
  have hD := boundaries_eq_of_isStableFrom hR
  have hDZ : boundaries K.X (filtrationSubobject K) R p (p + q) ≤
      cycles K.X (filtrationSubobject K) R p (p + q) := by
    rw [hZ, hD]
    exact sup_le (inf_le_inf_left _ (filtrationSubobject_antitone K p (p + 1) _ (by lia)))
      (inf_le_inf_right _ (image_le_kernel _ _ (K.X.d_comp_d _ _ _)))
  refine exists_iso_cokernel_inducedFiltrationStep K (p + q) p inf_le_right
    (hZ.le.trans inf_le_right) hZ.ge (hZ.le.trans le_sup_left) ?_
  rw [inf_eq_left.2 hDZ, inf_eq_right.2 (hDZ.trans (hZ.le.trans inf_le_left)), hD]

end StablePage

/-- The term `E_R^{p,q}` of a stable page is `gr^p H^{p+q}(K)`. -/
noncomputable def canonicalPageIsoGr (K : Filtered C) (p q R : ℤ)
    (hR : IsStableFrom K (filtrationSubobject K) p q R) :
    ((filteredSpectralSequence K).page R hR.zero_le).X (p, q) ≅
      cokernel (Subobject.ofLE (K.inducedFiltrationStep (p + q) (p + 1))
        (K.inducedFiltrationStep (p + q) p) (K.inducedFiltrationStep_succ_le (p + q) p)) :=
  pageXIso K.X (filtrationSubobject K) (filtrationSubobject_antitone K) R p q (p + q)
    hR.zero_le rfl ≪≫ (exists_iso_cokernel_den hR).choose

/-- The isomorphism `canonicalPageIsoGr` maps the class of a cycle in `F^p K^{p+q}` to its class in
the homology. -/
@[reassoc]
lemma π_canonicalPageIsoGr (K : Filtered C) (p q R : ℤ)
    (hR : IsStableFrom K (filtrationSubobject K) p q R)
    (t : ((cycles K.X (filtrationSubobject K) R p (p + q) : Subobject (K.X.X (p + q))) : C) ⟶
      K.X.cycles (p + q))
    (ht : t ≫ K.X.iCycles (p + q) = (cycles K.X (filtrationSubobject K) R p (p + q)).arrow)
    (β : ((cycles K.X (filtrationSubobject K) R p (p + q) : Subobject (K.X.X (p + q))) : C) ⟶
      (K.inducedFiltrationStep (p + q) p : C))
    (hβ : β ≫ (K.inducedFiltrationStep (p + q) p).arrow = t ≫ K.X.homologyπ (p + q)) :
    cokernel.π (den K.X (filtrationSubobject K) R p (p + q)) ≫
        (canonicalPageIsoGr K p q R hR).hom =
      β ≫ cokernel.π (Subobject.ofLE (K.inducedFiltrationStep (p + q) (p + 1))
        (K.inducedFiltrationStep (p + q) p) (K.inducedFiltrationStep_succ_le (p + q) p)) := by
  have h := (exists_iso_cokernel_den hR).choose_spec (𝟙 _) t β (by rw [ht, Category.id_comp]) hβ
  rw [Category.id_comp] at h
  simpa [canonicalPageIsoGr] using h

end CochainComplex.Filtered
