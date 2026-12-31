/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/BoundedAboveResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.Restriction
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Resolutions of bounded above complexes by objects of a given class

## Main definitions

* `DCAG.Homology.BoundedAboveResolution.CoversEpis`: the condition on classes `R` and `G` of objects
  of an abelian category that for every epimorphism `V ⟶ W` with `W` in `R` there is a morphism
  `V' ⟶ V`, with `V'` in `G` and `R`, such that `V' ⟶ W` is an epimorphism.

## Main results

* `DCAG.Homology.BoundedAboveResolution.exists_quasiIso_isStrictlyLE_of_coversEpis`: let `R` be a
  weak Serre class, `G` a class closed under finite sums and isomorphisms, and suppose that
  `CoversEpis` holds.  Then for every complex `X` with `X^i = 0` for `i > a` and cohomology in `R`
  there is a quasi-isomorphism `Y ⟶ X` with `Y^i` in `G` for all `i` and `Y^i = 0` for `i > a`.

## References

* [Stacks project, Tag 0FCL](https://stacks.math.columbia.edu/tag/0FCL)
* [Stacks project, Tag 0960](https://stacks.math.columbia.edu/tag/0960)
* [SGA 4½, Étale cohomology, 3.1.9]
-/

universe v u

namespace CategoryTheory.ObjectProperty

open Limits ZeroObject ComplexShape

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A morphism into the target of an epimorphism factors through it after an epimorphism onto its
source. -/
private lemma exists_epi_fac_of_epi {T V W : A} (τ : T ⟶ W) (σ : V ⟶ W) [Epi σ] :
    ∃ (T' : A) (p : T' ⟶ T) (_ : Epi p) (v : T' ⟶ V), p ≫ τ = v ≫ σ :=
  ⟨pullback τ σ, pullback.fst τ σ, inferInstance, pullback.snd τ σ, pullback.condition⟩

private lemma isZero_extend_X_of_not_le (K : ChainComplex A ℕ) (a i : ℤ) (hi : ¬ i ≤ a) :
    IsZero ((K.extend (embeddingUpIntLE a)).X i) :=
  HomologicalComplex.isZero_extend_X K (embeddingUpIntLE a) i
    (fun n ↦ by rw [embeddingUpIntLE_f]; lia)

private lemma embeddingUpIntLE_f_toNat {a i : ℤ} (hi : i ≤ a) :
    (embeddingUpIntLE a).f (a - i).toNat = i := by
  rw [embeddingUpIntLE_f]; lia
section Desc

variable (X : CochainComplex A ℤ) (K : ChainComplex A ℕ) (a : ℤ)
  (φ : K ⟶ X.restriction (embeddingUpIntLE a))

/-- The component in degree `i` of `descExtend`. -/
private noncomputable def descF (i : ℤ) : (K.extend (embeddingUpIntLE a)).X i ⟶ X.X i :=
  if hi : i ≤ a then
    (K.extendXIso _ (embeddingUpIntLE_f_toNat hi)).hom ≫ φ.f (a - i).toNat ≫
      (X.restrictionXIso _ (embeddingUpIntLE_f_toNat hi)).hom
  else 0

/-- The component of `descExtend` in the degree `i` that corresponds to `n : ℕ` is `φ.f n`. -/
private lemma descF_eq {n : ℕ} {i : ℤ} (h : (embeddingUpIntLE a).f n = i) :
    descF X K a φ i =
      (K.extendXIso _ h).hom ≫ φ.f n ≫ (X.restrictionXIso _ h).hom := by
  have hi : i ≤ a := by rw [embeddingUpIntLE_f] at h; lia
  have h1 : descF X K a φ i = (K.extendXIso _ (embeddingUpIntLE_f_toNat hi)).hom ≫
      φ.f (a - i).toNat ≫ (X.restrictionXIso _ (embeddingUpIntLE_f_toNat hi)).hom :=
    dite_eq_left hi
  obtain rfl : (a - i).toNat = n :=
    (embeddingUpIntLE a).injective_f ((embeddingUpIntLE_f_toNat hi).trans h.symm)
  rw [h1]

private lemma descF_eq_zero {i : ℤ} (hi : ¬ i ≤ a) : descF X K a φ i = 0 := dite_eq_right hi

/-- If `X` is zero in degrees `> a`, then the maps `descF X K a φ i` commute with the differentials.
-/
private lemma descF_comm [X.IsStrictlyLE a] (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
    descF X K a φ i ≫ X.d i j = (K.extend (embeddingUpIntLE a)).d i j ≫ descF X K a φ j := by
  change i + 1 = j at hij
  by_cases hi : i ≤ a
  · have hn := embeddingUpIntLE_f_toNat (a := a) hi
    by_cases hj : j ≤ a
    · have hm := embeddingUpIntLE_f_toNat (a := a) hj
      obtain ⟨m, hm2⟩ : ∃ m : ℕ, (a - j).toNat = m := ⟨_, rfl⟩
      rw [hm2] at hm
      rw [show (a - i).toNat = m + 1 by lia] at hn
      rw [descF_eq X K a φ hn, descF_eq X K a φ hm,
        HomologicalComplex.extend_d_eq K (embeddingUpIntLE a) hn hm]
      have hc := φ.comm (m + 1) m
      rw [HomologicalComplex.restriction_d_eq X (embeddingUpIntLE a) hn hm] at hc
      have hc' : φ.f (m + 1) ≫ (X.restrictionXIso (embeddingUpIntLE a) hn).hom ≫ X.d i j =
          K.d (m + 1) m ≫ φ.f m ≫ (X.restrictionXIso (embeddingUpIntLE a) hm).hom := by
        rw [← Category.assoc (K.d (m + 1) m), ← hc]; simp
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [hc']
    · rw [(X.isZero_of_isStrictlyLE a j (by lia)).eq_of_tgt (X.d i j) 0, comp_zero,
        descF_eq_zero X K a φ hj, comp_zero]
  · rw [descF_eq_zero X K a φ hi, zero_comp,
      (isZero_extend_X_of_not_le K a i hi).eq_of_src
          ((K.extend (embeddingUpIntLE a)).d i j) 0, zero_comp]

/-- Let `X` be zero in degrees `> a`. The morphism to `X` from the extension of `K` given by a
morphism from `K` to the restriction of `X`. -/
private noncomputable def descExtend [X.IsStrictlyLE a] :
    K.extend (embeddingUpIntLE a) ⟶ X where
  f i := descF X K a φ i
  comm' i j hij := descF_comm X K a φ i j hij

/-- The components of `descExtend` are the maps `descF`. -/
private lemma descExtend_f [X.IsStrictlyLE a] (i : ℤ) :
    (descExtend X K a φ).f i = descF X K a φ i := rfl
end Desc

end CategoryTheory.ObjectProperty

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Homology.BoundedAboveResolution

open ZeroObject ComplexShape

variable {A : Type*} [Category A] [Abelian A]

/-- The classes `R` and `G` of objects of an abelian category satisfy: for every epimorphism `f : V
⟶ W` with `W` in `R` there is a morphism `g : V' ⟶ V`, with `V'` in `G` and `R`, such that `g ≫ f`
is an epimorphism. -/
def CoversEpis (R : ObjectProperty A) (G : A → Prop) : Prop :=
  ∀ ⦃V W : A⦄ (f : V ⟶ W), Epi f → R W →
    ∃ (V' : A) (g : V' ⟶ V), G V' ∧ R V' ∧ Epi (g ≫ f)

/-- The sequence `X^(i-1) ⟶ Z^i ⟶ H^i` is exact. -/
private lemma exact_toCycles_homologyπ (X : CochainComplex A ℤ) (i : ℤ) :
    (ShortComplex.mk (X.toCycles (i - 1) i) (X.homologyπ i)
      (X.toCycles_comp_homologyπ _ _)).Exact :=
  ShortComplex.exact_of_g_is_cokernel _ (X.homologyIsCokernel (i - 1) i (by simp))

/-- A morphism of complexes `φ : Y ⟶ X` is an epimorphism on `H^i` if there is a morphism `γ` from
an object `C` to the cycles of `Y` such that `C ⟶ H^i(X)` is an epimorphism. -/
private lemma epi_homologyMap_of_cover {X Y : CochainComplex A ℤ} (φ : Y ⟶ X) (i : ℤ) {C : A}
    (γ : C ⟶ Y.X i) (c : C ⟶ X.cycles i) (hγd : γ ≫ Y.d i (i + 1) = 0)
    (hγc : c ≫ X.iCycles i = γ ≫ φ.f i) (hce : Epi (c ≫ X.homologyπ i)) :
    Epi (HomologicalComplex.homologyMap φ i) := by
  have hnext : (ComplexShape.up ℤ).next i = i + 1 := by simp
  have hlift : Y.liftCycles γ (i + 1) hnext hγd ≫ HomologicalComplex.cyclesMap φ i = c := by
    rw [← cancel_mono (X.iCycles i)]
    simp [hγc]
  have : (Y.liftCycles γ (i + 1) hnext hγd ≫ Y.homologyπ i) ≫
      HomologicalComplex.homologyMap φ i = c ≫ X.homologyπ i := by
    rw [Category.assoc, HomologicalComplex.homologyπ_naturality, reassoc_of% hlift]
  exact epi_of_epi_fac this

/-- A morphism of complexes `φ : Y ⟶ X` is a monomorphism on `H^i` if every cycle of `Y` whose image
in `X` is a boundary is a boundary after an epimorphism onto its source. -/
private lemma mono_homologyMap_of_cover {X Y : CochainComplex A ℤ} (φ : Y ⟶ X) (i : ℤ)
    (hcov : ∀ ⦃T : A⦄ (t : T ⟶ Y.X i), t ≫ Y.d i (i + 1) = 0 →
      (∃ u : T ⟶ X.X (i - 1), t ≫ φ.f i = u ≫ X.d (i - 1) i) →
      ∃ (T' : A) (p : T' ⟶ T) (_ : Epi p) (s : T' ⟶ Y.X (i - 1)),
        p ≫ t = s ≫ Y.d (i - 1) i) :
    Mono (HomologicalComplex.homologyMap φ i) := by
  rw [Preadditive.mono_iff_cancel_zero]
  intro T t ht
  obtain ⟨T₀, π, hπ, q, hq⟩ := ObjectProperty.exists_epi_fac_of_epi t (Y.homologyπ i)
  have hz : (q ≫ HomologicalComplex.cyclesMap φ i) ≫ X.homologyπ i = 0 := by
    rw [Category.assoc, ← HomologicalComplex.homologyπ_naturality, ← reassoc_of% hq, ht,
      comp_zero]
  obtain ⟨W, e, he, u, hu⟩ := (ShortComplex.exact_iff_exact_up_to_refinements _).1
    (exact_toCycles_homologyπ X i) (q ≫ HomologicalComplex.cyclesMap φ i) hz
  obtain ⟨T', p, hp, s, hs⟩ := hcov ((e ≫ q) ≫ Y.iCycles i) (by simp)
    ⟨u, by simpa using congr($hu ≫ X.iCycles i)⟩
  have key : (p ≫ e ≫ q) ≫ Y.homologyπ i = 0 := by
    have h1 : p ≫ e ≫ q = s ≫ Y.toCycles (i - 1) i := by
      rw [← cancel_mono (Y.iCycles i)]
      simpa using hs
    rw [h1, Category.assoc, Y.toCycles_comp_homologyπ, comp_zero]
  rw [← cancel_epi (p ≫ e ≫ π), comp_zero, Category.assoc, Category.assoc, hq]
  simpa using key

section Resolution

variable (R : ObjectProperty A) [R.IsWeakSerreClass] (G : A → Prop) (X : CochainComplex A ℤ)

/-- The data produced by one step of the descending induction: an object `Y₀` of the ambient
class, a differential `d₀` into the previous layer, a map `f₀` to the degree-`i` term of `X`
commuting with the differentials, a witness that `Y₀` covers the degree-`i` cohomology of `X`,
and the property that every cocycle of the previous layer whose image in `X` is a boundary is,
up to refinement, a boundary of `d₀`. -/
private structure StepData (i j : ℤ) {Y₁ Y₂ : A} (d₁ : Y₁ ⟶ Y₂) (f₁ : Y₁ ⟶ X.X j) where
  /-- The new layer. -/
  Y₀ : A
  /-- The new layer lies in the ambient class. -/
  hY₀ : R Y₀
  /-- The differential into the previous layer. -/
  d₀ : Y₀ ⟶ Y₁
  /-- The map to the degree-`i` term of `X`. -/
  f₀ : Y₀ ⟶ X.X i
  /-- The composite of two consecutive differentials vanishes. -/
  zero : d₀ ≫ d₁ = 0
  /-- The maps to `X` commute with the differentials. -/
  comm : f₀ ≫ X.d i j = d₀ ≫ f₁
  /-- The new layer covers the degree-`i` cohomology of `X`. -/
  epiH : ∃ (C : A) (γ : C ⟶ Y₀) (c : C ⟶ X.cycles i), γ ≫ d₀ = 0 ∧
    c ≫ X.iCycles i = γ ≫ f₀ ∧ Epi (c ≫ X.homologyπ i)
  /-- Cocycles of the previous layer which become boundaries in `X` are, up to refinement,
  boundaries of `d₀`. -/
  cover : ∀ ⦃T : A⦄ (t : T ⟶ Y₁), t ≫ d₁ = 0 → (∃ u : T ⟶ X.X i, t ≫ f₁ = u ≫ X.d i j) →
    ∃ (T' : A) (p : T' ⟶ T) (_ : Epi p) (s : T' ⟶ Y₀), p ≫ t = s ≫ d₀

/-- Let `c` be the morphism from the kernel of `d₁` to the cycles of `X` that `f₁` induces. A
cocycle `t` whose image in `X` is a boundary factors through the kernel of the class of `c` in
cohomology. -/
private lemma exists_fac_kernel_homologyπ {i j : ℤ} {Y₁ Y₂ : A} {d₁ : Y₁ ⟶ Y₂} {f₁ : Y₁ ⟶ X.X j}
    {c : kernel d₁ ⟶ X.cycles j} (hc : c ≫ X.iCycles j = kernel.ι d₁ ≫ f₁) {T : A} {t : T ⟶ Y₁}
    (ht : t ≫ d₁ = 0) {v : T ⟶ X.X i} (hv : t ≫ f₁ = v ≫ X.d i j) :
    ∃ w : T ⟶ kernel (c ≫ X.homologyπ j), w ≫ kernel.ι _ ≫ kernel.ι d₁ = t := by
  have hk : kernel.lift d₁ t ht ≫ c = v ≫ X.toCycles i j := by
    rw [← cancel_mono (X.iCycles j), Category.assoc, hc, Category.assoc, X.toCycles_i,
      kernel.lift_ι_assoc, hv]
  exact ⟨kernel.lift _ (kernel.lift d₁ t ht) (by
    rw [← Category.assoc, hk, Category.assoc, X.toCycles_comp_homologyπ, comp_zero]), by simp⟩

/-- There is an object `E` of `G` and `R` with morphisms to `Y₁` and `X^i`, compatible with the
differentials, through which every cycle of `Y₁` whose image in `X` is a boundary factors after an
epimorphism onto its source. -/
private lemma exists_prop_boundary_cover (hP : CoversEpis R G)
    (hX : ∀ k, R (X.homology k)) (i j : ℤ) (hij : i + 1 = j)
    {Y₁ Y₂ : A} (hY₁ : R Y₁) (hY₂ : R Y₂) (d₁ : Y₁ ⟶ Y₂)
    (f₁ : Y₁ ⟶ X.X j) (f₂ : Y₂ ⟶ X.X (j + 1))
    (hcomm : f₁ ≫ X.d j (j + 1) = d₁ ≫ f₂) :
    ∃ (E : A) (_ : G E) (_ : R E) (dE : E ⟶ Y₁) (fE : E ⟶ X.X i),
      dE ≫ d₁ = 0 ∧ fE ≫ X.d i j = dE ≫ f₁ ∧
      ∀ ⦃T : A⦄ (t : T ⟶ Y₁), t ≫ d₁ = 0 →
        (∃ u : T ⟶ X.X i, t ≫ f₁ = u ≫ X.d i j) →
        ∃ (T' : A) (p : T' ⟶ T) (_ : Epi p) (s : T' ⟶ E), p ≫ t = s ≫ dE := by
  let c := X.liftCycles (kernel.ι d₁ ≫ f₁) (j + 1) (by simp) (by simp [hcomm])
  have hc : c ≫ X.iCycles j = kernel.ι d₁ ≫ f₁ := X.liftCycles_i _ _ _ _
  obtain ⟨W, e, he, u, hu⟩ := (ShortComplex.exact_iff_exact_up_to_refinements _).1
    (exact_toCycles_homologyπ X j) (kernel.ι (c ≫ X.homologyπ j) ≫ c)
    ((Category.assoc _ _ _).trans (kernel.condition _))
  obtain ⟨E, σ, hGE, hE, _⟩ :=
    hP e inferInstance (R.prop_kernel _ (R.prop_kernel d₁ hY₁ hY₂) (hX j))
  obtain rfl : i = j - 1 := by lia
  have h : e ≫ kernel.ι _ ≫ kernel.ι d₁ ≫ f₁ = u ≫ X.d (j - 1) j := by
    simpa [hc] using congr($hu ≫ X.iCycles j)
  refine ⟨E, hGE, hE, σ ≫ e ≫ kernel.ι _ ≫ kernel.ι d₁, σ ≫ u, by simp, by simp [h], ?_⟩
  rintro T t ht ⟨v, hv⟩
  obtain ⟨w, hw⟩ := exists_fac_kernel_homologyπ X hc ht hv
  obtain ⟨T', p, hp, s, hs⟩ := ObjectProperty.exists_epi_fac_of_epi w (σ ≫ e)
  refine ⟨T', p, hp, s, ?_⟩
  rw [← hw]
  simpa using congr($hs ≫ kernel.ι _ ≫ kernel.ι d₁)

/-- The next term exists: it is the sum of an object of `G` that maps onto `H^i(X)` and the object
`E` of `exists_prop_boundary_cover`. -/
private lemma nonempty_stepData (hP : CoversEpis R G)
    (hQbiprod : ∀ ⦃C E : A⦄, G C → G E → G (C ⊞ E))
    (hX : ∀ i, R (X.homology i)) (i j : ℤ) (hij : i + 1 = j)
    {Y₁ Y₂ : A} (hY₁ : R Y₁) (hY₂ : R Y₂) (d₁ : Y₁ ⟶ Y₂)
    (f₁ : Y₁ ⟶ X.X j) (f₂ : Y₂ ⟶ X.X (j + 1))
    (hcomm : f₁ ≫ X.d j (j + 1) = d₁ ≫ f₂) :
    Nonempty {s : StepData R X i j d₁ f₁ // G s.Y₀} := by
  obtain ⟨C, γ, hQC, hC, hγ⟩ := hP (X.homologyπ i) inferInstance (hX i)
  obtain ⟨E, hQE, hE, dE, fE, hdE, hfE, hcov⟩ :=
    exists_prop_boundary_cover R G X hP hX i j hij hY₁ hY₂ d₁ f₁ f₂ hcomm
  let s : StepData R X i j d₁ f₁ :=
    { Y₀ := C ⊞ E
      hY₀ := R.prop_biprod hC hE
      d₀ := biprod.desc 0 dE
      f₀ := biprod.desc (γ ≫ X.iCycles i) fE
      zero := by apply biprod.hom_ext' <;> simp [hdE]
      comm := by apply biprod.hom_ext' <;> simp [hfE]
      epiH := ⟨C, biprod.inl, γ, by simp, by simp, hγ⟩
      cover := by
        intro T t ht hu
        obtain ⟨T', p, hp, s, hs⟩ := hcov t ht hu
        exact ⟨T', p, hp, s ≫ biprod.inr, by simpa using hs⟩ }
  exact ⟨⟨s, hQbiprod hQC hQE⟩⟩

/-- The state carried by the descending induction at degree `i`: the layer `Y` in degree `i`,
its map `f` to `X`, and the previous layer `Z` with its own map to `X`. -/
private structure Layer (i : ℤ) where
  /-- The layer in degree `i`. -/
  Y : A
  /-- The layer lies in the ambient class. -/
  hY : R Y
  /-- The layer lies in `G`. -/
  hQ : G Y
  /-- Its map to the degree-`i` term of `X`. -/
  f : Y ⟶ X.X i
  /-- The layer in degree `i + 1`. -/
  Z : A
  /-- It lies in the ambient class. -/
  hZ : R Z
  /-- Its map to the degree-`i + 1` term of `X`. -/
  Zf : Z ⟶ X.X (i + 1)
  /-- The differential. -/
  d : Y ⟶ Z
  /-- The maps to `X` commute with the differentials. -/
  comm : f ≫ X.d i (i + 1) = d ≫ Zf

/-- The layer which starts the induction, in the degree just above the bound. -/
private def Layer.zero (i : ℤ) (hQzero : G (0 : A)) : Layer R G X i where
  Y := 0
  hY := R.prop_zero
  hQ := hQzero
  f := 0
  Z := 0
  hZ := R.prop_zero
  Zf := 0
  d := 0
  comm := by simp

/-- The step data chosen at a layer. -/
private def Layer.step {i j : ℤ}
    (s : Layer R G X j) (hij : i + 1 = j) (hP : CoversEpis R G)
    (hQbiprod : ∀ ⦃C E : A⦄, G C → G E → G (C ⊞ E))
    (hX : ∀ k, R (X.homology k)) :
    {d : StepData R X i j s.d s.f // G d.Y₀} :=
  (nonempty_stepData R G X hP hQbiprod hX i j hij s.hY s.hZ s.d s.f s.Zf s.comm).some

/-- The layer one degree lower. -/
private def Layer.next {i j : ℤ}
    (s : Layer R G X j) (hij : i + 1 = j) (hP : CoversEpis R G)
    (hQbiprod : ∀ ⦃C E : A⦄, G C → G E → G (C ⊞ E))
    (hX : ∀ k, R (X.homology k)) : Layer R G X i := by
  let d := Layer.step R G X s hij hP hQbiprod hX
  let e := X.XIsoOfEq hij.symm
  exact
    { Y := d.val.Y₀
      hY := d.val.hY₀
      hQ := d.property
      f := d.val.f₀
      Z := s.Y
      hZ := s.hY
      Zf := s.f ≫ e.hom
      d := d.val.d₀
      comm := by
        calc
          d.val.f₀ ≫ X.d i (i + 1) = d.val.f₀ ≫ (X.d i j ≫ e.hom) := by
            rw [← X.d_comp_XIsoOfEq_hom hij.symm i]
          _ = d.val.d₀ ≫ s.f ≫ e.hom := by
            rw [← Category.assoc, d.val.comm]
            simp [Category.assoc] }

/-- The degree of the layer preceding the `n`-th one. -/
private def prevDeg (a : ℤ) : ℕ → ℤ
  | 0 => a - ((0 : ℕ) : ℤ) + 1
  | n + 1 => a - (n : ℤ)

private lemma layerAdjacency (a : ℤ) (n : ℕ) :
    a - ((n + 1 : ℕ) : ℤ) + 1 = prevDeg a (n + 1) := by
  simp [prevDeg]
  lia

section

variable (hP : CoversEpis R G) (hQzero : G (0 : A))
  (hQbiprod : ∀ ⦃C E : A⦄, G C → G E → G (C ⊞ E)) (hX : ∀ i, R (X.homology i)) (a : ℤ)

/-- The `n`-th layer of the resolution, in degree `a - n`. -/
private def layer : (n : ℕ) → Layer R G X (a - (n : ℤ))
  | 0 => Layer.next R G X (Layer.zero R G X (prevDeg a 0) hQzero)
      (by simp [prevDeg]) hP hQbiprod hX
  | n + 1 => Layer.next R G X (layer n) (layerAdjacency a n) hP hQbiprod hX

/-- The layer preceding the `n`-th one. -/
private def prevLayer : (n : ℕ) → Layer R G X (prevDeg a n)
  | 0 => Layer.zero R G X (prevDeg a 0) hQzero
  | n + 1 => layer R G X hP hQzero hQbiprod hX a n

/-- The step data used to build the `n`-th layer. -/
private def layerStep (n : ℕ) :
    {d : StepData R X (a - (n : ℤ)) (prevDeg a n)
      (prevLayer R G X hP hQzero hQbiprod hX a n).d
      (prevLayer R G X hP hQzero hQbiprod hX a n).f // G d.Y₀} :=
  match n with
  | 0 => Layer.step R G X (Layer.zero R G X (prevDeg a 0) hQzero)
      (by simp [prevDeg]) hP hQbiprod hX
  | n + 1 => Layer.step R G X (layer R G X hP hQzero hQbiprod hX a n)
      (layerAdjacency a n) hP hQbiprod hX

/-- The differential of the resolution, from the `n + 1`-st to the `n`-th layer. -/
private def layerD (n : ℕ) :
    (layer R G X hP hQzero hQbiprod hX a (n + 1)).Y ⟶
      (layer R G X hP hQzero hQbiprod hX a n).Y :=
  (layer R G X hP hQzero hQbiprod hX a (n + 1)).d

/-- The resolution, as a `ℕ`-indexed chain complex of layers. -/
private def resolution : ChainComplex A ℕ :=
  ChainComplex.of (fun n ↦ (layer R G X hP hQzero hQbiprod hX a n).Y)
    (layerD R G X hP hQzero hQbiprod hX a)
    (by
      intro n
      change (layerStep R G X hP hQzero hQbiprod hX a (n + 2)).val.d₀ ≫
        (layerStep R G X hP hQzero hQbiprod hX a (n + 1)).val.d₀ = 0
      exact (layerStep R G X hP hQzero hQbiprod hX a (n + 2)).val.zero)

private lemma resolution_d (n : ℕ) :
    (resolution R G X hP hQzero hQbiprod hX a).d (n + 1) n =
      layerD R G X hP hQzero hQbiprod hX a n := by
  unfold resolution
  exact ChainComplex.of_d
    (fun n ↦ (layer R G X hP hQzero hQbiprod hX a n).Y)
    (layerD R G X hP hQzero hQbiprod hX a) n

/-- The map from the resolution to the restriction of `X`. -/
private def resolutionHom :
    resolution R G X hP hQzero hQbiprod hX a ⟶ X.restriction (embeddingUpIntLE a) where
  f n := (layer R G X hP hQzero hQbiprod hX a n).f
  comm' n m hnm := by
    obtain rfl : n = m + 1 := hnm.symm
    rw [resolution_d]
    change (layer R G X hP hQzero hQbiprod hX a (m + 1)).f ≫
      X.d (a - ((m + 1 : ℕ) : ℤ)) (a - (m : ℤ)) =
        layerD R G X hP hQzero hQbiprod hX a m ≫
          (layer R G X hP hQzero hQbiprod hX a m).f
    simpa [embeddingUpIntLE_f, prevDeg, layerD, layerStep, prevLayer, layer, Layer.next] using
      (layerStep R G X hP hQzero hQbiprod hX a (m + 1)).val.comm

/-- The identification of a term of the extended resolution with a layer. -/
private def layerExtendXIso {n : ℕ} {i : ℤ} (h : (embeddingUpIntLE a).f n = i) :
    ((resolution R G X hP hQzero hQbiprod hX a).extend (embeddingUpIntLE a)).X i ≅
      (layer R G X hP hQzero hQbiprod hX a n).Y :=
  (resolution R G X hP hQzero hQbiprod hX a).extendXIso (embeddingUpIntLE a) h

private lemma resolution_extend_d_eq (n : ℕ) {i j : ℤ}
    (hi : (embeddingUpIntLE a).f (n + 1) = i) (hj : (embeddingUpIntLE a).f n = j) :
    ((resolution R G X hP hQzero hQbiprod hX a).extend (embeddingUpIntLE a)).d i j =
      (layerExtendXIso R G X hP hQzero hQbiprod hX a hi).hom ≫
        layerD R G X hP hQzero hQbiprod hX a n ≫
        (layerExtendXIso R G X hP hQzero hQbiprod hX a hj).inv := by
  rw [← resolution_d]
  exact HomologicalComplex.extend_d_eq _ _ hi hj

private lemma descExtend_resolution_f [X.IsStrictlyLE a] (n : ℕ) :
    (ObjectProperty.descExtend X (resolution R G X hP hQzero hQbiprod hX a) a
      (resolutionHom R G X hP hQzero hQbiprod hX a)).f (a - (n : ℤ)) =
      (layerExtendXIso R G X hP hQzero hQbiprod hX a (embeddingUpIntLE_f a n)).hom ≫
        (layer R G X hP hQzero hQbiprod hX a n).f := by
  have h : (resolutionHom R G X hP hQzero hQbiprod hX a).f n ≫
      (X.restrictionXIso (embeddingUpIntLE a) (embeddingUpIntLE_f a n)).hom =
      (layer R G X hP hQzero hQbiprod hX a n).f := Category.comp_id _
  rw [ObjectProperty.descExtend_f,
    ObjectProperty.descF_eq X (resolution R G X hP hQzero hQbiprod hX a) a
      (resolutionHom R G X hP hQzero hQbiprod hX a) (embeddingUpIntLE_f a n), h]
  rfl

private lemma layer_epiH (n : ℕ) :
    ∃ (C : A) (γ : C ⟶ (layer R G X hP hQzero hQbiprod hX a n).Y)
      (c : C ⟶ X.cycles (a - (n : ℤ))),
      γ ≫ (layer R G X hP hQzero hQbiprod hX a n).d = 0 ∧
      c ≫ X.iCycles (a - (n : ℤ)) = γ ≫ (layer R G X hP hQzero hQbiprod hX a n).f ∧
      Epi (c ≫ X.homologyπ (a - (n : ℤ))) := by
  cases n with
  | zero => exact (layerStep R G X hP hQzero hQbiprod hX a 0).val.epiH
  | succ n => exact (layerStep R G X hP hQzero hQbiprod hX a (n + 1)).val.epiH

private lemma layer_cover (n : ℕ) ⦃T : A⦄
    (t : T ⟶ (layer R G X hP hQzero hQbiprod hX a n).Y)
    (ht : t ≫ (layer R G X hP hQzero hQbiprod hX a n).d = 0)
    (hu : ∃ u : T ⟶ X.X (a - ((n + 1 : ℕ) : ℤ)),
      t ≫ (layer R G X hP hQzero hQbiprod hX a n).f =
        u ≫ X.d (a - ((n + 1 : ℕ) : ℤ)) (a - (n : ℤ))) :
    ∃ (T' : A) (p : T' ⟶ T) (_ : Epi p)
      (s : T' ⟶ (layer R G X hP hQzero hQbiprod hX a (n + 1)).Y),
      p ≫ t = s ≫ layerD R G X hP hQzero hQbiprod hX a n := by
  obtain ⟨T', p, hp, s, hs⟩ :=
    (layerStep R G X hP hQzero hQbiprod hX a (n + 1)).val.cover t ht hu
  refine ⟨T', p, hp, s, ?_⟩
  simpa [layerD, layerStep, prevLayer, layer, Layer.next] using hs

private lemma comp_extend_d_eq_zero (n : ℕ) {C : A}
    (γ : C ⟶ (layer R G X hP hQzero hQbiprod hX a n).Y)
    (hγd : γ ≫ (layer R G X hP hQzero hQbiprod hX a n).d = 0) :
    (γ ≫ (layerExtendXIso R G X hP hQzero hQbiprod hX a (embeddingUpIntLE_f a n)).inv) ≫
      ((resolution R G X hP hQzero hQbiprod hX a).extend (embeddingUpIntLE a)).d
        (a - (n : ℤ)) (a - (n : ℤ) + 1) = 0 := by
  cases n with
  | zero =>
      exact (ObjectProperty.isZero_extend_X_of_not_le
        (resolution R G X hP hQzero hQbiprod hX a) a _ (by lia)).eq_of_tgt _ 0
  | succ m =>
      have h2 : (embeddingUpIntLE a).f m = a - ((m + 1 : ℕ) : ℤ) + 1 := by
        rw [embeddingUpIntLE_f]; lia
      have hγd' : γ ≫ layerD R G X hP hQzero hQbiprod hX a m = 0 := by
        change γ ≫ (layer R G X hP hQzero hQbiprod hX a (m + 1)).d = 0
        exact hγd
      rw [resolution_extend_d_eq R G X hP hQzero hQbiprod hX a m
        (embeddingUpIntLE_f a (m + 1)) h2]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc, hγd', zero_comp]

private lemma comp_layer_d_eq_zero (n : ℕ) ⦃T : A⦄
    (t : T ⟶ ((resolution R G X hP hQzero hQbiprod hX a).extend
      (embeddingUpIntLE a)).X (a - (n : ℤ)))
    (ht : t ≫ ((resolution R G X hP hQzero hQbiprod hX a).extend
      (embeddingUpIntLE a)).d (a - (n : ℤ)) (a - (n : ℤ) + 1) = 0) :
    (t ≫ (layerExtendXIso R G X hP hQzero hQbiprod hX a (embeddingUpIntLE_f a n)).hom) ≫
      (layer R G X hP hQzero hQbiprod hX a n).d = 0 := by
  cases n with
  | zero =>
      exact (isZero_zero A).eq_of_tgt _ 0
  | succ m =>
      have h2 : (embeddingUpIntLE a).f m = a - ((m + 1 : ℕ) : ℤ) + 1 := by
        rw [embeddingUpIntLE_f]; lia
      change _ ≫ layerD R G X hP hQzero hQbiprod hX a m = 0
      rw [resolution_extend_d_eq R G X hP hQzero hQbiprod hX a m
        (embeddingUpIntLE_f a (m + 1)) h2] at ht
      rw [← cancel_mono (layerExtendXIso R G X hP hQzero hQbiprod hX a h2).inv, zero_comp]
      simp only [Category.assoc] at ht ⊢
      exact ht

/-- The terms of the resolution lie in `G`. -/
private lemma prop_resolution_extend (hQiso : ∀ ⦃V W : A⦄ (e : V ⟶ W), IsIso e → G V → G W)
    (i : ℤ) :
    G (((resolution R G X hP hQzero hQbiprod hX a).extend (embeddingUpIntLE a)).X i) := by
  by_cases hi : i ≤ a
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = a - (n : ℤ) := ⟨(a - i).toNat, by lia⟩
    exact hQiso (layerExtendXIso R G X hP hQzero hQbiprod hX a (embeddingUpIntLE_f a n)).inv
      inferInstance (layer R G X hP hQzero hQbiprod hX a n).hQ
  · exact hQiso ((isZero_zero _).iso (ObjectProperty.isZero_extend_X_of_not_le _ a i hi)).hom
      inferInstance hQzero

/-- The morphism from the resolution to `X` is an epimorphism on cohomology. -/
private lemma epi_homologyMap_resolution [X.IsStrictlyLE a] (i : ℤ) :
    Epi (HomologicalComplex.homologyMap (ObjectProperty.descExtend X
      (resolution R G X hP hQzero hQbiprod hX a) a
      (resolutionHom R G X hP hQzero hQbiprod hX a)) i) := by
  by_cases hi : i ≤ a
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = a - (n : ℤ) := ⟨(a - i).toNat, by lia⟩
    obtain ⟨C, γ, c, hγd, hγc, hce⟩ := layer_epiH R G X hP hQzero hQbiprod hX a n
    refine epi_homologyMap_of_cover _ _ (γ ≫ (layerExtendXIso R G X hP hQzero hQbiprod hX a
      (embeddingUpIntLE_f a n)).inv) c
      (comp_extend_d_eq_zero R G X hP hQzero hQbiprod hX a n γ hγd) ?_ hce
    rw [descExtend_resolution_f]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact hγc
  · exact (X.isZero_of_isLE a i (by lia)).epi _

/-- A cycle of the resolution whose image in `X` is a boundary is a boundary after an epimorphism
onto its source. -/
private lemma resolution_cover [X.IsStrictlyLE a] (n : ℕ) ⦃T : A⦄
    (t : T ⟶ ((resolution R G X hP hQzero hQbiprod hX a).extend (embeddingUpIntLE a)).X (a - n))
    (ht : t ≫ ((resolution R G X hP hQzero hQbiprod hX a).extend
      (embeddingUpIntLE a)).d (a - n) (a - n + 1) = 0)
    (hu : ∃ u : T ⟶ X.X (a - n - 1), t ≫ (ObjectProperty.descExtend X
      (resolution R G X hP hQzero hQbiprod hX a) a
      (resolutionHom R G X hP hQzero hQbiprod hX a)).f (a - n) = u ≫ X.d (a - n - 1) (a - n)) :
    ∃ (T' : A) (p : T' ⟶ T) (_ : Epi p) (s : T' ⟶
      ((resolution R G X hP hQzero hQbiprod hX a).extend (embeddingUpIntLE a)).X (a - n - 1)),
      p ≫ t = s ≫ ((resolution R G X hP hQzero hQbiprod hX a).extend
        (embeddingUpIntLE a)).d (a - n - 1) (a - n) := by
  have h1 : (embeddingUpIntLE a).f (n + 1) = a - (n : ℤ) - 1 := by
    rw [embeddingUpIntLE_f]; lia
  obtain ⟨u, hu⟩ := hu
  obtain ⟨T', p, hp, s, hs⟩ := layer_cover R G X hP hQzero hQbiprod hX a n
    (t ≫ (layerExtendXIso R G X hP hQzero hQbiprod hX a (embeddingUpIntLE_f a n)).hom)
    (comp_layer_d_eq_zero R G X hP hQzero hQbiprod hX a n t ht)
    ⟨u ≫ (X.XIsoOfEq (show a - (n : ℤ) - 1 = a - ((n + 1 : ℕ) : ℤ) by lia)).hom, by
      rw [descExtend_resolution_f] at hu
      simp only [Category.assoc] at hu ⊢
      rw [HomologicalComplex.XIsoOfEq_hom_comp_d]
      exact hu⟩
  refine ⟨T', p, hp, s ≫ (layerExtendXIso R G X hP hQzero hQbiprod hX a h1).inv, ?_⟩
  rw [resolution_extend_d_eq R G X hP hQzero hQbiprod hX a n h1 (embeddingUpIntLE_f a n)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← hs]
  simp

/-- The morphism from the resolution to `X` is a monomorphism on cohomology. -/
private lemma mono_homologyMap_resolution [X.IsStrictlyLE a] (i : ℤ) :
    Mono (HomologicalComplex.homologyMap (ObjectProperty.descExtend X
      (resolution R G X hP hQzero hQbiprod hX a) a
      (resolutionHom R G X hP hQzero hQbiprod hX a)) i) := by
  by_cases hi : i ≤ a
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = a - (n : ℤ) := ⟨(a - i).toNat, by lia⟩
    exact mono_homologyMap_of_cover _ _ (resolution_cover R G X hP hQzero hQbiprod hX a n)
  · exact (CochainComplex.isZero_of_isLE _ a i (by lia)).mono _

end

/-- Let `R` be a weak Serre class in an abelian category and `G` a class of objects that contains
zero and is closed under sums and isomorphisms. Suppose that for every epimorphism `V ⟶ W` with `W`
in `R` there is a morphism `V' ⟶ V`, with `V'` in `G` and `R`, such that `V' ⟶ W` is an epimorphism.
Then for every complex `X` with `X^i = 0` for `i > a` and cohomology in `R` there is a
quasi-isomorphism `Y ⟶ X` with `Y^i` in `G` for all `i` and `Y^i = 0` for `i > a`. -/
theorem exists_quasiIso_isStrictlyLE_of_coversEpis
    (hP : CoversEpis R G) (hQzero : G (0 : A))
    (hQbiprod : ∀ ⦃C E : A⦄, G C → G E → G (C ⊞ E))
    (hQiso : ∀ ⦃V W : A⦄ (e : V ⟶ W), IsIso e → G V → G W)
    (a : ℤ) [X.IsStrictlyLE a] (hX : ∀ i, R (X.homology i)) :
    ∃ (Y : CochainComplex A ℤ) (_ : Y.IsStrictlyLE a) (f : Y ⟶ X) (_ : QuasiIso f),
      ∀ i, G (Y.X i) := by
  refine ⟨_, inferInstance, ObjectProperty.descExtend X (resolution R G X hP hQzero hQbiprod hX a) a
    (resolutionHom R G X hP hQzero hQbiprod hX a), ⟨fun i ↦ ?_⟩,
    prop_resolution_extend R G X hP hQzero hQbiprod hX a hQiso⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := epi_homologyMap_resolution R G X hP hQzero hQbiprod hX a i
  have := mono_homologyMap_resolution R G X hP hQzero hQbiprod hX a i
  exact isIso_of_mono_of_epi _

end Resolution

end DCAG.Homology.BoundedAboveResolution

end
