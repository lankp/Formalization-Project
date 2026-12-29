/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/AcyclicObjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Fractions
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Constructor
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Acyclic objects for an additive functor

Let `F : C ⥤ D` be an additive functor of abelian categories.

## Main definitions

* `CategoryTheory.Functor.rightAcyclic`: an object `A` computes `RF`, as a complex in degree `0`.
* `CategoryTheory.Functor.RightAcyclicCriterion.termwise`: the bounded below complexes with terms in
  a class of objects.

## Main results

* `CategoryTheory.Functor.le_rightAcyclic`: the objects of a class `I` are right acyclic if every
  object embeds into an object of `I` and, for every short exact sequence `0 → X₁ → X₂ → X₃ → 0`
  with `X₁`, `X₂` in `I`, `X₃` is in `I` and `F` preserves its exactness.
* `CategoryTheory.Functor.hasPointwiseRightDerivedFunctor_and_le_rightAcyclic`: `RF` then exists on
  `D⁺(C)`.

## References

* [Stacks Project, Tag 0157](https://stacks.math.columbia.edu/tag/0157)
* [Stacks Project, Tag 05T8](https://stacks.math.columbia.edu/tag/05T8)
-/

section

@[expose] public section

universe w w' v v' u u'

namespace CategoryTheory.Functor

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]

/-- An object `A` of an abelian category `C` is **right acyclic** for an additive functor
`F : C ⥤ D` to an abelian category, or **acyclic for `RF`**, if the complex `A[0]` with `A` in
degree zero computes the right derived functor `RF` of `F : K⁺(C) ⥤ D⁺(D)`, that is, if the
canonical map `α_{A[0]} : F(A[0]) ⟶ RF(Qh(A[0]))`, the unit of `RF` at `A[0]`, is an
isomorphism. -/
@[stacks 0157 "(3), with `RF` Mathlib's `Functor.totalRightDerived` on `K⁺(C)`; the source's
  formulation, for a partially defined `RF`, is `Functor.IsRightAcyclic`", sga "4 XVII 1.2.3"
  "(ii)", sga "4 V 0.4"]
public def rightAcyclic (F : C ⥤ D) [F.Additive]
    [(F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso C)] : ObjectProperty C := fun A ↦
  IsIso (((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
    DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).app
    ((HomotopyCategory.Plus.singleFunctor C 0).obj A))

/-- **Right acyclicity is invariant under isomorphism.** Isomorphic objects give isomorphic
objects of `K⁺(C)` when placed in degree zero, and the unit of the right derived functor is
natural, so it is invertible at one exactly when it is at the other. -/
public instance rightAcyclic_isClosedUnderIsomorphisms (F : C ⥤ D) [F.Additive]
    [(F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso C)] :
    (F.rightAcyclic).IsClosedUnderIsomorphisms where
  of_iso e hA :=
    (NatTrans.isIso_app_iff_of_iso _ ((HomotopyCategory.Plus.singleFunctor C 0).mapIso e)).1 hA

end CategoryTheory.Functor

end

end

section

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe w w' v v' u u'

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D]

section

open HomologicalComplex ZeroObject

namespace RightAcyclicCriterion

/-- The short exact sequence `Y ⟶ Y ⟶ Z` puts every zero object in `I`. -/
public lemma zero_mem (F : C ⥤ D) [F.Additive] (I : ObjectProperty C)
    (hI₁ : ∀ X : C, ∃ (Y : C) (_ : I Y) (i : X ⟶ Y), Mono i)
    (hI₂ : ∀ S : ShortComplex C, S.ShortExact → I S.X₁ → I S.X₂ →
      I S.X₃ ∧ (S.map F).ShortExact) {Z : C} (hZ : IsZero Z) : I Z := by
  obtain ⟨Y, hY, i, hi⟩ := hI₁ Z
  exact (hI₂ (ShortComplex.mk (𝟙 Y) (0 : Y ⟶ Z) (by simp))
    { exact := (ShortComplex.exact_iff_epi _ rfl).2 inferInstance
      epi_g := hZ.epi _ } hY hY).1

/-- In an acyclic complex the differential surjects onto the next cycles. -/
private lemma epi_toCycles (K : CochainComplex C ℤ) (hK : K.Acyclic) {m n : ℤ} (h : m + 1 = n) :
    Epi (K.toCycles m n) := by
  subst h
  have h : Epi (K.toCycles ((ComplexShape.up ℤ).prev (m + 1)) (m + 1)) :=
    (hK (m + 1)).epi_toCycles
  rwa [show (ComplexShape.up ℤ).prev (m + 1) = m by simp] at h

/-- The short exact sequences used to induct on the cycles of an acyclic complex. -/
private lemma cycles_shortExact (K : CochainComplex C ℤ) (hK : K.Acyclic) (n : ℤ) :
    (ShortComplex.mk (K.iCycles n) (K.toCycles n (n + 1))
      (by simp [← cancel_mono (K.iCycles (n + 1))])).ShortExact := by
  have := epi_toCycles K hK (rfl : n + 1 = n + 1)
  refine { exact := ?_ }
  let S := ShortComplex.mk (K.iCycles n) (K.d n (n + 1)) (K.iCycles_d _ _)
  let φ : ShortComplex.mk (K.iCycles n) (K.toCycles n (n + 1))
      (by simp [← cancel_mono (K.iCycles (n + 1))]) ⟶ S :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := K.iCycles (n + 1)
      comm₂₃ := by simp [S] }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
    (ShortComplex.exact_of_f_is_kernel S (K.cyclesIsKernel n (n + 1) (by simp)))

/-- Starting below the bound, the cycles belong to `I`, and their short exact sequences
remain exact after applying `F`. -/
private lemma map_acyclic (F : C ⥤ D) [F.Additive] (I : ObjectProperty C)
    (hI₀ : ∀ {Z : C}, IsZero Z → I Z)
    (hI₂ : ∀ S : ShortComplex C, S.ShortExact → I S.X₁ → I S.X₂ →
      I S.X₃ ∧ (S.map F).ShortExact)
    (K : CochainComplex C ℤ) (a : ℤ) [K.IsStrictlyGE a]
    (hK : K.Acyclic) (hIK : ∀ n, I (K.X n)) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  have hcycles : ∀ n, I (K.cycles n) := by
    intro n
    by_cases hn : n < a
    · exact hI₀ ((K.isZero_of_isStrictlyGE a n hn).of_mono (K.iCycles n))
    · have hbase : I (K.cycles a) := by
        have := epi_toCycles K hK (show a - 1 + 1 = a by omega)
        exact hI₀ ((K.isZero_of_isStrictlyGE a (a - 1) (by omega)).of_epi (K.toCycles (a - 1) a))
      exact Int.leInduction hbase (fun n hn ih ↦
        (hI₂ _ (cycles_shortExact K hK n) ih (hIK n)).1) n (by omega)
  have hmap (n : ℤ) := (hI₂ _ (cycles_shortExact K hK n) (hcycles n) (hIK n)).2
  intro n
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
  have hprev := hmap (n - 1)
  have hnext := hmap (n + 1)
  have : Epi (F.map (K.toCycles (n - 1) n)) := by
    have e : n - 1 + 1 = n := by omega
    have hp := hprev.epi_g
    dsimp only [ShortComplex.map_g] at hp
    rwa [e] at hp
  have : Mono (F.map (K.iCycles (n + 1))) := hnext.mono_f
  let S := ShortComplex.mk (F.map (K.d (n - 1) n)) (F.map (K.toCycles n (n + 1)))
    (by rw [← F.map_comp, K.d_toCycles, F.map_zero])
  let φ : S ⟶
      (ShortComplex.mk (K.iCycles n) (K.toCycles n (n + 1))
        (by simp [← cancel_mono (K.iCycles (n + 1))])).map F :=
    { τ₁ := F.map (K.toCycles (n - 1) n)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by simp [S, ← F.map_comp]
      comm₂₃ := by simp [S] }
  let S' := ShortComplex.mk (F.map (K.d (n - 1) n)) (F.map (K.d n (n + 1)))
    (by rw [← F.map_comp, K.d_comp_d, F.map_zero])
  let ψ : S ⟶ S' :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := F.map (K.iCycles (n + 1))
      comm₁₂ := by simp [S, S']
      comm₂₃ := by simp [S, S', ← F.map_comp] }
  dsimp only [HomologicalComplex.sc', Functor.mapHomologicalComplex_obj_d,
    Functor.mapHomologicalComplex_obj_X]
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).1
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (hmap n).exact)

/-- A monomorphic quasi-isomorphism between complexes of `I` has an acyclic cokernel
whose terms belong to `I`. Applying `F` preserves its short exact sequence. -/
private lemma map_mono_quasiIso (F : C ⥤ D) [F.Additive] (I : ObjectProperty C)
    (hI₀ : ∀ {Z : C}, IsZero Z → I Z)
    (hI₂ : ∀ S : ShortComplex C, S.ShortExact → I S.X₁ → I S.X₂ →
      I S.X₃ ∧ (S.map F).ShortExact)
    {K L : CochainComplex C ℤ} (f : K ⟶ L) [Mono f] [QuasiIso f]
    (hL : CochainComplex.plus C L) (hIK : ∀ n, I (K.X n)) (hIL : ∀ n, I (L.X n)) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel f }
  have he (n : ℤ) := hS.map_of_exact (eval C (ComplexShape.up ℤ) n)
  have hp (n : ℤ) := hI₂ _ (he n) (hIK n) (hIL n)
  have hmap : (S.map (F.mapHomologicalComplex (ComplexShape.up ℤ))).ShortExact :=
    shortExact_of_degreewise_shortExact _ fun n ↦ (hp n).2
  obtain ⟨a, ha⟩ := hL
  have hc : (cokernel f).IsStrictlyGE a := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro n hn
    exact IsZero.of_epi ((cokernel.π f).f n) (L.isZero_of_isStrictlyGE a n hn)
  have hac := map_acyclic F I hI₀ hI₂ (cokernel f) a (hS.acyclic_X₃ inferInstance)
    (fun n ↦ (hp n).1)
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Mono (homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n) :=
    (hmap.homology_exact₁ (n - 1) n (by simp)).mono_g
      ((hac (n - 1)).isZero_homology.eq_of_src _ _)
  have : Epi (homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n) :=
    (hmap.homology_exact₂ n).epi_f ((hac n).isZero_homology.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Adding the contractible cone of an identity does not change the homotopy type. -/
private noncomputable def coneBiprodHomotopyEquiv (K L : CochainComplex C ℤ) :
    HomotopyEquiv (CochainComplex.mappingCone (𝟙 K) ⊞ L) L where
  hom := biprod.snd
  inv := biprod.inr
  homotopyHomInvId := by
    let h₀ := CochainComplex.mappingCone.homotopyToZeroOfId K
    let h₁ := (h₀.compRight
      (biprod.inl : _ ⟶ CochainComplex.mappingCone (𝟙 K) ⊞ L)).compLeft
        (biprod.fst : CochainComplex.mappingCone (𝟙 K) ⊞ L ⟶ _)
    let h₂ := Homotopy.add h₁ (Homotopy.refl (biprod.snd ≫ biprod.inr))
    exact (Homotopy.ofEq (by simp)).trans (h₂.symm.trans (Homotopy.ofEq (by simp)))
  homotopyInvHomId := Homotopy.ofEq (by simp)

/-- Factor through a direct sum with a contractible cone and resolve that sum by `I`.
The resulting comparison maps are monomorphic quasi-isomorphisms. This avoids requiring
that `I` itself be closed under direct sums. -/
public lemma map_quasiIso (F : C ⥤ D) [F.Additive] (I : ObjectProperty C)
    (hI₁ : ∀ X : C, ∃ (Y : C) (_ : I Y) (i : X ⟶ Y), Mono i)
    (hI₂ : ∀ S : ShortComplex C, S.ShortExact → I S.X₁ → I S.X₂ →
      I S.X₃ ∧ (S.map F).ShortExact)
    {K L : CochainComplex C ℤ} (f : K ⟶ L) [QuasiIso f]
    (hK : CochainComplex.plus C K) (hL : CochainComplex.plus C L)
    (hIK : ∀ n, I (K.X n)) (hIL : ∀ n, I (L.X n)) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  have hI₀ : ∀ {Z : C}, IsZero Z → I Z := zero_mem F I hI₁ hI₂
  have : I.ContainsZero := ⟨0, isZero_zero C, hI₀ (isZero_zero C)⟩
  let M := CochainComplex.mappingCone (𝟙 K) ⊞ L
  let e := coneBiprodHomotopyEquiv K L
  let i : K ⟶ M := biprod.lift (CochainComplex.mappingCone.inr (𝟙 K)) f
  have fac : i ≫ e.hom = f := biprod.lift_snd _ _
  have : Mono (CochainComplex.mappingCone.inr (𝟙 K)) := by
    apply HomologicalComplex.mono_of_mono_f
    intro n
    have : IsSplitMono ((CochainComplex.mappingCone.inr (𝟙 K)).f n) :=
      IsSplitMono.mk' { retraction := (CochainComplex.mappingCone.snd (𝟙 K)).v n n (by omega),
                         id := CochainComplex.mappingCone.inr_f_snd_v (𝟙 K) n }
    infer_instance
  have : Mono i := by dsimp [i]; infer_instance
  have : QuasiIso i := by
    rw [← quasiIso_iff_comp_right i e.hom, fac]
    infer_instance
  have hM : CochainComplex.plus C M := by
    obtain ⟨a, ha⟩ := hK
    obtain ⟨b, hb⟩ := hL
    have hc := CochainComplex.isStrictlyGE_mappingCone (𝟙 K) a a (min (a - 1) b)
      (by omega) (by omega)
    have hl := L.isStrictlyGE_of_ge (min (a - 1) b) b (by omega)
    refine ⟨min (a - 1) b, ?_⟩
    rw [CochainComplex.isStrictlyGE_iff]
    intro n hn
    exact IsZero.of_iso
      ((biprod_isZero_iff _ _).2
        ⟨(CochainComplex.mappingCone (𝟙 K)).isZero_of_isStrictlyGE _ n hn,
          L.isZero_of_isStrictlyGE _ n hn⟩) ((eval C (ComplexShape.up ℤ) n).mapBiprod _ _)
  obtain ⟨a, ha⟩ := hM
  obtain ⟨N, r, hr, hIN, hmr, hn⟩ := CochainComplex.exists_quasiIso_prop_isStrictlyGE I hI₁ a M
  have : Mono r := HomologicalComplex.mono_of_mono_f r (hmr ha)
  have hir := map_mono_quasiIso F I hI₀ hI₂ (i ≫ r) ⟨a, hn⟩ hIK hIN
  have : Mono e.inv := by dsimp [e, coneBiprodHomotopyEquiv]; infer_instance
  have hjr := map_mono_quasiIso F I hI₀ hI₂ (e.inv ≫ r) ⟨a, hn⟩ hIL hIN
  let G := F.mapHomologicalComplex (ComplexShape.up ℤ)
  have : QuasiIso (G.map e.inv) := (F.mapHomotopyEquiv e).quasiIso_inv
  have : QuasiIso (G.map e.hom) := (F.mapHomotopyEquiv e).quasiIso_hom
  have : QuasiIso (G.map e.inv ≫ G.map r) := by
    rw [← G.map_comp]
    exact hjr
  have : QuasiIso (G.map r) := quasiIso_of_comp_left (G.map e.inv) (G.map r)
  have : QuasiIso (G.map i ≫ G.map r) := by
    rw [← G.map_comp]
    exact hir
  have : QuasiIso (G.map i) := quasiIso_of_comp_right (G.map i) (G.map r)
  rw [← fac, G.map_comp]
  exact quasiIso_comp _ _

section Localization
variable {A B : Type*} [Category* A] [Category* B]

/-- A fully faithful inclusion with enough right resolutions induces an equivalence
after localization. Fractions and their equality relations can be resolved in the subcategory. -/
@[sga "4½ Etat_0 4.2.3" "more general"]
public lemma localizedEquivalence_of_rightResolutions
    {W₁ : MorphismProperty A} {W₂ : MorphismProperty B}
    (Φ : LocalizerMorphism W₁ W₂) [Φ.IsInduced] [Φ.functor.Full] [Φ.functor.Faithful]
    [W₁.HasLeftCalculusOfFractions] [W₂.HasLeftCalculusOfFractions]
    [Φ.HasRightResolutions] : Φ.IsLocalizedEquivalence := by
  let L₁ := W₁.Q
  let L₂ := W₂.Q
  let G := Φ.localizedFunctor L₁ L₂
  have e : Φ.functor ⋙ L₂ ≅ L₁ ⋙ G := CatCommSq.iso Φ.functor L₁ L₂ G
  have N : ∀ {X Y : A} (h : X ⟶ Y),
      e.hom.app X ≫ G.map (L₁.map h) = L₂.map (Φ.functor.map h) ≫ e.hom.app Y :=
    fun h ↦ (e.hom.naturality h).symm
  have hsat : ∀ {X Y : A} (h : X ⟶ Y), W₂ (Φ.functor.map h) → W₁ h := by
    intro X Y h hh
    rw [← Φ.inverseImage_eq]
    exact hh
  have : L₁.EssSurj := Localization.essSurj L₁ W₁
  have : G.EssSurj := by
    have h := Φ.essSurj_of_hasRightResolutions L₂
    refine ⟨fun Y ↦ ?_⟩
    obtain ⟨X, ⟨i⟩⟩ := h.mem_essImage Y
    exact ⟨L₁.obj X, ⟨(e.app X).symm ≪≫ i⟩⟩
  have : G.Full := by
    refine G.full_of_comp_essSurj L₁ (fun X Y φ ↦ ?_)
    obtain ⟨ψ, hψ⟩ := Localization.exists_leftFraction L₂ W₂
      (e.hom.app X ≫ φ ≫ e.inv.app Y)
    let ρ : Φ.RightResolution ψ.Y' := Classical.arbitrary _
    let g : W₁.LeftFraction X Y :=
      { Y' := ρ.X₁
        f := Φ.functor.preimage (ψ.f ≫ ρ.w)
        s := Φ.functor.preimage (ψ.s ≫ ρ.w)
        hs := hsat _ (by simpa using W₂.comp_mem _ _ ψ.hs ρ.hw) }
    have hφ : e.hom.app X ≫ φ = ψ.map L₂ (Localization.inverts _ _) ≫ e.hom.app Y := by
      rw [← hψ]
      simp
    refine ⟨g.map L₁ (Localization.inverts _ _), ?_⟩
    have := Localization.inverts L₁ W₁ _ g.hs
    rw [← cancel_mono (G.map (L₁.map g.s)), ← G.map_comp,
      MorphismProperty.LeftFraction.map_comp_map_s,
      ← cancel_epi (e.hom.app X), N, ← Category.assoc, hφ,
      Category.assoc, N, ← Category.assoc]
    congr 1
    simp [g]
  have : G.Faithful := by
    refine Functor.faithful_of_comp_of_hasLeftCalculusOfFractions L₁ W₁ G
      (fun X Y f g hfg ↦ ?_)
    have h2 : L₂.map (Φ.functor.map f) = L₂.map (Φ.functor.map g) := by
      rw [← cancel_mono (e.hom.app Y), ← N, ← N, hfg]
    rw [MorphismProperty.map_eq_iff_postcomp L₂ W₂] at h2
    obtain ⟨Z, s, hsW, fac⟩ := h2
    let ρ : Φ.RightResolution Z := Classical.arbitrary _
    let t : Y ⟶ ρ.X₁ := Φ.functor.preimage (s ≫ ρ.w)
    have ht : W₁ t := hsat _ (by simpa [t] using W₂.comp_mem _ _ hsW ρ.hw)
    have := Localization.inverts L₁ W₁ _ ht
    rw [← cancel_mono (L₁.map t), ← L₁.map_comp, ← L₁.map_comp]
    congr 1
    apply Φ.functor.map_injective
    simp [t, ← Category.assoc, fac]
  have : G.IsEquivalence := { }
  exact LocalizerMorphism.IsLocalizedEquivalence.mk' Φ L₁ L₂ G

/-- The inclusion of a class of objects `P`, as a localizer morphism from the morphisms of `P`
which belong to `W` to `W`. -/
public abbrev inclusionLocalizerMorphism (W : MorphismProperty A) (P : ObjectProperty A) :
    LocalizerMorphism (W.inverseImage P.ι) W where
  functor := P.ι
  map _ _ _ h := h

/-- Enough right resolutions in a full subcategory give a right derivability structure:
Ore squares provide connected resolution categories and resolutions of arrows. -/
private lemma rightDerivability_of_resolutions (W : MorphismProperty A)
    [W.HasLeftCalculusOfFractions] (P : ObjectProperty A)
    (hP : ∀ X, ∃ (Y : A) (_ : P Y) (r : X ⟶ Y), W r) :
    (inclusionLocalizerMorphism W P).IsRightDerivabilityStructure := by
  let Φ := inclusionLocalizerMorphism W P
  have hres : Φ.HasRightResolutions := by
    intro X
    obtain ⟨Y, hY, r, hr⟩ := hP X
    exact ⟨{ X₁ := ⟨Y, hY⟩, w := r, hw := hr }⟩
  have key : ∀ {X' X Y : A} (s : X' ⟶ X) (hs : W s) (f : X' ⟶ Y),
      ∃ (Z : A) (_ : P Z) (a : X ⟶ Z) (b : Y ⟶ Z), W b ∧ f ≫ b = s ≫ a := by
    intro X' X Y s hs f
    obtain ⟨q, hq⟩ := (MorphismProperty.RightFraction.mk s hs f).exists_leftFraction
    dsimp only at hq
    obtain ⟨Z, hZ, r, hr⟩ := hP q.Y'
    exact ⟨Z, hZ, q.f ≫ r, q.s ≫ r, W.comp_mem _ _ q.hs hr, by simp [reassoc_of% hq]⟩
  have : (W.inverseImage P.ι).HasLeftCalculusOfFractions := by
    constructor
    · intro X Y φ
      obtain ⟨Z, hZ, a, b, hb, hab⟩ := key φ.s.hom φ.hs φ.f.hom
      exact ⟨{ Y' := ⟨Z, hZ⟩, f := ObjectProperty.homMk a, s := ObjectProperty.homMk b, hs := hb },
        ObjectProperty.hom_ext _ hab⟩
    · intro X' X Y f g s hs h
      obtain ⟨Z, t, ht, hfg⟩ := MorphismProperty.HasLeftCalculusOfFractions.ext
        f.hom g.hom s.hom hs (congrArg (fun t ↦ t.hom) h)
      obtain ⟨Z', hZ', r, hr⟩ := hP Z
      exact ⟨⟨Z', hZ'⟩, ObjectProperty.homMk (t ≫ r), W.comp_mem _ _ ht hr,
        ObjectProperty.hom_ext _ (by simp [reassoc_of% hfg])⟩
  have : Φ.IsInduced := ⟨rfl⟩
  have : Φ.IsLocalizedEquivalence := localizedEquivalence_of_rightResolutions Φ
  have : ∀ X, IsConnected (Φ.RightResolution X) := by
    intro X
    apply zigzag_isConnected
    intro R S
    obtain ⟨Z, hZ, c, d, hd, hcd⟩ := key R.w R.hw S.w
    let T : Φ.RightResolution X := { X₁ := ⟨Z, hZ⟩, w := S.w ≫ d, hw := W.comp_mem _ _ S.hw hd }
    let a : R ⟶ T := { f := ObjectProperty.homMk c, comm := by simp [Φ, T, hcd] }
    let b : S ⟶ T := { f := ObjectProperty.homMk d, comm := by simp [Φ, T] }
    exact (Zigzag.of_hom a).trans (Zigzag.of_inv b)
  have : Φ.arrow.HasRightResolutions := by
    intro g
    obtain ⟨X, hX, r, hr⟩ := hP g.left
    obtain ⟨Y, hY, a, b, hb, hab⟩ := key r hr g.hom
    exact ⟨{
      X₁ := Arrow.mk (ObjectProperty.homMk a : (⟨X, hX⟩ : P.FullSubcategory) ⟶ ⟨Y, hY⟩)
      w := Arrow.homMk r b (by simp [Φ, Functor.mapArrow, hab])
      hw := ⟨hr, hb⟩ }⟩
  exact LocalizerMorphism.IsRightDerivabilityStructure.mk' Φ

end Localization

/-- The bounded below complexes all of whose terms satisfy `I`, as objects of `K⁺(C)`. -/
public abbrev termwise (I : ObjectProperty C) : ObjectProperty (HomotopyCategory.Plus C) :=
  fun X ↦ ∀ n, I (X.obj.as.X n)

/-- A morphism of `K⁺(C)` between complexes with terms in `I` which is a quasi-isomorphism is
sent by `F` to a quasi-isomorphism. -/
private lemma mapHomotopyCategoryPlus_map_mem_quasiIso (F : C ⥤ D) [F.Additive]
    (I : ObjectProperty C) (hI₁ : ∀ X : C, ∃ (Y : C) (_ : I Y) (i : X ⟶ Y), Mono i)
    (hI₂ : ∀ S : ShortComplex C, S.ShortExact → I S.X₁ → I S.X₂ →
      I S.X₃ ∧ (S.map F).ShortExact)
    {X Y : HomotopyCategory.Plus C} (hX : termwise I X) (hY : termwise I Y) (f : X ⟶ Y)
    (hf : HomotopyCategory.Plus.quasiIso C f) :
    HomotopyCategory.Plus.quasiIso D (F.mapHomotopyCategoryPlus.map f) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective X
  obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective Y
  obtain ⟨g, rfl⟩ := (HomotopyCategory.Plus.quotient C).map_surjective f
  rw [HomotopyCategory.Plus.quasiIso_iff, HomotopyCategory.Plus.quotient_map_hom] at hf
  have hg : QuasiIso g.hom := (HomotopyCategory.quotient_map_mem_quasiIso_iff g.hom).1 hf
  rw [HomotopyCategory.Plus.quasiIso_iff]
  dsimp only [Functor.mapHomotopyCategoryPlus, ObjectProperty.lift_map, ObjectProperty.homMk_hom,
    Functor.comp_map, ObjectProperty.ι_map, HomotopyCategory.Plus.quotient_map_hom]
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2
    (map_quasiIso F I hI₁ hI₂ g.hom K.property L.property hX hY)

/-- The complex `A[0]` has all its terms in `I` as soon as `A` does and `I` contains the zero
objects. -/
private lemma termwise_singleFunctor (I : ObjectProperty C) (hI₀ : ∀ {Z : C}, IsZero Z → I Z)
    {A : C} (hA : I A) : termwise I ((HomotopyCategory.Plus.singleFunctor C 0).obj A) := by
  have e : ((HomotopyCategory.Plus.singleFunctor C 0).obj A).obj.as =
      (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj A := rfl
  intro n
  rw [e]
  by_cases hn : n = 0
  · subst n
    rwa [HomologicalComplex.single_obj_X_self]
  · exact hI₀ (HomologicalComplex.isZero_single_obj_X _ _ A n hn)

end RightAcyclicCriterion

open RightAcyclicCriterion

variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]

omit [HasDerivedCategory C] in
/-- Under the adapted-class hypotheses of Stacks 05T8, the full subcategory of bounded
below complexes with terms in `I` is a right derivability structure, and it derives the
functor induced by `F` with values in `D⁺(D)`. -/
public lemma isRightDerivabilityStructure_and_derives_of_adapted
    (F : C ⥤ D) [F.Additive] (I : ObjectProperty C)
    (hI₁ : ∀ X : C, ∃ (Y : C) (_ : I Y) (i : X ⟶ Y), Mono i)
    (hI₂ : ∀ S : ShortComplex C, S.ShortExact → I S.X₁ → I S.X₂ →
      I S.X₃ ∧ (S.map F).ShortExact) :
    (inclusionLocalizerMorphism (HomotopyCategory.Plus.quasiIso C)
        (termwise I)).IsRightDerivabilityStructure ∧
      (inclusionLocalizerMorphism (HomotopyCategory.Plus.quasiIso C) (termwise I)).Derives
        (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) := by
  have hI₀ : ∀ {Z : C}, IsZero Z → I Z := zero_mem F I hI₁ hI₂
  have : I.ContainsZero := ⟨0, isZero_zero C, hI₀ (isZero_zero C)⟩
  have : (HomotopyCategory.Plus.quasiIso C).HasLeftCalculusOfFractions := by
    rw [HomotopyCategory.Plus.quasiIso_eq_subcategoryAcyclic_trW]
    infer_instance
  refine ⟨rightDerivability_of_resolutions _ _ (fun X ↦ ?_), fun X Y f hf ↦ ?_⟩
  · obtain ⟨a, ha⟩ := (HomotopyCategory.plus_quotient_obj_iff X.obj.as).1 X.property
    obtain ⟨N, r, hr, hIN, _, hn⟩ :=
      CochainComplex.exists_quasiIso_prop_isStrictlyGE I hI₁ a X.obj.as
    refine ⟨⟨(HomotopyCategory.quotient C _).obj N,
      (HomotopyCategory.plus_quotient_obj_iff N).2 ⟨a, hn⟩⟩, hIN,
      ObjectProperty.homMk ((HomotopyCategory.quotient C _).map r), ?_⟩
    rw [HomotopyCategory.Plus.quasiIso_iff]
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff r).2 hr
  · rw [Functor.comp_map, Functor.comp_map, ObjectProperty.ι_map]
    exact Localization.inverts _ (HomotopyCategory.Plus.quasiIso D) _
      (mapHomotopyCategoryPlus_map_mem_quasiIso F I hI₁ hI₂ X.property Y.property f.hom hf)

/-- **Stacks 05T8.** Let `F : C ⥤ D` be an additive functor between abelian categories and let
`I` be a class of objects of `C` such that every object of `C` is a subobject of an object
satisfying `I`, and such that for every short exact sequence `0 ⟶ P ⟶ Q ⟶ R ⟶ 0` with `P` and
`Q` satisfying `I` the object `R` satisfies `I` and `0 ⟶ F P ⟶ F Q ⟶ F R ⟶ 0` is short exact.
Then the pointwise right derived functor exists on `K⁺(C)`, and every object satisfying `I`
is acyclic for it. -/
@[stacks 05T8 "The right derived functor `RF` is defined everywhere on `K⁺(C)`, and every
  object of `I` is acyclic for it.",
  sga "4 V 0.4" "M acyclic for u",
  sga "4½ Etat_0 4.2.3.2" "SES-stable σ, + case"]
public theorem hasPointwiseRightDerivedFunctor_and_le_rightAcyclic
    (F : C ⥤ D) [F.Additive] (I : ObjectProperty C)
    (hI₁ : ∀ X : C, ∃ (Y : C) (_ : I Y) (i : X ⟶ Y), Mono i)
    (hI₂ : ∀ S : ShortComplex C, S.ShortExact → I S.X₁ → I S.X₂ →
      I S.X₃ ∧ (S.map F).ShortExact) :
    ∃ h : (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasPointwiseRightDerivedFunctor
        (HomotopyCategory.Plus.quasiIso C),
      letI := h
      I ≤ F.rightAcyclic := by
  obtain ⟨hΦ, hderive⟩ := isRightDerivabilityStructure_and_derives_of_adapted F I hI₁ hI₂
  have h := hderive.hasPointwiseRightDerivedFunctor
  refine ⟨h, fun A hA ↦ ?_⟩
  exact hderive.isIso_of_isRightDerivedFunctor _
    ⟨_, termwise_singleFunctor I (zero_mem F I hI₁ hI₂) hA⟩

/-- **Stacks 05T8.** Let `F : C ⥤ D` be an additive functor between abelian categories whose
right derived functor `RF : D⁺(C) ⥤ D⁺(D)` exists, and let `I` be a class of objects of `C` such
that every object of `C` is a subobject of an object satisfying `I`, and such that for every short
exact sequence `0 ⟶ P ⟶ Q ⟶ R ⟶ 0` with `P` and `Q` satisfying `I` the object `R` satisfies `I`
and `0 ⟶ F P ⟶ F Q ⟶ F R ⟶ 0` is short exact. Then every object satisfying `I` is acyclic for
`RF`. -/
@[stacks 05T8, sga "4 V 0.4" "M acyclic for u", sga "4½ Etat_0 4.2.3.2" "σ right f-acyclic"]
public theorem le_rightAcyclic (F : C ⥤ D) [F.Additive]
    [(F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso C)] (I : ObjectProperty C)
    (hI₁ : ∀ X : C, ∃ (Y : C) (_ : I Y) (i : X ⟶ Y), Mono i)
    (hI₂ : ∀ S : ShortComplex C, S.ShortExact → I S.X₁ → I S.X₂ →
      I S.X₃ ∧ (S.map F).ShortExact) :
    I ≤ F.rightAcyclic := by
  obtain ⟨hΦ, hderive⟩ := isRightDerivabilityStructure_and_derives_of_adapted F I hI₁ hI₂
  exact fun A hA ↦ hderive.isIso_of_isRightDerivedFunctor _
    ⟨_, termwise_singleFunctor I (zero_mem F I hI₁ hI₂) hA⟩

end

end CategoryTheory.Functor

end

end

section

@[expose] public section

end

end
