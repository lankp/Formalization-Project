/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.CokernelZeroScheme
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SplitQuotientComplementAffineSpace

/-!
# Charts of the projective bundle of a cokernel

Let $N \xrightarrow{\sigma} F \xrightarrow{v} Q \to 0$ be an exact sequence of modules on a scheme
$X$, with $F = \mathcal{O}_X \oplus G$ and $G$ free. A quotient of $F$ on an $X$-scheme that is an
isomorphism on the first summand is given by the images of the generators of $G$, and it is a
quotient of $Q$ iff the relations `σ` vanish on it.

## Main definitions

* `DCAG.RelativeProj.UnitSplitting.Kills`: the relations vanish on the quotient given by
  functions.

## Main results

* `DCAG.RelativeProj.UnitSplitting.exists_isOpenImmersion_of_universal`: the scheme that is
  universal for the vanishing of the relations is an open subscheme of $\mathbf{P}(Q)$.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.RelativeProj

variable {X : Scheme.{u}} {F G Q N : X.Modules} [F.IsQuasicoherent] [G.IsQuasicoherent]
  [Q.IsQuasicoherent] {u : F ⟶ G} [Epi u] (S : UnitSplitting u) {ι : Type u}
  (e : SheafOfModules.free (R := X.ringCatSheaf) ι ≅ G) (v : F ⟶ Q) [Epi v] {σ : N ⟶ F}
  (w : σ ≫ v = 0) (hv : IsColimit (CokernelCofork.ofπ v w))

/-- The relations `σ` vanish on the quotient of the pullback of `F` that sends the hyperplane
generator to `1` and the other generators to `c`. -/
def UnitSplitting.Kills {T : Scheme.{u}} (σ : N ⟶ F) (g : T ⟶ X) (c : ι → Γ(T, ⊤)) : Prop :=
  (Scheme.Modules.pullback g).map σ ≫ S.splitQuotientMap (UnitSplitting.ofCoordVector e g c) = 0

/-- For a morphism into the complement, the relations vanish in the tautological quotient iff they
vanish on its coordinates. -/
theorem UnitSplitting.kills_iff {T : Scheme.{u}} (f : T ⟶ projectiveBundle X F) {g : T ⟶ X}
    (hg : f ≫ projectiveBundleToBase X F = g) (hf : Set.range f.base ⊆ splitQuotientComplement u) :
    S.Kills e σ g (S.splitCoordVector e f hf) ↔
      (Scheme.Modules.pullback g).map σ ≫ (tautologicalDatum F).overQuotientMap f hg = 0 := by
  have h : UnitSplitting.ofCoordVector e g (S.splitCoordVector e f hf) = S.splitCoordMap f hg hf :=
    UnitSplitting.coordVector_injective e g (by
      rw [UnitSplitting.coordVector_ofCoordVector, S.coordVector_splitCoordMap])
  rw [Kills, h, ← S.overQuotientMap_comp_eq_splitQuotientMap f hg hf, ← Category.assoc]
  refine ⟨fun H ↦ ?_, fun H ↦ by rw [H, zero_comp]⟩
  exact (cancel_mono ((S.splitHyperplaneIso f hg hf).inv ≫
    (Scheme.Modules.pullbackUnitIso g).hom)).mp (H.trans zero_comp.symm)

omit [Epi u] [G.IsQuasicoherent] in
/-- The relations vanish in the tautological quotient of `f` iff the composition of their pullback
with the universal quotient pulls back to zero along `f`. -/
theorem map_comp_overQuotientMap_eq_zero_iff {T : Scheme.{u}} (f : T ⟶ projectiveBundle X F)
    {g : T ⟶ X} (hg : f ≫ projectiveBundleToBase X F = g) :
    (Scheme.Modules.pullback g).map σ ≫ (tautologicalDatum F).overQuotientMap f hg = 0 ↔
      (Scheme.Modules.pullback f).map
      ((Scheme.Modules.pullback (projectiveBundleToBase X F)).map σ ≫
        tautologicalDatumUniv F) = 0 := by
  have n₁ := (Scheme.Modules.pullbackCongr hg).inv.naturality σ
  have n₂ := (Scheme.Modules.pullbackComp f (projectiveBundleToBase X F)).inv.naturality σ
  simp only [Functor.comp_map] at n₁ n₂
  rw [TautologicalDatum.overQuotientMap, reassoc_of% n₁, reassoc_of% n₂, ← Functor.map_comp]
  refine Iff.trans ?_ (Preadditive.IsIso.comp_left_eq_zero
    (((Scheme.Modules.pullbackCongr hg).app N).symm ≪≫
    ((Scheme.Modules.pullbackComp f (projectiveBundleToBase X F)).app N).symm).hom _)
  exact Eq.congr_left (Category.assoc _ _ _).symm

include w in
/-- The coordinates of the open subset where the first generator does not vanish give a morphism to
the universal scheme. It is inverse to a morphism `m` from the universal scheme with the coordinates
`c`. -/
private theorem UnitSplitting.exists_comp_eq_ι {T : Scheme.{u}} (g : T ⟶ X) (c : ι → Γ(T, ⊤))
    (h : S.Kills e σ g c)
    (huniv : ∀ {T' : Scheme.{u}} (g' : T' ⟶ X) (c' : ι → Γ(T', ⊤)), S.Kills e σ g' c' →
      ∃! k : T' ⟶ T, k ≫ g = g' ∧ ∀ i, k.appTop (c i) = c' i)
    (m : T ⟶ projectiveBundle X Q) (hmg : m ≫ projectiveBundleToBase X Q = g)
    (hm : m ≫ projectiveBundleMapOfEpi v =
      S.splitClassifyingMorphism g (UnitSplitting.ofCoordVector e g c)) :
    ∃ n : (projectiveBundleMapOfEpi v ⁻¹ᵁ splitQuotientComplement u).toScheme ⟶ T,
      n ≫ m = (projectiveBundleMapOfEpi v ⁻¹ᵁ splitQuotientComplement u).ι ∧
      ∀ m', m' ≫ (projectiveBundleMapOfEpi v ⁻¹ᵁ splitQuotientComplement u).ι = m →
        m' ≫ n = 𝟙 T := by
  let O : (projectiveBundle X Q).Opens := projectiveBundleMapOfEpi v ⁻¹ᵁ splitQuotientComplement u
  let a := S.splitClassifyingMorphism g (UnitSplitting.ofCoordVector e g c)
  have har : Set.range a.base ⊆ splitQuotientComplement u :=
    S.range_splitClassifyingMorphism_subset g _
  have hac : S.splitCoordVector e a har = c := S.splitCoordVector_splitClassifyingMorphism e g c
  have hOr : Set.range (O.ι ≫ projectiveBundleMapOfEpi v).base ⊆ splitQuotientComplement u := by
    rintro _ ⟨t, rfl⟩
    exact t.2
  have hOg : (O.ι ≫ projectiveBundleMapOfEpi v) ≫ projectiveBundleToBase X F =
      O.ι ≫ projectiveBundleToBase X Q := by
    rw [Category.assoc, projectiveBundleMapOfEpi_comp_toBase]
  obtain ⟨n, ⟨hng, hnc⟩, -⟩ := huniv (O.ι ≫ projectiveBundleToBase X Q)
    (S.splitCoordVector e _ hOr) ((S.kills_iff e _ hOg hOr).mpr
      ((map_comp_overQuotientMap_eq_zero_iff _ hOg).mpr
        (pullback_map_eq_zero_of_comp_projectiveBundleMapOfEpi v σ w O.ι)))
  refine ⟨n, ?_, fun m' hm' ↦ ?_⟩
  · rw [← cancel_mono (projectiveBundleMapOfEpi v), Category.assoc, hm]
    refine S.eq_of_splitCoordVector_eq e _ _ ?_
      (UnitSplitting.range_comp_subset_splitQuotientComplement n a har) hOr ?_
    · rw [hOg, Category.assoc, S.splitClassifyingMorphism_comp g _, hng]
    · funext i
      rw [S.splitCoordVector_comp e n a har, hac, hnc]
  · refine (huniv g c h).unique ⟨?_, fun i ↦ ?_⟩ ⟨Category.id_comp g, fun i ↦ by simp⟩
    · rw [Category.assoc, hng, reassoc_of% hm', hmg]
    · have hr := UnitSplitting.range_comp_subset_splitQuotientComplement m' _ hOr
      have he : m' ≫ O.ι ≫ projectiveBundleMapOfEpi v = a := by rw [reassoc_of% hm', hm]
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hnc,
        ← S.splitCoordVector_comp e m' _ hOr hr, S.splitCoordVector_congr e he hr har, hac]

include w hv in
/-- **The chart of the projective bundle of a cokernel.** Let $N \to F \to Q \to 0$ be exact and
$F = \mathcal{O} \oplus G$, with $G$ free. If the `X`-scheme `T` with the functions `c` is universal
for the vanishing of the relations on $(1, c)$, then `T` is the open subscheme of $\mathbf{P}(Q)$ on
which the first generator does not vanish. -/
theorem UnitSplitting.exists_isOpenImmersion_of_universal {T : Scheme.{u}} (g : T ⟶ X)
    (c : ι → Γ(T, ⊤)) (h : S.Kills e σ g c)
    (huniv : ∀ {T' : Scheme.{u}} (g' : T' ⟶ X) (c' : ι → Γ(T', ⊤)), S.Kills e σ g' c' →
      ∃! k : T' ⟶ T, k ≫ g = g' ∧ ∀ i, k.appTop (c i) = c' i) :
    ∃ m : T ⟶ projectiveBundle X Q, IsOpenImmersion m ∧
      m ≫ projectiveBundleToBase X Q = g ∧
      m ≫ projectiveBundleMapOfEpi v =
        S.splitClassifyingMorphism g (UnitSplitting.ofCoordVector e g c) ∧
      Set.range m.base = (projectiveBundleMapOfEpi v).base ⁻¹' (splitQuotientComplement u) := by
  let a := S.splitClassifyingMorphism g (UnitSplitting.ofCoordVector e g c)
  have ha : a ≫ projectiveBundleToBase X F = g := S.splitClassifyingMorphism_comp g _
  have har : Set.range a.base ⊆ splitQuotientComplement u :=
    S.range_splitClassifyingMorphism_subset g _
  have hac : S.splitCoordVector e a har = c := S.splitCoordVector_splitClassifyingMorphism e g c
  obtain ⟨m, hm⟩ := exists_comp_projectiveBundleMapOfEpi_of_isColimit v w hv a
    ((map_comp_overQuotientMap_eq_zero_iff a ha).mp ((S.kills_iff e a ha har).mp (hac ▸ h)))
  have hmg : m ≫ projectiveBundleToBase X Q = g := by
    rw [← projectiveBundleMapOfEpi_comp_toBase v, ← Category.assoc, hm, ha]
  let O : (projectiveBundle X Q).Opens := projectiveBundleMapOfEpi v ⁻¹ᵁ splitQuotientComplement u
  have hmO : Set.range m.base ⊆ O := by
    rintro _ ⟨t, rfl⟩
    have : (m ≫ projectiveBundleMapOfEpi v).base t ∈ splitQuotientComplement u := by
      rw [hm]
      exact har ⟨t, rfl⟩
    exact this
  obtain ⟨n, hnm, hn⟩ := S.exists_comp_eq_ι e v w g c h huniv m hmg hm
  let m' : T ⟶ O := IsOpenImmersion.lift O.ι m (by rwa [Scheme.Opens.range_ι])
  have hm' : m' ≫ O.ι = m := IsOpenImmersion.lift_fac _ _ _
  have hi : IsIso m' := ⟨n, hn m' hm', by
    rw [← cancel_mono O.ι, Category.assoc, hm', hnm, Category.id_comp]⟩
  refine ⟨m, hm' ▸ inferInstance, hmg, hm, subset_antisymm hmO fun y hy ↦ ⟨n.base ⟨y, hy⟩, ?_⟩⟩
  exact congrArg (fun f : O.toScheme ⟶ _ ↦ f.base ⟨y, hy⟩) hnm

include w in
/-- The relations vanish on the coordinates of a morphism to $\mathbf{P}(Q)$. -/
theorem UnitSplitting.kills_splitCoordVector {T : Scheme.{u}} (g : T ⟶ projectiveBundle X Q)
    (hf : Set.range (g ≫ projectiveBundleMapOfEpi v).base ⊆ splitQuotientComplement u) :
    S.Kills e σ (g ≫ projectiveBundleToBase X Q) (S.splitCoordVector e _ hf) := by
  have hg : (g ≫ projectiveBundleMapOfEpi v) ≫ projectiveBundleToBase X F =
      g ≫ projectiveBundleToBase X Q := by
    rw [Category.assoc, projectiveBundleMapOfEpi_comp_toBase]
  exact (S.kills_iff e _ hg hf).mpr ((map_comp_overQuotientMap_eq_zero_iff _ hg).mpr
    (pullback_map_eq_zero_of_comp_projectiveBundleMapOfEpi v σ w g))

end DCAG.RelativeProj
