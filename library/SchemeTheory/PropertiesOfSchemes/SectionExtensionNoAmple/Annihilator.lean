/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionExtensionNoAmple/Annihilator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Basic
public import SchemeTheory.PropertiesOfSchemes.ModuleSectionExtension.Localization
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Ample
import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic

/-!
# Sections over quasi-compact opens and powers of a function

## Main results

* `DCAG.SectionExtensionNoAmple.exists_finite_affine_cover`: a quasi-compact open is a finite union
  of affine opens.
* `DCAG.SectionExtensionNoAmple.exists_pow_smul_eq_zero_of_isCompact`: a section of a quasi-coherent
  module over a quasi-compact open that vanishes on the basic open of `f` is killed by a power of
  `f`.
* `DCAG.SectionExtensionNoAmple.exists_ratios`: the ratios of sections of an invertible module over
  a cover by opens on which the denominators do not vanish.
* `DCAG.SectionExtensionNoAmple.exists_compatible_numerators`: finitely many sections over a
  nonvanishing open extend to the members of such a cover after multiplication by one power of the
  ratios, compatibly.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DCAG.NonvanishingOpen
open DCAG.ModuleSectionExtension (res resR)
open DCAG.SectionExtension (map_res_res map_res_res_module resTop
  exists_resTop_eq_smul smul_resTop_injective nonvanishingOpen_inf_eq_basicOpen
  resTop_eq_smul_of_le res_resTop)

universe u

namespace DCAG.SectionExtensionNoAmple

variable {X : Scheme.{u}}

/-- A quasi-compact open is a finite union of affine opens. -/
theorem exists_finite_affine_cover {W : X.Opens} (hW : IsCompact (W : Set X)) :
    ∃ (ι : Type u) (_ : Finite ι) (V : ι → X.Opens),
      (∀ i, IsAffineOpen (V i)) ∧ (∀ i, V i ≤ W) ∧ W ≤ ⨆ i, V i := by
  classical
  have hcov : (W : Set X) ⊆ ⋃ V : {V : X.affineOpens // (V.1 : X.Opens) ≤ W},
      ((V.1.1 : X.Opens) : Set X) := by
    intro x hx
    obtain ⟨-, ⟨V, hV, rfl⟩, hxV, hVW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx W.2
    exact Set.mem_iUnion.mpr ⟨⟨⟨V, hV⟩, hVW⟩, hxV⟩
  obtain ⟨T, hT⟩ := hW.elim_finite_subcover
    (fun V : {V : X.affineOpens // (V.1 : X.Opens) ≤ W} ↦ ((V.1.1 : X.Opens) : Set X))
    (fun V ↦ V.1.1.2) hcov
  refine ⟨{i : {V : X.affineOpens // (V.1 : X.Opens) ≤ W} // i ∈ T}, inferInstance,
    fun i ↦ (i.1.1.1 : X.Opens), fun i ↦ i.1.1.2, fun i ↦ i.1.2, fun x hx ↦ ?_⟩
  obtain ⟨i, hiT, hxi⟩ := Set.mem_iUnion₂.mp (hT hx)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, hiT⟩, hxi⟩

/-- Let `W` be a quasi-compact open, `F` a quasi-coherent module and `f` a function on `W`. A
section of `F` over `W` that vanishes on the basic open of `f` is killed by a power of `f`. -/
@[ega "I 1.4.1" "more general"]
theorem exists_pow_smul_eq_zero_of_isCompact (F : X.Modules) [F.IsQuasicoherent] {W : X.Opens}
    (hW : IsCompact (W : Set X)) (f : Γ(X, W)) (c : Γ(F, W))
    (hc : res F (X.basicOpen_le f) c = 0) :
    ∃ e : ℕ, f ^ e • c = 0 := by
  obtain ⟨ι, hι, V, hVaff, hVW, hcover⟩ := exists_finite_affine_cover hW
  have : Finite ι := hι
  have hble : ∀ i, X.basicOpen (resR (hVW i) f) ≤ X.basicOpen f := fun i ↦ by
    rw [Scheme.basicOpen_res]; exact inf_le_right
  have key : ∀ i, ∃ e : ℕ, resR (hVW i) f ^ e • res F (hVW i) c = 0 := by
    intro i
    refine DCAG.ModuleSectionExtension.exists_pow_smul_eq_zero F (hVaff i) (resR (hVW i) f)
      (res F (hVW i) c) ?_
    have hstep : res F (X.basicOpen_le (resR (hVW i) f)) (res F (hVW i) c)
        = res F (hble i) (res F (X.basicOpen_le f) c) :=
      (map_res_res_module _ _ c).trans (map_res_res_module _ _ c).symm
    rw [hstep, hc]
    simp
  choose e he using key
  obtain ⟨k, hk⟩ := Finite.exists_le e
  refine ⟨k, TopCat.Sheaf.eq_of_locally_eq' (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf Ab X) V W
    (fun i ↦ homOfLE (hVW i)) hcover _ _ fun i ↦ ?_⟩
  have hz : F.presheaf.map (homOfLE (hVW i)).op (0 : Γ(F, W)) = 0 := by simp
  change F.presheaf.map (homOfLE (hVW i)).op (f ^ k • c)
    = F.presheaf.map (homOfLE (hVW i)).op 0
  rw [hz, Scheme.Modules.map_smul, map_pow,
    show k = k - e i + e i from (Nat.sub_add_cancel (hk i)).symm, pow_add, mul_smul, he i,
    smul_zero]

/-- Let `W` be a quasi-compact open, `F` a quasi-coherent module and `f` a function on `W`. Two
sections of `F` over `W` that agree on the basic open of `f` agree after multiplication by a power
of `f`. -/
theorem exists_pow_smul_eq_of_res_eq_of_isCompact (F : X.Modules) [F.IsQuasicoherent]
    {W : X.Opens} (hW : IsCompact (W : Set X)) (f : Γ(X, W)) (c c' : Γ(F, W))
    (hc : res F (X.basicOpen_le f) c = res F (X.basicOpen_le f) c') :
    ∃ e : ℕ, f ^ e • c = f ^ e • c' := by
  obtain ⟨e, he⟩ := exists_pow_smul_eq_zero_of_isCompact F hW f (c - c') (by
    simp only [res, map_sub, hc, sub_self])
  exact ⟨e, by rwa [smul_sub, sub_eq_zero] at he⟩

/-- Let `M` be invertible, and let the global section `c i` vanish nowhere on `V i`. Then a global
section `a` is `f i • c i` on `V i`, and `c j` is `w i j • c i` on `V i ⊓ V j`, for functions `f i`
and `w i j`. The basic open of `f i` is the open of `V i` where `a` does not vanish, and
`f i = f j * w i j` on `V i ⊓ V j`. -/
theorem exists_ratios (M : X.Modules) [DCAG.Ample.IsInvertibleModule X M] (a : Γ(M, ⊤))
    {ι : Type*} (c : ι → Γ(M, ⊤)) {V : ι → X.Opens} (hV : ∀ i, V i ≤ nonvanishingOpen X M (c i)) :
    ∃ (f : ∀ i, Γ(X, V i)) (w : ∀ i j, Γ(X, V i ⊓ V j)),
      (∀ i, resTop (V i) a = f i • resTop (V i) (c i)) ∧
      (∀ i, nonvanishingOpen X M a ⊓ V i = X.basicOpen (f i)) ∧
      (∀ i j, resTop (V i ⊓ V j) (c j) = w i j • resTop (V i ⊓ V j) (c i)) ∧
      ∀ i j, resR inf_le_left (f i) = resR inf_le_right (f j) * w i j := by
  have hle (i j : ι) : V i ⊓ V j ≤ nonvanishingOpen X M (c i) := inf_le_left.trans (hV i)
  choose f hf using fun i ↦ exists_resTop_eq_smul M (c i) a (hV i)
  choose w hw using fun i j ↦ exists_resTop_eq_smul M (c i) (c j) (hle i j)
  refine ⟨f, w, hf, fun i ↦ nonvanishingOpen_inf_eq_basicOpen (c i) a (hV i) (f i) (hf i), hw,
    fun i j ↦ smul_resTop_injective M (c i) (hle i j) ?_⟩
  rw [← resTop_eq_smul_of_le M inf_le_left (f i) (hf i), mul_smul, ← hw i j,
    ← resTop_eq_smul_of_le M inf_le_right (f j) (hf j)]

/-- Let `F` be quasi-coherent and `f i` functions on finitely many affine opens `V i` whose basic
opens lie in `U`. For finitely many sections `t l` over `U` there is one exponent `k` such that
the sections `f i ^ k • t l` over the basic opens extend to the `V i`. -/
theorem exists_res_basicOpen_eq_pow_smul (F : X.Modules) [F.IsQuasicoherent] {ι κ : Type*}
    [Finite ι] [Finite κ] {U : X.Opens} {V : ι → X.Opens} (hV : ∀ i, IsAffineOpen (V i))
    (f : ∀ i, Γ(X, V i)) (hU : ∀ i, X.basicOpen (f i) ≤ U) (t : κ → Γ(F, U)) :
    ∃ (k : ℕ) (c : ∀ i, κ → Γ(F, V i)), ∀ i l, res F (X.basicOpen_le (f i)) (c i l) =
      resR (X.basicOpen_le (f i)) (f i) ^ k • res F (hU i) (t l) := by
  choose e z hz using fun il : ι × κ ↦ DCAG.ModuleSectionExtension.exists_pow_smul_eq_res F
    (hV il.1) (f il.1) (res F (hU il.1) (t il.2))
  obtain ⟨k, hk⟩ := Finite.exists_le e
  refine ⟨k, fun i l ↦ f i ^ (k - e (i, l)) • z (i, l), fun i l ↦ ?_⟩
  simp only [res, resR] at hz ⊢
  rw [Scheme.Modules.map_smul, map_pow, ← hz (i, l), smul_smul, ← pow_add,
    Nat.sub_add_cancel (hk (i, l))]

/-- Let `F` be quasi-coherent, and let `c` and `c'` be sections over `V` and `V'` that are
`f ^ k • t` and `f' ^ k • t` on the basic opens of the functions `f` and `f'`, which are the
intersections with `U`. If `V ⊓ V'` is quasi-compact and `f = f' * w` there, then `c` and
`w ^ k • c'` agree on `V ⊓ V'` after multiplication by a power of `f`. -/
theorem exists_pow_smul_res_eq (F : X.Modules) [F.IsQuasicoherent] {U V V' : X.Opens}
    (hqc : IsCompact ((V ⊓ V' : X.Opens) : Set X)) {f : Γ(X, V)} {f' : Γ(X, V')}
    {w : Γ(X, V ⊓ V')} (hD' : U ⊓ V' = X.basicOpen f') (hU : X.basicOpen f ≤ U)
    (hU' : X.basicOpen f' ≤ U)
    (hw : resR inf_le_left f = resR inf_le_right f' * w) {k : ℕ} {c : Γ(F, V)} {c' : Γ(F, V')}
    {t : Γ(F, U)} (hc : res F (X.basicOpen_le f) c = resR (X.basicOpen_le f) f ^ k • res F hU t)
    (hc' : res F (X.basicOpen_le f') c' = resR (X.basicOpen_le f') f' ^ k • res F hU' t) :
    ∃ e : ℕ, resR (inf_le_left : V ⊓ V' ≤ V) f ^ e •
        res F (inf_le_left : V ⊓ V' ≤ V) c =
      resR (inf_le_left : V ⊓ V' ≤ V) f ^ e • w ^ k •
        res F (inf_le_right : V ⊓ V' ≤ V') c' := by
  refine exists_pow_smul_eq_of_res_eq_of_isCompact F hqc _ _ _ ?_
  have hB : X.basicOpen (resR (inf_le_left : V ⊓ V' ≤ V) f) ≤ X.basicOpen f := by
    rw [Scheme.basicOpen_res]
    exact inf_le_right
  have hB' : X.basicOpen (resR (inf_le_left : V ⊓ V' ≤ V) f) ≤ X.basicOpen f' :=
    hD' ▸ le_inf (hB.trans hU) ((X.basicOpen_le _).trans inf_le_right)
  have h := congrArg (res F hB) hc
  have h' := congrArg (res F hB') hc'
  have hw' := congrArg (resR (X.basicOpen_le (resR (inf_le_left : V ⊓ V' ≤ V) f))) hw
  simp only [res, resR, Scheme.Modules.map_smul, map_mul, map_pow, map_res_res,
    map_res_res_module] at h h' hw' ⊢
  rw [h, h', hw', mul_pow, mul_comm, mul_smul]

/-- Let `F` be quasi-coherent, and let `f i` be functions on finitely many affine opens `V i` with
quasi-compact intersections, whose basic opens are the `U ⊓ V i` and which satisfy
`f i = f j * w i j` on `V i ⊓ V j`. For finitely many sections `t l` over `U` there are an exponent
`K` and sections `γ i l` over `V i` that extend `f i ^ (K + 1) • t l` and satisfy
`γ i l = w i j ^ (K + 1) • γ j l` on `V i ⊓ V j`. -/
theorem exists_compatible_numerators (F : X.Modules) [F.IsQuasicoherent] {ι κ : Type*}
    [Finite ι] [Finite κ] {U : X.Opens} {V : ι → X.Opens} (hV : ∀ i, IsAffineOpen (V i))
    (hqc : ∀ i j, IsCompact ((V i ⊓ V j : X.Opens) : Set X)) (f : ∀ i, Γ(X, V i))
    (hD : ∀ i, U ⊓ V i = X.basicOpen (f i)) (hU : ∀ i, X.basicOpen (f i) ≤ U)
    (w : ∀ i j, Γ(X, V i ⊓ V j))
    (hw : ∀ i j, resR inf_le_left (f i) = resR inf_le_right (f j) * w i j) (t : κ → Γ(F, U)) :
    ∃ (K : ℕ) (γ : ∀ i, κ → Γ(F, V i)),
      (∀ i j l, res F inf_le_left (γ i l) = w i j ^ (K + 1) • res F inf_le_right (γ j l)) ∧
      ∀ i l, res F (X.basicOpen_le (f i)) (γ i l) =
        resR (X.basicOpen_le (f i)) (f i) ^ (K + 1) • res F (hU i) (t l) := by
  obtain ⟨k, c, hc⟩ := exists_res_basicOpen_eq_pow_smul F hV f hU t
  choose m hm using fun r : ι × ι × κ ↦ exists_pow_smul_res_eq F (hqc r.1 r.2.1)
    (hD r.2.1) (hU r.1) (hU r.2.1) (hw r.1 r.2.1) (hc r.1 r.2.2) (hc r.2.1 r.2.2)
  obtain ⟨q, hq⟩ := Finite.exists_le m
  refine ⟨q + k, fun i l ↦ f i ^ (q + 1) • c i l, fun i j l ↦ ?_, fun i l ↦ ?_⟩
  · have h : resR (inf_le_left : V i ⊓ V j ≤ V i) (f i) ^ (q + 1) •
          res F (inf_le_left : V i ⊓ V j ≤ V i) (c i l) =
        resR (inf_le_left : V i ⊓ V j ≤ V i) (f i) ^ (q + 1) • w i j ^ k •
          res F (inf_le_right : V i ⊓ V j ≤ V j) (c j l) := by
      rw [show q + 1 = q + 1 - m (i, j, l) + m (i, j, l) by have := hq (i, j, l); lia, pow_add,
        mul_smul, mul_smul, hm (i, j, l)]
    have hs : resR (inf_le_left : V i ⊓ V j ≤ V i) (f i) ^ (q + 1) * w i j ^ k =
        w i j ^ (q + k + 1) * resR (inf_le_right : V i ⊓ V j ≤ V j) (f j) ^ (q + 1) := by
      rw [hw i j]
      ring
    simp only [res, resR, Scheme.Modules.map_smul, map_pow] at h hs ⊢
    rw [h, smul_smul, hs, mul_smul]
  · have h := hc i l
    simp only [res, resR, Scheme.Modules.map_smul, map_pow] at h ⊢
    rw [h, smul_smul, ← pow_add, show q + 1 + k = q + k + 1 by lia]

/-- Let `f i` be functions on finitely many affine opens `V i` with quasi-compact intersections,
whose basic opens are the `U ⊓ V i` and which satisfy `f i = f j * w i j` on `V i ⊓ V j`. For a
function `g` on `U` there are an exponent `K` and functions `γ i` on `V i` that extend
`f i ^ (K + 1) * g` and satisfy `γ i = w i j ^ (K + 1) * γ j` on `V i ⊓ V j`. -/
theorem exists_compatible_ratio_numerators {ι : Type*} [Finite ι] {U : X.Opens} {V : ι → X.Opens}
    (hV : ∀ i, IsAffineOpen (V i)) (hqc : ∀ i j, IsCompact ((V i ⊓ V j : X.Opens) : Set X))
    (f : ∀ i, Γ(X, V i)) (hD : ∀ i, U ⊓ V i = X.basicOpen (f i))
    (hU : ∀ i, X.basicOpen (f i) ≤ U) (w : ∀ i j, Γ(X, V i ⊓ V j))
    (hw : ∀ i j, resR inf_le_left (f i) = resR inf_le_right (f j) * w i j) (g : Γ(X, U)) :
    ∃ (K : ℕ) (γ : ∀ i, Γ(X, V i)),
      (∀ i j, resR inf_le_left (γ i) = w i j ^ (K + 1) * resR inf_le_right (γ j)) ∧
      ∀ i, resR (X.basicOpen_le (f i)) (γ i) =
        resR (X.basicOpen_le (f i)) (f i) ^ (K + 1) * resR (hU i) g := by
  obtain ⟨K, γ, hγ, hγt⟩ := exists_compatible_numerators
    (SheafOfModules.unit X.ringCatSheaf : X.Modules) hV hqc f hD hU w hw fun _ : Unit ↦ g
  exact ⟨K, fun i ↦ γ i (), fun i j ↦ hγ i j (), fun i ↦ hγt i ()⟩

/-- Sections of a module over the members of an open cover that agree on the intersections are the
restrictions of a global section. -/
theorem exists_resTop_eq (M : X.Modules) {ι : Type u} {V : ι → X.Opens}
    (hcover : (⊤ : X.Opens) ≤ ⨆ i, V i) (s : ∀ i, Γ(M, V i))
    (hs : ∀ i j, res M (inf_le_left : V i ⊓ V j ≤ V i) (s i) = res M inf_le_right (s j)) :
    ∃ τ : Γ(M, ⊤), ∀ i, resTop (V i) τ = s i :=
  (TopCat.Sheaf.existsUnique_gluing' (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab X) V ⊤
    (fun _ ↦ homOfLE le_top) hcover s hs).exists

/-- Let the `V i` cover `X`. Two sections over `U` are equal if they agree on opens `D i` that are
the intersections of `U` with the `V i`. -/
theorem eq_of_forall_res_eq (M : X.Modules) {ι : Type*} {U : X.Opens} {V D : ι → X.Opens}
    (hcover : (⊤ : X.Opens) ≤ ⨆ i, V i) (hD : ∀ i, U ⊓ V i = D i) (hU : ∀ i, D i ≤ U)
    {x y : Γ(M, U)} (h : ∀ i, res M (hU i) x = res M (hU i) y) : x = y := by
  refine TopCat.Presheaf.IsSheaf.section_ext M.isSheaf (U := op U) fun z hz ↦ ?_
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcover (TopologicalSpace.Opens.mem_top z))
  exact ⟨D i, hU i, hD i ▸ ⟨hz, hi⟩, h i⟩

end DCAG.SectionExtensionNoAmple
