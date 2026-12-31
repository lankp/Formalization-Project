/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Tactic
public import Preliminaries.Tags.Attribute
public import TriangulatedCategories.WeakApproximability.AisleLift
public import TriangulatedCategories.WeakApproximability.AisleLiftSetup
public import TriangulatedCategories.WeakApproximability.LiftableClosure

/-!
# Gluing weak approximation data along a recollement

Let a recollement `D_Z → D → D_U` be given with the *standing setup* (`GluingSetup`,
[LP26, Setup 4.4]): the normalized generator `G = G'[m] ⊕ j_!G_U` of `D`, the glued `t`-structure on
`D`, and an integer `A` such that `(i^*G, D_Z^{≤0}, A)` and `(G_U, D_U^{≤0}, A)` are weak
approximation data and `Hom(G, D^{≤-A}) = 0`.  Then `G`, the glued `t`-structure and `B = 3A` are
weak approximation data on `D`; this is the reverse implication of [LP26, Theorem 1.1].  With
`K = A + 1` let `P = ⟨G⟩^[-B,B] ∩ D^{≤K}`.

An object `F` of `D^{≤0}` is approximated in two stages.  The first morphism of an approximation of
`i^*F` in `D_Z` is lifted to a morphism `E ⟶ F` with `E ∈ P`.  The `j^*`-component of the cone of
`E ⟶ F` is approximated in `D_U`, by iterated weak approximation.  The octahedral axiom glues the
two approximations, and gives the bound for the aisle.

## Main results

* `DCAG.WeakApproximability.GluingSetup.nonempty_pLift_shift_iStar_obj`: morphisms from `(i^*G)[n]`
  to `i^*Y`, for `Y ∈ D^{≤K}` and `-A-1 ≤ n ≤ A`, admit `P`-lifts: they are the image under `i^*` of
  morphisms `E ⟶ Y` with `E ∈ P`, up to an isomorphism of the source ([LP26, Lemma 4.6]).
* `DCAG.WeakApproximability.GluingSetup.liftableClass_closure`: the class of the objects `E'` of
  `D_Z` all of whose morphisms to `i^*Y`, `Y ∈ D^{≤K}`, admit `P`-lifts is closed under coproducts
  and extensions, and contains `⟨i^*G⟩^[-A,A]` ([LP26, Proposition 4.8]).
* `DCAG.WeakApproximability.exists_weakApproximationData_of_setup`: `G`, the glued `t`-structure and
  the bound `3A` are weak approximation data on `D`.

## References

* [LP26, Theorem 1.1, Lemma 4.6, Proposition 4.8, Remarks 4.9 and 5.1]
* [BNP23, Lemmas 5.4 and 5.5]
-/

public section

namespace DCAG.WeakApproximability


open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe v uZ uD uU

namespace GluingSetup

variable {DZ : Type uZ} {D : Type uD} {DU : Type uU}
  [Category.{v} DZ] [Category.{v} D] [Category.{v} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
  [CategoryTheory.IsTriangulated DU]

/-- The glued-aisle identity with the `t`-structure of the supplied data on
`D_U`. -/
theorem tD_glued_approxU (S : GluingSetup DZ D DU) :
    S.tD.le 0 = gluedLe S.R.iStar S.R.jStar S.tZ S.dataU.t 0 := by
  rw [S.dataU_t]
  exact S.tD_glued

/-- The `j_!G_U` envelope hypothesis with the generator of the supplied data
on `D_U`. -/
theorem jShriek_approxU_G_mem_envelope_zero (S : GluingSetup DZ D DU) :
    envelope.{v} S.G 0 0 (S.R.jShriek.obj S.dataU.G) := by
  rw [S.dataU_G]
  exact S.jShriek_GU_mem_envelope_zero

/-- The Hom-vanishing hypothesis with the bound of the supplied data on
`D_U`. -/
theorem hom_vanishing_approxU (S : GluingSetup DZ D DU) {Y : D}
    (hY : S.tD.le (-S.dataU.A) Y) (f : S.G ⟶ Y) : f = 0 := by
  rw [S.dataU_A] at hY
  exact S.hom_eq_zero_of_le hY f

/-- **Lemma 4.6** (`lem:onecell`).  In the standing setup (`GluingSetup`), every morphism from
`(i^*G)[n]` to `i^*Y`, with `Y ∈ D^{≤K}` and `-A-1 ≤ n ≤ A`, admits a `P`-lift.

Source statement: Assume \Cref{setup:standing}. Let $Y\in \mathcal{D}^{\leq K}$, $-A-1\leq n\leq A$,
and $f^\prime \colon (i^\ast G)[n]\to i^\ast Y$. Then $f^\prime$ admits a $\mathcal{P}$-lift.

"Admits a lift" is `Nonempty (PLift ...)`, since `PLift` is a structure of data.  The small
coproducts, part of "compactly generated" in [LP26, §2.1.2], are instance hypotheses. -/
@[paper LP26 "lem:onecell"]
theorem nonempty_pLift_shift_iStar_obj (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} D]
    {Y : D} (hY : S.tD.le S.K Y) {n : ℤ}
    (hn₁ : -S.A - 1 ≤ n) (hn₂ : n ≤ S.A)
    (f' : (S.R.iStar.obj S.G)⟦n⟧ ⟶ S.R.iStar.obj Y) :
    Nonempty (PLift S.R.iStar S.P f') := by
  have hY' : S.tD.le (S.dataU.A + 1) Y := by
    simpa only [K_eq, S.dataU_A] using hY
  have hn₁' : -S.dataU.A - 1 ≤ n := by simpa only [S.dataU_A] using hn₁
  have hn₂' : n ≤ S.dataU.A := by simpa only [S.dataU_A] using hn₂
  have hP : S.P = envelopeAndLe S.G S.tD S.dataU.A := by
    ext Z
    simp only [mem_P_iff, B_eq, K_eq, envelopeAndLe_iff, S.dataU_A, neg_mul]
  rw [hP]
  exact WeakApproximability.nonempty_pLift_shift_iStar_obj S.R S.dataU S.tD S.tZ S.tD_glued_approxU
    S.G
    S.G_mem_le_zero
    S.jShriek_approxU_G_mem_envelope_zero (fun hY f ↦ S.hom_vanishing_approxU hY f)
    hY' hn₁' hn₂' f'

/-- **Proposition 4.8** (`prop:closure`).  In the standing setup (`GluingSetup`), the class of the
objects `E'` of `D_Z` all of whose morphisms to `i^*Y`, `Y ∈ D^{≤K}`, admit `P`-lifts
(`liftableClass`, the $\mathcal{C}$ of the source) is strictly full and closed under small
coproducts and extensions, contains `(i^*G)[n]` for `-A-1 ≤ n ≤ A`, and satisfies
`⟨i^*G⟩^[-A,A] ⊆ Coprod((i^*G)[-A,A+1]) ⊆ C`.

Source statement: Assume \Cref{setup:standing}. The subcategory $\mathcal{C}$ is strictly full,
closed under small coproducts and extensions, and contains $(i^\ast G)[n]$ for $-A-1\leq n\leq A$.
Consequently, $\overline{\langle i^\ast G\rangle}^{[-A,A]}\subseteq \operatorname{Coprod}((i^\ast
G)[-A,A+1])\subseteq \mathcal{C}.$

The small coproducts, part of "compactly generated" in [LP26, §2.1.2], are instance hypotheses. -/
@[paper LP26 "prop:closure"]
theorem liftableClass_closure (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} DZ] [HasCoproducts.{v} D] :
    (liftableClass S.R.iStar S.P (S.tD.le S.K)).IsClosedUnderIsomorphisms ∧
    (∀ J : Type v, (liftableClass S.R.iStar S.P (S.tD.le S.K)).IsClosedUnderColimitsOfShape
      (Discrete J)) ∧
    (liftableClass S.R.iStar S.P (S.tD.le S.K)).IsTriangulatedClosed₂ ∧
    (∀ n : ℤ, -S.A - 1 ≤ n → n ≤ S.A →
      liftableClass S.R.iStar S.P (S.tD.le S.K) ((S.R.iStar.obj S.G)⟦n⟧)) ∧
    envelope.{v} (S.R.iStar.obj S.G) (-S.A) S.A ≤
      Coprod.{v} (shiftInterval (S.R.iStar.obj S.G) (-S.A) (S.A + 1)) ∧
    Coprod.{v} (shiftInterval (S.R.iStar.obj S.G) (-S.A) (S.A + 1)) ≤
      liftableClass S.R.iStar S.P (S.tD.le S.K) := by
  let : S.P.IsClosedUnderIsomorphisms := S.isClosedUnderIsomorphisms_P
  let : S.P.IsTriangulatedClosed₂ := S.isTriangulatedClosed₂_P
  let : (S.tD.le S.K).IsTriangulatedClosed₂ := TStructure.isTriangulatedClosed₂_le S.tD S.K
  let (J : Type v) : PreservesColimitsOfShape (Discrete J) S.R.iStar := by
    let := Adjunction.leftAdjoint_preservesColimits.{v, v} S.R.iStarAdj
    infer_instance
  let (J : Type v) : S.P.IsClosedUnderColimitsOfShape (Discrete J) :=
    S.isClosedUnderColimitsOfShape_P J
  have hPK : S.P ≤ S.tD.le S.K := fun _ hX ↦ (S.mem_P_iff.mp hX).2
  have hKshift {X : D} (hX : S.tD.le S.K X) : S.tD.le S.K (X⟦(1 : ℤ)⟧) :=
    S.tD.le_monotone (show S.K - 1 ≤ S.K by lia) _ (S.tD.le_shift S.K 1 (S.K - 1) (by ring) X hX)
  have hshift (n : ℤ) (hn₁ : -S.A - 1 ≤ n) (hn₂ : n ≤ S.A) :
      liftableClass S.R.iStar S.P (S.tD.le S.K) ((S.R.iStar.obj S.G)⟦n⟧) :=
    liftableClass_iff.mpr fun hY f' ↦ S.nonempty_pLift_shift_iStar_obj hY hn₁ hn₂ f'
  exact ⟨liftableClass_strictFull _ _ _, liftableClass_coproducts _ _ _,
    liftableClass_extensions _ _ _ hPK hKshift, hshift,
    envelope_le_coprod_shiftInterval_succ _ _ _,
    coprod_shiftInterval_le_liftableClass _ _ _ _ _ hPK hKshift hshift⟩

/-- **Remark 4.9** (unlabelled).  In the standing setup (`GluingSetup`), every morphism
`f' : E' ⟶ i^*Y` with `E' ∈ ⟨i^*G⟩^[-A,A]` and `Y ∈ D^{≤K}` admits a `P`-lift: `E'` lies in the
class of objects whose morphisms admit `P`-lifts (`liftableClass_closure`).  No approximability of
`D` is assumed, as it is for the induction on the number of cones in [BNP23, Lemmas 5.4 and 5.5].

Source statement: \Cref{prop:closure} replaces the induction on the number of cones in
\cite[Lemmas 5.4 and 5.5]{Burke/Neeman/Pauwels:2023}, which requires approximability. -/
@[paper LP26 "4.9"]
theorem nonempty_pLift_of_envelope (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} DZ] [HasCoproducts.{v} D]
    {E' : DZ} (hE' : envelope.{v} (S.R.iStar.obj S.G) (-S.A) S.A E')
    {Y : D} (hY : S.tD.le S.K Y) (f' : E' ⟶ S.R.iStar.obj Y) :
    Nonempty (PLift S.R.iStar S.P f') := by
  obtain ⟨-, -, -, -, henvelope, hlifts⟩ := S.liftableClass_closure
  exact liftableClass_iff.mp (hlifts E' (henvelope E' hE')) hY f'

/-- **Remark 5.1** (unlabelled), the stage on `D_Z` of the proof of Theorem 1.1
(`thm:glueing_weak_approx`).  In the standing setup (`GluingSetup`), every `F ∈ D^{≤0}` admits a
distinguished triangle `E ⟶ F ⟶ N ⟶ E⟦1⟧` with `E ∈ P = ⟨G⟩^[-B,B] ∩ D^{≤K}` and `i^*N ∈ D_Z^{≤-1}`:
the approximation `E' ⟶ i^*F` given by the weak approximation data of `D_Z`, with `E'` only known to
lie in `⟨i^*G⟩^[-A,A]`, is lifted by `nonempty_pLift_of_envelope`.

Source statement: (On $\mathcal{D}_Z$) In \cite{Burke/Neeman/Pauwels:2023}, the approximation
$E^\prime \to i^\ast X$ has $E^\prime \in \overline{\langle i^\ast G\rangle}^{[-A,A]}_A$ (see loc.\
cit.\ for notation). By \cite[Lemma 5.5]{Burke/Neeman/Pauwels:2023}, it can be lifted. In fact,
loc.\ cit.\ proceeds by induction on the number of cones, which requires approximability. Here
$E^\prime$ is only known to lie in $\overline{\langle i^\ast G\rangle}^{[-A,A]}$. Instead, it is
lifted by \Cref{prop:closure}. -/
@[paper LP26 "5.1" "(on D_Z)"]
theorem exists_firstApproximation (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} DZ] [HasCoproducts.{v} D]
    {F : D} (hF : S.tD.le 0 F) :
    ∃ (E N : D) (q : E ⟶ F) (r : F ⟶ N) (s : N ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk q r s ∈ distTriang D ∧
      envelope.{v} S.G (-S.B) S.B E ∧ S.tD.le S.K E ∧
      S.tZ.le (-1) (S.R.iStar.obj N) := by
  have hiF : S.dataZ.t.le 0 (S.R.iStar.obj F) := by
    rw [S.dataZ_t]
    exact le_iStar_obj_of_le S.R.iStar S.R.jStar S.tD S.tZ S.tU S.tD_glued 0 hF
  obtain ⟨E', Z, f', g', h', hT', hE', hZ⟩ := S.dataZ.exists_triangle _ hiF
  have hE'' : envelope.{v} (S.R.iStar.obj S.G) (-S.A) S.A E' := by
    simpa only [S.dataZ_G, S.dataZ_A] using hE'
  have hZ' : S.tZ.le (-1) Z := by
    rw [← S.dataZ_t]
    exact hZ
  have hFK : S.tD.le S.K F := by
    apply S.tD.le_monotone (show 0 ≤ S.K by have := S.K_eq; have := S.A_pos; lia) F hF
  obtain ⟨L⟩ := S.nonempty_pLift_of_envelope hE'' hFK f'
  obtain ⟨N, r, s, hN⟩ := distinguished_cocone_triangle L.q
  let φ := isoTriangleOfIso₁₂ _ _ (S.R.iStar.map_distinguished _ hN) hT' L.θ (Iso.refl _)
    ((Category.comp_id _).trans L.comm)
  have hiN : S.tZ.le (-1) (S.R.iStar.obj N) :=
    (S.tZ.le (-1)).prop_of_iso (Triangle.π₃.mapIso φ).symm hZ'
  exact ⟨L.source, N, L.q, r, s, hN, (S.mem_P_iff.mp L.source_mem).1,
    (S.mem_P_iff.mp L.source_mem).2, hiN⟩

/-- **Remark 5.1** (unlabelled), the octahedra of the last paragraph of the proof of Theorem 1.1
(`thm:glueing_weak_approx`).  In the standing setup (`GluingSetup`), let `E₁ ⟶ F ⟶ N ⟶ E₁⟦1⟧` be
distinguished with `E₁ ∈ ⟨G⟩^[-B,B]` and `i^*N ∈ D_Z^{≤-1}` (the stage on `D_Z`,
`exists_firstApproximation`), and `V ⟶ j^*N ⟶ R ⟶ V⟦1⟧` distinguished with `V ∈ ⟨G_U⟩^[a,b]`,
`-B ≤ a`, `b ≤ B`, and `R ∈ D_U^{≤-1}` (the stage on `D_U`,
`exists_distTriang_envelope_le_neg_one_of_le`).  Complete `ψ = ε_N ∘ j_!(c) : j_!V ⟶ N` to a
distinguished triangle `j_!V ⟶ N ⟶ D'' ⟶ j_!V⟦1⟧`.  Then `D'' ∈ D^{≤-1}` (by the octahedral axiom
`D''` is an extension of `i_*i^*N` by `j_!R`, and both lie in the glued aisle `D^{≤-1}`), and the
cocone `E` of `ρ ∘ r : F ⟶ D''` lies in `⟨G⟩^[-B,B]` (it is an extension of `j_!V` by `E₁`), giving
the approximating triangle `E ⟶ F ⟶ D'' ⟶ E⟦1⟧`.

Source statement (Remark 5.1): (On $\mathcal{D}_U$) The octahedra are those in the last paragraph
of the proof of \cite[Theorem 5.1]{Burke/Neeman/Pauwels:2023}. [...]

Source statement (proof of Theorem 1.1): Complete to a
distinguished triangle $j_! V\xrightarrow{\psi} N \xrightarrow{\rho} D^{\prime\prime}\to j_!
V[1]$. We claim that $D^{\prime\prime}\in \mathcal{D}^{\leq -1}$. [...] Complete to a
distinguished triangle $E\to X\xrightarrow{\rho\circ r} D^{\prime\prime}\to E[1]$. [...] As
$2A+1\leq 3A$, \Cref{lem:closures}\eqref{lem:closures2} gives $j_! V\in \overline{\langle
G\rangle}^{[-3A,3A]}$. [...] Thus, $E\to X\to D^{\prime\prime}\to E[1]$ is a distinguished
triangle with $E\in \overline{\langle G\rangle}^{[-3A,3A]}$ and $D^{\prime\prime}\in
\mathcal{D}^{\leq -1}$.

The stage on `D_U` gives `V ∈ ⟨G_U⟩^[-A,2A+1]`, the case `a = -A`, `b = 2A + 1`: `2A + 1 ≤ 3A = B`,
as `A` is a positive integer (`GluingSetup.A_pos`).  Then `j_!V ∈ ⟨G⟩^[a,b]`
(`envelope_jShriek_obj`), and `⟨G⟩^[a,b] ⊆ ⟨G⟩^[-B,B]`. -/
@[paper LP26 "5.1" "(octahedra)"]
theorem exists_distTriang_of_stages (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} D]
    {E₁ F N : D} (q : E₁ ⟶ F) (r : F ⟶ N) (s : N ⟶ E₁⟦(1 : ℤ)⟧)
    (hT : Triangle.mk q r s ∈ distTriang D) (hE₁ : envelope.{v} S.G (-S.B) S.B E₁)
    (hiN : S.tZ.le (-1) (S.R.iStar.obj N))
    {V R : DU} (c : V ⟶ S.R.jStar.obj N) (c' : S.R.jStar.obj N ⟶ R) (d : R ⟶ V⟦(1 : ℤ)⟧)
    (hVR : Triangle.mk c c' d ∈ distTriang DU) {a b : ℤ} (ha : -S.B ≤ a) (hb : b ≤ S.B)
    (hV : envelope.{v} S.GU a b V) (hR : S.tU.le (-1) R) :
    ∃ (D'' E : D) (ρ : N ⟶ D'') (δ : D'' ⟶ (S.R.jShriek.obj V)⟦(1 : ℤ)⟧) (f : E ⟶ F)
      (h : D'' ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk ((S.R.jShriekAdj.homEquiv V N).symm c) ρ δ ∈ distTriang D ∧
      Triangle.mk f (r ≫ ρ) h ∈ distTriang D ∧
      envelope.{v} S.G (-S.B) S.B E ∧ S.tD.le (-1) D'' := by
  let p : S.R.jShriek.obj V ⟶ N := (S.R.jShriekAdj.homEquiv V N).symm c
  obtain ⟨C, k, l, hC⟩ := distinguished_cocone_triangle p
  -- the octahedral axiom for `ψ = ε_N ∘ j_!(c)`: a triangle `j_!R ⟶ D'' ⟶ i_*i^*N ⟶ j_!R⟦1⟧`
  have hp : S.R.jShriek.map c ≫ S.R.jShriekAdj.counit.app N = p :=
    (S.R.jShriekAdj.homEquiv_counit _ _ c).symm
  obtain ⟨u₀, v₀, hO, -⟩ := exists_distTriang_cones_comp (S.R.jShriek.map c)
    (S.R.jShriekAdj.counit.app N) _ _ _ _ k l (S.R.jShriek.map_distinguished _ hVR)
    (S.R.first_distinguished N) (by rw [hp]; exact hC)
  -- both ends lie in the glued aisle `D^{≤ -1}`, and aisles are closed under extensions
  have hCle : S.tD.le (-1) C := (S.tD.isLE₂ _ hO (-1)
    ⟨le_jShriek_obj_of_le S.R.iStar S.R.jShriek S.R.jStar S.tD S.tZ S.tU S.tD_glued
      S.R.jShriekAdj S.R.jShriekCompIStarIso (-1) hR⟩
    ⟨le_iLower_obj_of_le S.R.iStar S.R.iLower S.R.jStar S.tD S.tZ S.tU S.tD_glued
      S.R.iStarAdj S.R.iLowerCompJStarIso (-1) hiN⟩).le
  obtain ⟨E', f, h, hE'⟩ := distinguished_cocone_triangle₁ (r ≫ k)
  obtain ⟨u, v, huv⟩ := exists_distTriang_cocones_comp r k q s p l f h hT hC hE'
  have hJX : envelope.{v} S.G (-S.B) S.B (S.R.jShriek.obj V) :=
    envelope_mono S.G ha hb _
      (envelope_jShriek_obj S.R S.GU S.G S.jShriek_GU_mem_envelope_zero hV)
  have hE'env : envelope.{v} S.G (-S.B) S.B E' := by
    let : (envelope.{v} S.G (-S.B) S.B).IsTriangulatedClosed₂ :=
      envelope_isTriangulatedClosed₂ S.G (-S.B) S.B
    exact (envelope.{v} S.G (-S.B) S.B).ext_of_isTriangulatedClosed₂
      (Triangle.mk u v (p ≫ s)) huv hE₁ hJX
  exact ⟨C, E', k, l, f, h, hC, hE', hE'env, hCle⟩

end GluingSetup

section Theorem11

variable {DZ : Type uZ} {D : Type uD} {DU : Type uU}
  [Category.{v} DZ] [Category.{v} D] [Category.{v} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
  [CategoryTheory.IsTriangulated DU]

/-- **The approximation triangles on `D`**: in the standing setup (`GluingSetup`), every
`F ∈ D^{≤0}` has a distinguished triangle `E ⟶ F ⟶ C ⟶ E⟦1⟧` with `E ∈ ⟨G⟩^[-B,B]` and
`C ∈ D^{≤-1}`, where `B = 3A`. -/
theorem GluingSetup.exists_distTriang_envelope_le_neg_one (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} DZ] [HasCoproducts.{v} D] {F : D} (hF : S.tD.le 0 F) :
    ∃ (E C : D) (f : E ⟶ F) (g : F ⟶ C) (h : C ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang D ∧ envelope.{v} S.G (-S.B) S.B E ∧ S.tD.le (-1) C := by
  obtain ⟨E, N, q, r, s, hN, hE, hEK, hiN⟩ := S.exists_firstApproximation hF
  have hFK : S.tD.le S.K F := by
    apply S.tD.le_monotone (show 0 ≤ S.K by have := S.K_eq; have := S.A_pos; lia) F hF
  have hEKshift : S.tD.le S.K (E⟦(1 : ℤ)⟧) := by
    apply S.tD.le_monotone (show S.K - 1 ≤ S.K by lia)
    exact S.tD.le_shift S.K 1 (S.K - 1) (by ring) E hEK
  have hNK : S.tD.le S.K N :=
    (S.tD.isLE₂ (Triangle.mk q r s).rotate (rot_of_distTriang _ hN) S.K
      ⟨hFK⟩ ⟨hEKshift⟩).le
  have hjN : S.dataU.t.le (S.dataU.A + 1) (S.R.jStar.obj N) :=
    le_jStar_obj_of_le S.R.iStar S.R.jStar S.tD S.tZ S.dataU.t S.tD_glued_approxU _
      (by rwa [S.dataU_A, ← S.K_eq])
  obtain ⟨V, R, c, c', d, hVR, hV, hR⟩ :=
    exists_distTriang_envelope_le_neg_one_of_le S.dataU hjN
  rw [S.dataU_G, S.dataU_A] at hV
  rw [S.dataU_t] at hR
  have hA := S.A_pos
  obtain ⟨D'', E', ρ, -, f, h, -, hE', hE'env, hCle⟩ :=
    S.exists_distTriang_of_stages q r s hN hE hiN c c' d hVR
      (by have := S.B_eq; lia) (by have := S.B_eq; lia) hV hR
  exact ⟨E', D'', f, r ≫ ρ, h, hE', hE'env, hCle⟩

/-- **Weak approximation data on `D`** ([LP26, Theorem 1.1], the reverse implication).  In the
standing setup (`GluingSetup`), the normalized generator `G = G'[m] ⊕ j_!G_U`, the glued
`t`-structure and the bound `B = 3A` form weak approximation data on `D`.

The approximation triangle of `F ∈ D^{≤0}` is obtained in two stages: an approximation of `i^*F` is
lifted to `D` (`exists_firstApproximation`); the `j^*`-component of its cone is approximated in
`D_U` (`exists_distTriang_envelope_le_neg_one_of_le`); two octahedra combine the two
(`exists_distTriang_of_stages`). -/
theorem exists_weakApproximationData_of_setup (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} DZ] [HasCoproducts.{v} D] :
    ∃ (W : WeakApproximationData.{v} D), W.t = S.tD ∧ W.G = S.G ∧ W.A = S.B := by
  have hBpos : 0 < S.B := by have := S.B_eq; have := S.A_pos; lia
  have hGmem : S.tD.le S.B S.G := by
    apply S.tD.le_monotone (show 0 ≤ S.B by lia) S.G S.G_mem_le_zero
  have hvan : ∀ {Y : D}, S.tD.le (-S.B) Y → ∀ f : S.G ⟶ Y, f = 0 := by
    intro Y hY f
    apply S.hom_eq_zero_of_le _ f
    exact S.tD.le_monotone (by have := S.B_eq; have := S.A_pos; lia) Y hY
  refine ⟨{
    G := S.G
    t := S.tD
    A := S.B
    isWeakApproximationData.A_pos := hBpos
    isWeakApproximationData.G_compact := S.G_compact
    isWeakApproximationData.G_isZeroDetecting := S.G_isZeroDetecting
    isWeakApproximationData.G_mem_le := hGmem
    isWeakApproximationData.hom_vanishing := hvan
    isWeakApproximationData.exists_triangle := ?_ }, rfl, rfl, rfl⟩
  exact fun F hF ↦ S.exists_distTriang_envelope_le_neg_one hF

/-- If the standing setup (`GluingSetup`) is given for a recollement `D_Z → D → D_U`, then `D` is
weakly approximable. -/
theorem isWeaklyApproximable_of_setup (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} DZ] [HasCoproducts.{v} D] :
    IsWeaklyApproximable.{v} D := by
  obtain ⟨W, _⟩ := exists_weakApproximationData_of_setup S
  exact (isWeaklyApproximable_iff _).mpr ⟨W⟩

end Theorem11
end DCAG.WeakApproximability
