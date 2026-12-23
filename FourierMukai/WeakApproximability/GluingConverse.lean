/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.WeakApproximability.AisleLiftSetup
import FourierMukai.WeakApproximability.AisleLift
import FourierMukai.WeakApproximability.LiftableClosure
import FourierMukai.Tags.Attribute
import Mathlib.Tactic

/-!
# The reverse implication in Theorem 1.1

This file proves Lemma 4.6 and Proposition 4.8 of Lank--Pauwels under Setup 4.4 and assembles the
closing argument of their §4. Starting with an approximation of `i^*F`, Proposition 4.8 lifts its
first morphism to `D`. After taking the cone, Lemma 4.6's approximation (which is the shifted form
of Lemma 3.4) approximates its `j^*`-component. Remark 3.2(2) glues the two approximations, and
Lemma 4.2 detects the required aisle bound.

## Main results

* `RelativeWeakApprox.PaperM2.GluingSetup.nonempty_pLift_shift_iStar_obj`: Lemma 4.6: under
  Setup 4.4, morphisms from `(i^*G)[n]` to `i^*Y` admit `P`-lifts.
* `RelativeWeakApprox.PaperM2.GluingSetup.liftableClass_closure`: Proposition 4.8: the closure
  properties of the class of objects admitting `P`-lifts.
* `RelativeWeakApprox.PaperM2.exists_paperWeakApproximationData_of_setup`: Theorem 1.1, reverse
  implication (the §4 assembly): Under Setup 4.4, the displayed normalized generator, glued
  `t`-structure.
-/

@[expose] public section

namespace RelativeWeakApprox.PaperM2

open RelativeWeakApprox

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
`D_U`.  This is only a repackaging of `GluingSetup.tD_glued`. -/
theorem tD_glued_approxU (S : GluingSetup DZ D DU) :
    S.tD.le 0 = gluedLe S.R.iStar S.R.jStar S.tZ S.dataU.t 0 := by
  rw [S.dataU_t]
  exact S.tD_glued

/-- The `j_!G_U` envelope hypothesis with the generator of the supplied data
on `D_U`. -/
theorem jShriek_approxU_G_mem_envelope_zero (S : GluingSetup DZ D DU) :
    envelope S.G 0 0 (S.R.jShriek.obj S.dataU.G) := by
  rw [S.dataU_G]
  exact S.jShriek_GU_mem_envelope_zero

/-- The Hom-vanishing hypothesis with the bound of the supplied data on
`D_U`. -/
theorem hom_vanishing_approxU (S : GluingSetup DZ D DU) {Y : D}
    (hY : S.tD.le (-S.dataU.A) Y) (f : S.G ⟶ Y) : f = 0 := by
  rw [S.dataU_A] at hY
  exact S.G_hom_vanishing hY f

/-- **Lemma 4.6** (`lem:onecell`).  Under Setup 4.4 (`setup:standing`), every morphism from
`(i^*G)[n]` to `i^*Y`, with `Y ∈ D^{≤K}` and `-A-1 ≤ n ≤ A`, admits a `P`-lift.

Source statement: Assume \Cref{setup:standing}. Let $Y\in \mathcal{D}^{\leq K}$, $-A-1\leq n\leq A$,
and $f^\prime \colon (i^\ast G)[n]\to i^\ast Y$. Then $f^\prime$ admits a $\mathcal{P}$-lift.

"Admits a lift" is `Nonempty (PLift ...)`, since `PLift` is a structure of data.  The small
coproducts, part of "compactly generated" in [LP26, §2.1.2], are instance hypotheses. -/
@[paper LP26 "lem:onecell"]
theorem nonempty_pLift_shift_iStar_obj (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} D] [HasCoproducts.{v} DU]
    {Y : D} (hY : S.tD.le S.K Y) {n : ℤ}
    (hn₁ : -S.A - 1 ≤ n) (hn₂ : n ≤ S.A)
    (f' : (S.R.iStar.obj S.G)⟦n⟧ ⟶ S.R.iStar.obj Y) :
    Nonempty (PLift S.R.iStar S.P f') := by
  have hY' : S.tD.le (S.dataU.A + 1) Y := by
    simpa only [K, S.dataU_A] using hY
  have hn₁' : -S.dataU.A - 1 ≤ n := by simpa only [S.dataU_A] using hn₁
  have hn₂' : n ≤ S.dataU.A := by simpa only [S.dataU_A] using hn₂
  have hP : S.P = envelopeAndLe S.G S.tD S.dataU.A := by
    ext Z
    simp only [P, B, K, envelopeAndLe, S.dataU_A, ObjectProperty.prop_inf_iff, neg_mul]
  rw [hP]
  exact PaperM2.nonempty_pLift_shift_iStar_obj S.R S.dataU S.tD S.tZ S.tD_glued_approxU S.G
    S.G_mem_le_zero
    S.jShriek_approxU_G_mem_envelope_zero (fun hY f => S.hom_vanishing_approxU hY f)
    hY' hn₁' hn₂' f'

/-- **Proposition 4.8** (`prop:closure`).  Under Setup 4.4 (`setup:standing`), the class of the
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
    [HasCoproducts.{v} DZ] [HasCoproducts.{v} D] [HasCoproducts.{v} DU] :
    (liftableClass S.R.iStar S.P (S.tD.le S.K)).IsClosedUnderIsomorphisms ∧
    (∀ J : Type v, (liftableClass S.R.iStar S.P (S.tD.le S.K)).IsClosedUnderColimitsOfShape
      (Discrete J)) ∧
    (liftableClass S.R.iStar S.P (S.tD.le S.K)).IsTriangulatedClosed₂ ∧
    (∀ n : ℤ, -S.A - 1 ≤ n → n ≤ S.A →
      liftableClass S.R.iStar S.P (S.tD.le S.K) ((S.R.iStar.obj S.G)⟦n⟧)) ∧
    envelope (S.R.iStar.obj S.G) (-S.A) S.A ≤
      Coprod (shiftInterval (S.R.iStar.obj S.G) (-S.A) (S.A + 1)) ∧
    Coprod (shiftInterval (S.R.iStar.obj S.G) (-S.A) (S.A + 1)) ≤
      liftableClass S.R.iStar S.P (S.tD.le S.K) := by
  let : S.P.IsClosedUnderIsomorphisms := S.P_isClosedUnderIsomorphisms
  let : S.P.IsTriangulatedClosed₂ := S.P_extensions
  let : (S.tD.le S.K).IsTriangulatedClosed₂ := TStructure.le_isTriangulatedClosed₂ S.tD S.K
  let (J : Type v) : PreservesColimitsOfShape (Discrete J) S.R.iStar := by
    let := Adjunction.leftAdjoint_preservesColimits.{v, v} S.R.iStarAdj
    infer_instance
  let (J : Type v) : S.P.IsClosedUnderColimitsOfShape (Discrete J) := S.P_coproducts J
  have hPK : S.P ≤ S.tD.le S.K := fun _ hX ↦ hX.2
  have hKshift {X : D} (hX : S.tD.le S.K X) : S.tD.le S.K (X⟦(1 : ℤ)⟧) :=
    S.tD.le_monotone (show S.K - 1 ≤ S.K by lia) _ (S.tD.le_shift S.K 1 (S.K - 1) (by ring) X hX)
  have hshift (n : ℤ) (hn₁ : -S.A - 1 ≤ n) (hn₂ : n ≤ S.A) :
      liftableClass S.R.iStar S.P (S.tD.le S.K) ((S.R.iStar.obj S.G)⟦n⟧) :=
    fun hY f' ↦ S.nonempty_pLift_shift_iStar_obj hY hn₁ hn₂ f'
  exact ⟨liftableClass_strictFull _ _ _, liftableClass_coproducts _ _ _,
    liftableClass_extensions _ _ _ hPK hKshift, hshift,
    envelope_le_coprod_shiftInterval_succ _ _ _,
    coprod_shiftInterval_le_liftableClass _ _ _ _ _ hPK hKshift hshift⟩

/-- **Remark 4.9** (unlabelled).  Under Setup 4.4 (`setup:standing`), every morphism
`f' : E' ⟶ i^*Y` with `E' ∈ ⟨i^*G⟩^[-A,A]` and `Y ∈ D^{≤K}` admits a `P`-lift: Proposition 4.8
(`prop:closure`) lifts it with no approximability of `D` assumed, in place of the induction on the
number of cones of [Burke/Neeman/Pauwels:2023, Lemmas 5.4 and 5.5].

Source statement: \Cref{prop:closure} replaces the induction on the number of cones in
\cite[Lemmas 5.4 and 5.5]{Burke/Neeman/Pauwels:2023}, which requires approximability. -/
@[paper LP26 "4.9"]
theorem nonempty_pLift_of_envelope (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} DZ] [HasCoproducts.{v} D] [HasCoproducts.{v} DU]
    {E' : DZ} (hE' : envelope (S.R.iStar.obj S.G) (-S.A) S.A E')
    {Y : D} (hY : S.tD.le S.K Y) (f' : E' ⟶ S.R.iStar.obj Y) :
    Nonempty (PLift S.R.iStar S.P f') := by
  obtain ⟨-, -, -, -, henvelope, hlifts⟩ := S.liftableClass_closure
  exact hlifts E' (henvelope E' hE') hY f'

/-- **Remark 5.1** (unlabelled), the stage on `D_Z` of the proof of Theorem 1.1
(`thm:glueing_weak_approx`).  Under Setup 4.4, every `F ∈ D^{≤0}` admits a distinguished triangle
`E ⟶ F ⟶ N ⟶ E⟦1⟧` with `E ∈ P = ⟨G⟩^[-B,B] ∩ D^{≤K}` and `i^*N ∈ D_Z^{≤-1}`: the approximation
`E' ⟶ i^*F` given by the weak approximation data of `D_Z`, with `E'` only known to lie in
`⟨i^*G⟩^[-A,A]`, is lifted by Proposition 4.8 (`nonempty_pLift_of_envelope`).

Source statement: (On $\mathcal{D}_Z$) In \cite{Burke/Neeman/Pauwels:2023}, the approximation
$E^\prime \to i^\ast X$ has $E^\prime \in \overline{\langle i^\ast G\rangle}^{[-A,A]}_A$ (see loc.\
cit.\ for notation). By \cite[Lemma 5.5]{Burke/Neeman/Pauwels:2023}, it can be lifted. In fact,
loc.\ cit.\ proceeds by induction on the number of cones, which requires approximability. Here
$E^\prime$ is only known to lie in $\overline{\langle i^\ast G\rangle}^{[-A,A]}$. Instead, it is
lifted by \Cref{prop:closure}. -/
@[paper LP26 "5.1" "(on D_Z)"]
theorem exists_firstApproximation (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} DZ] [HasCoproducts.{v} D] [HasCoproducts.{v} DU]
    {F : D} (hF : S.tD.le 0 F) :
    ∃ (E N : D) (q : E ⟶ F) (r : F ⟶ N) (s : N ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk q r s ∈ distTriang D ∧
      envelope S.G (-S.B) S.B E ∧ S.tD.le S.K E ∧
      S.tZ.le (-1) (S.R.iStar.obj N) := by
  have hiF : S.dataZ.t.le 0 (S.R.iStar.obj F) := by
    rw [S.dataZ_t]
    exact le_iStar_obj_of_le S.R.iStar S.R.jStar S.tD S.tZ S.tU S.tD_glued 0 hF
  obtain ⟨E', Z, f', g', h', hT', hE', hZ⟩ := S.dataZ.exists_triangle _ hiF
  have hE'' : envelope (S.R.iStar.obj S.G) (-S.A) S.A E' := by
    simpa only [S.dataZ_G, S.dataZ_A, G] using hE'
  have hZ' : S.tZ.le (-1) Z := by
    rw [← S.dataZ_t]
    exact hZ
  have hFK : S.tD.le S.K F := by
    apply S.tD.le_monotone (show 0 ≤ S.K by dsimp [K]; have := S.A_pos; omega) F hF
  obtain ⟨L⟩ := S.nonempty_pLift_of_envelope hE'' hFK f'
  obtain ⟨N, r, s, hN⟩ := distinguished_cocone_triangle L.q
  let Ti := S.R.iStar.mapTriangle.obj (Triangle.mk L.q r s)
  have hTi : Ti ∈ distTriang DZ := S.R.iStar.map_distinguished _ hN
  let φ := completeDistinguishedTriangleMorphism Ti (Triangle.mk f' g' h') hTi hT'
    L.θ.hom (𝟙 (S.R.iStar.obj F)) (by
      change S.R.iStar.map L.q ≫ 𝟙 (S.R.iStar.obj F) = L.θ.hom ≫ f'
      rw [Category.comp_id, L.comm])
  have : IsIso φ.hom₁ := by change IsIso L.θ.hom; infer_instance
  have : IsIso φ.hom₂ := by change IsIso (𝟙 (S.R.iStar.obj F)); infer_instance
  have : IsIso φ.hom₃ := by
    apply isIso₃_of_isIso₁₂ φ hTi hT'
    · infer_instance
    · infer_instance
  let eN' := asIso φ.hom₃
  let eN : Ti.obj₃ ≅ Z := eN'
  have hiN : S.tZ.le (-1) (S.R.iStar.obj N) :=
    (S.tZ.le (-1)).prop_of_iso eN.symm hZ'
  exact ⟨L.source, N, L.q, r, s, hN, L.source_mem.1, L.source_mem.2, hiN⟩

/-- **Remark 5.1** (unlabelled), the octahedra of the last paragraph of the proof of Theorem 1.1
(`thm:glueing_weak_approx`).  Under Setup 4.4, let `E₁ ⟶ F ⟶ N ⟶ E₁⟦1⟧` be distinguished with
`E₁ ∈ ⟨G⟩^[-B,B]` and `i^*N ∈ D_Z^{≤-1}` (the stage on `D_Z`, `exists_firstApproximation`), and
`V ⟶ j^*N ⟶ R ⟶ V⟦1⟧` distinguished with `V ∈ ⟨G_U⟩^[-B,B]` and `R ∈ D_U^{≤-1}` (the stage on
`D_U`, `exists_distTriang_envelope_le_neg_one_of_le`).  Complete `ψ = ε_N ∘ j_!(c) : j_!V ⟶ N` to
a distinguished triangle `j_!V ⟶ N ⟶ D'' ⟶ j_!V⟦1⟧`; then `D'' ∈ D^{≤-1}` (Remark 3.2(1)), and
the cocone `E` of `ρ ∘ r : F ⟶ D''` lies in `⟨G⟩^[-B,B]` (Remark 3.2(2)), giving the approximating
triangle `E ⟶ F ⟶ D'' ⟶ E⟦1⟧`.

Source statement: (On $\mathcal{D}_U$) The octahedra are those in the last paragraph of the proof
of \cite[Theorem 5.1]{Burke/Neeman/Pauwels:2023}.  The last paragraph: Complete to a
distinguished triangle $j_! V\xrightarrow{\psi} N \xrightarrow{\rho} D^{\prime\prime}\to j_!
V[1]$. We claim that $D^{\prime\prime}\in \mathcal{D}^{\leq -1}$. [...] Complete to a
distinguished triangle $E\to X\xrightarrow{\rho\circ r} D^{\prime\prime}\to E[1]$. [...] As
$2A+1\leq 3A$, \Cref{lem:closures}\eqref{lem:closures2} gives $j_! V\in \overline{\langle
G\rangle}^{[-3A,3A]}$. [...] Thus, $E\to X\to D^{\prime\prime}\to E[1]$ is a distinguished
triangle with $E\in \overline{\langle G\rangle}^{[-3A,3A]}$ and $D^{\prime\prime}\in
\mathcal{D}^{\leq -1}$.

The hypothesis `V ∈ ⟨G_U⟩^[-B,B]` (`B = 3A`) is implied by the printed `V ∈ ⟨G_U⟩^[-A,2A+1]`
of the stage on `D_U`, since `2A + 1 ≤ 3A`: the bound `A` of Setup 4.4 is a positive integer
(`GluingSetup.A_pos`, the maximum of the positive bounds of weak approximation data). -/
@[paper LP26 "5.1" "(octahedra)"]
theorem exists_distTriang_of_stages (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} D] [HasCoproducts.{v} DU]
    {E₁ F N : D} (q : E₁ ⟶ F) (r : F ⟶ N) (s : N ⟶ E₁⟦(1 : ℤ)⟧)
    (hT : Triangle.mk q r s ∈ distTriang D) (hE₁ : envelope S.G (-S.B) S.B E₁)
    (hiN : S.tZ.le (-1) (S.R.iStar.obj N))
    {V R : DU} (c : V ⟶ S.R.jStar.obj N) (c' : S.R.jStar.obj N ⟶ R) (d : R ⟶ V⟦(1 : ℤ)⟧)
    (hVR : Triangle.mk c c' d ∈ distTriang DU) (hV : envelope S.GU (-S.B) S.B V)
    (hR : S.tU.le (-1) R) :
    ∃ (D'' E : D) (ρ : N ⟶ D'') (δ : D'' ⟶ (S.R.jShriek.obj V)⟦(1 : ℤ)⟧) (f : E ⟶ F)
      (h : D'' ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk ((S.R.jShriekAdj.homEquiv V N).symm c) ρ δ ∈ distTriang D ∧
      Triangle.mk f (r ≫ ρ) h ∈ distTriang D ∧
      envelope S.G (-S.B) S.B E ∧ S.tD.le (-1) D'' := by
  let p : S.R.jShriek.obj V ⟶ N := (S.R.jShriekAdj.homEquiv V N).symm c
  obtain ⟨C, k, l, hC⟩ := distinguished_cocone_triangle p
  let Ti := S.R.iStar.mapTriangle.obj (Triangle.mk p k l)
  have hTi : Ti ∈ distTriang DZ := S.R.iStar.map_distinguished _ hC
  have hzero : IsZero Ti.obj₁ := S.R.iStar_jShriek_isZero V
  have : IsIso (S.R.iStar.map k) := (Ti.isZero₁_iff_isIso₂ hTi).1 hzero
  let ei : S.R.iStar.obj N ≅ S.R.iStar.obj C := asIso (S.R.iStar.map k)
  have hiC : S.tZ.le (-1) (S.R.iStar.obj C) :=
    (S.tZ.le (-1)).prop_of_iso ei hiN
  let Tj := S.R.jStar.mapTriangle.obj (Triangle.mk p k l)
  have hTj : Tj ∈ distTriang DU := S.R.jStar.map_distinguished _ hC
  let eV : Tj.obj₁ ≅ V := (asIso (S.R.jShriekAdj.unit.app V)).symm
  have hw : c = S.R.jShriekAdj.unit.app V ≫ S.R.jStar.map p := by
    change c = S.R.jShriekAdj.unit.app V ≫
      S.R.jStar.map ((S.R.jShriekAdj.homEquiv V N).symm c)
    simpa only [Equiv.apply_symm_apply] using
      (S.R.jShriekAdj.homEquiv_unit
        (f := (S.R.jShriekAdj.homEquiv V N).symm c))
  have hcomm : Tj.mor₁ = eV.hom ≫ c := by
    change S.R.jStar.map p = inv (S.R.jShriekAdj.unit.app V) ≫ c
    rw [hw]
    simp
  obtain ⟨l', hV'⟩ := exists_distinguished_triangle_same_mor₂ Tj hTj eV c hcomm
  let φR := completeDistinguishedTriangleMorphism (Triangle.mk c c' d)
    (Triangle.mk c Tj.mor₂ l') hVR hV' (𝟙 V) (𝟙 (S.R.jStar.obj N)) (by
      change c ≫ 𝟙 (S.R.jStar.obj N) = 𝟙 V ≫ c
      simp)
  have : IsIso φR.hom₁ := by change IsIso (𝟙 V); infer_instance
  have : IsIso φR.hom₂ := by change IsIso (𝟙 (S.R.jStar.obj N)); infer_instance
  have : IsIso φR.hom₃ := by
    apply isIso₃_of_isIso₁₂ φR hVR hV'
    · infer_instance
    · infer_instance
  let eR' := asIso φR.hom₃
  let eR : R ≅ Tj.obj₃ := eR'
  have hjC : S.tU.le (-1) (S.R.jStar.obj C) := (S.tU.le (-1)).prop_of_iso eR hR
  obtain ⟨E', f, h, hE'⟩ := distinguished_cocone_triangle₁ (r ≫ k)
  obtain ⟨u, v, huv⟩ := exists_distTriang_cocones_comp r k q s p l f h hT hC hE'
  have hJX : envelope S.G (-S.B) S.B (S.R.jShriek.obj V) :=
    envelope_jShriek_obj S.R S.GU S.G S.jShriek_GU_mem_envelope_zero hV
  have hE'env : envelope S.G (-S.B) S.B E' := by
    let : (envelope S.G (-S.B) S.B).IsTriangulatedClosed₂ :=
      envelope_isTriangulatedClosed₂ S.G (-S.B) S.B
    exact (envelope S.G (-S.B) S.B).ext_of_isTriangulatedClosed₂
      (Triangle.mk u v (p ≫ s)) huv hE₁ hJX
  have hCle : S.tD.le (-1) C := by
    rw [le_eq_gluedLe S.R.iStar S.R.jStar S.tD S.tZ S.tU S.tD_glued (-1)]
    exact ⟨hiC, hjC⟩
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

/-- **Theorem 1.1, reverse implication (the §4 assembly).**  Under Setup 4.4,
the displayed normalized generator, glued `t`-structure, and bound `B = 3A`
form weak approximation data on `D`.

The approximation triangle is obtained in two stages (Remark 5.1): Proposition 4.8 lifts an
approximation of `i^*F` (`exists_firstApproximation`); Lemma 3.4 approximates the
`j^*`-component of its cone (`exists_distTriang_jStar_obj_envelope`); the octahedra of Remark 3.2
combine the two (`exists_distTriang_of_stages`). -/
theorem exists_paperWeakApproximationData_of_setup (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} DZ] [HasCoproducts.{v} D] [HasCoproducts.{v} DU] :
    ∃ (W : PaperWeakApproximationData D), W.t = S.tD ∧ W.G = S.G ∧ W.A = S.B := by
  have hBpos : 0 < S.B := by dsimp [GluingSetup.B]; have := S.A_pos; omega
  have hGmem : S.tD.le S.B S.G := by
    apply S.tD.le_monotone (show 0 ≤ S.B by omega) S.G S.G_mem_le_zero
  have hvan : ∀ {Y : D}, S.tD.le (-S.B) Y → ∀ f : S.G ⟶ Y, f = 0 := by
    intro Y hY f
    apply S.G_hom_vanishing _ f
    exact S.tD.le_monotone (by dsimp [GluingSetup.B]; have := S.A_pos; omega) Y hY
  refine ⟨{
    G := S.G
    t := S.tD
    A := S.B
    isWeakApproximationData.A_pos := hBpos
    isWeakApproximationData.G_compact := S.G_compact
    isWeakApproximationData.G_paperGenerates := S.G_paperGenerates
    isWeakApproximationData.G_mem_le := hGmem
    isWeakApproximationData.hom_vanishing := hvan
    isWeakApproximationData.exists_triangle := ?_ }, rfl, rfl, rfl⟩
  intro F hF
  obtain ⟨E, N, q, r, s, hN, hE, hEK, hiN⟩ := S.exists_firstApproximation hF
  have hFK : S.tD.le S.K F := by
    apply S.tD.le_monotone (show 0 ≤ S.K by dsimp [GluingSetup.K]; have := S.A_pos; omega) F hF
  have hEKshift : S.tD.le S.K (E⟦(1 : ℤ)⟧) := by
    apply S.tD.le_monotone (show S.K - 1 ≤ S.K by omega)
    exact S.tD.le_shift S.K 1 (S.K - 1) (by ring) E hEK
  have hNK : S.tD.le S.K N := by
    exact (S.tD.isLE₂ (Triangle.mk q r s).rotate (rot_of_distTriang _ hN) S.K
      ⟨hFK⟩ ⟨hEKshift⟩).le
  have hNK' : S.tD.le (S.dataU.A + 1) N := by
    simpa only [GluingSetup.K, S.dataU_A] using hNK
  obtain ⟨X, V, w, c, d, hXV, hX, hXK, hV⟩ :=
    exists_distTriang_jStar_obj_envelope S.R S.dataU S.tD S.tZ S.tD_glued_approxU hNK'
  have hXB : envelope S.GU (-S.B) S.B X := by
    have hA := S.A_pos
    rw [← S.dataU_G]
    exact envelope_mono S.dataU.G (by dsimp only [GluingSetup.B]; rw [S.dataU_A]; omega)
      (by dsimp only [GluingSetup.B]; rw [S.dataU_A]; omega) X hX
  have hV' : S.tU.le (-1) V := by
    rw [← S.dataU_t]
    exact S.dataU.t.le_monotone (show -2 * S.dataU.A ≤ -1 by have := S.dataU.A_pos; omega)
      V hV
  obtain ⟨D'', E', ρ, -, f, h, -, hE', hE'env, hCle⟩ :=
    S.exists_distTriang_of_stages q r s hN hE hiN w c d hXV hXB hV'
  exact ⟨E', D'', f, r ≫ ρ, h, hE', hE'env, hCle⟩

/-- The categorical consequence of Theorem 1.1: Setup 4.4 implies that `D`
is weakly approximable (Definition 2.1, `def:weak_approx`). -/
theorem satisfiesPaperWA_of_setup (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} DZ] [HasCoproducts.{v} D] [HasCoproducts.{v} DU] :
    SatisfiesPaperWA D := by
  obtain ⟨W, _⟩ := exists_paperWeakApproximationData_of_setup S
  exact ⟨W⟩

end Theorem11
end RelativeWeakApprox.PaperM2

#print axioms RelativeWeakApprox.PaperM2.exists_paperWeakApproximationData_of_setup
#print axioms RelativeWeakApprox.PaperM2.satisfiesPaperWA_of_setup
