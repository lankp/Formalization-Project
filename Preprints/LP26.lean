/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.WeakApproximability.Defs
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.CategoryTheory.Limits.Presentation
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Generators
import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.CategoryTheory.Triangulated.Triangulated
import Mathlib.Tactic

/-!
# The numbered results of [LP26]

Each numbered result of [LP26] whose tagged declaration is in the default target of the
library, stated against the vocabulary of `FourierMukai/WeakApproximability/Defs.lean` and
proved by `sorry`: the challenge of Lake's comparator (`comparator/LP26.json`), whose solution is
`FourierMukaiTest/Comparator/LP26.lean`.  A theorem is named by the TeX label of its result, with
`:` and `-` written `_` (a result without a label by its kind and number, with `.` written `_`,
as `remark_4_9`), and by the part of an item the library states separately.  The results not
stated here are listed, with the reason, in `Preprints/LP26.todo`; those whose proofs need
AxiomMath are stated in `Preprints/Spaces/LP26.lean`.

The numbered definitions of [LP26] are not theorems of this file; they are rendered by these
declarations of `FourierMukai/WeakApproximability/Defs.lean`:

* Definition 2.1 (`def:weak_approx`): `RelativeWeakApprox.PaperM2.PaperWeakApproximationData`
  (weak approximation data) and `RelativeWeakApprox.PaperM2.SatisfiesPaperWA` (weakly
  approximable).
* Setup 4.1 (`setup:recollement`): `RelativeWeakApprox.Recollement`.
* Setup 4.4 (`setup:standing`): `RelativeWeakApprox.PaperM2.GluingSetup`.
* Definition 4.5 (`def:lift`): `RelativeWeakApprox.PLift`.

## References

* [LP26] P. Lank, B. Pauwels, *Gluing weak approximability along recollements*.
-/

namespace LP26

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe w v u
variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ (n : ℤ), (shiftFunctor T n).Additive] [Pretriangulated T]

/-- **Lemma 3.3** (`lem:aisle`): an aisle is closed under extensions.  In a distinguished
triangle `E ⟶ F ⟶ D ⟶ E⟦1⟧`, if `F` is in degree `≤ 0` and `D` is in degree
`≤ -m` with `1 ≤ m`, then `E` is in degree `≤ 0`.

Source statement: Let $(\mathcal{T}^{\leq 0},\mathcal{T}^{\geq 0})$ be a $t$-structure on a
triangulated category $\mathcal{T}$. Consider a distinguished triangle \begin{displaymath} E\to F\to
D\to E[1] \end{displaymath} where $F\in \mathcal{T}^{\leq 0}$ and $D\in \mathcal{T}^{\leq -m}$ for
some $m\geq 1$. Then $E\in \mathcal{T}^{\leq 0}$. -/
theorem lem_aisle
    (t : TStructure T) {E F D : T} (f : E ⟶ F) (g : F ⟶ D) (h : D ⟶ E⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ distTriang T) {m : ℤ} (hm : 1 ≤ m)
    (hF : t.le 0 F) (hD : t.le (-m) D) : t.le 0 E := by
  sorry

end

section

open RelativeWeakApprox RelativeWeakApprox.PaperM2
open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open scoped ZeroObject
universe v uZ uD uU
variable {DZ : Type uZ} {D : Type uD} {DU : Type uU}
  [Category.{v} DZ] [Category.{v} D] [Category.{v} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [IsTriangulated DZ] [IsTriangulated D] [IsTriangulated DU]

/-- **Lemma 4.6** (`lem:onecell`).  Every morphism from `(i^*G)[n]` to `i^*Y`, with
`Y ∈ D^{≤A+1}` and `-A-1 ≤ n ≤ A`, has a `P`-lift for
`P = ⟨G⟩^[-3A,3A] ∩ D^{≤A+1}`.

The weak approximation data on `D_U` supplies the common bound `A`; `hG_le`,
`hGU`, and `hvan` are respectively the statements `G ∈ D^{≤0}`,
`j_!G_U ∈ ⟨G⟩^[0,0]`, and `Hom(G,D^{≤-A}) = 0` from Setup 4.4.  The glued aisle
is specified by `hglue`.  The `HasCoproducts` hypotheses are needed by the
project's general functoriality theorem for envelopes.  No additional
recollement compatibility is assumed.  “Admits a lift” is rendered as
`Nonempty (PLift ...)`, because `PLift` contains categorical data and the
existence theorems for distinguished triangles eliminate only into `Prop`.

Source statement: Assume \Cref{setup:standing}. Let $Y\in \mathcal{D}^{\leq K}$, $-A-1\leq n\leq A$,
and $f^\prime \colon (i^\ast G)[n]\to i^\ast Y$. Then $f^\prime$ admits a $\mathcal{P}$-lift. -/
theorem lem_onecell [HasCoproducts.{v} DU] [HasCoproducts.{v} D]
    (R : Recollement DZ D DU) (WU : PaperWeakApproximationData DU)
    (tD : TStructure D) (tZ : TStructure DZ)
    (hglue : tD.le 0 = gluedLe R.iStar R.jStar tZ WU.t 0)
    (G : D) (hG_le : tD.le 0 G)
    (hGU : envelope G 0 0 (R.jShriek.obj WU.G))
    (hvan : ∀ {Z : D}, tD.le (-WU.A) Z → ∀ f : G ⟶ Z, f = 0)
    {Y : D} (hY : tD.le (WU.A + 1) Y) {n : ℤ}
    (hn₁ : -WU.A - 1 ≤ n) (hn₂ : n ≤ WU.A)
    (f' : (R.iStar.obj G)⟦n⟧ ⟶ R.iStar.obj Y) :
    Nonempty (PLift R.iStar (envelopeAndLe G tD WU.A) f') := by
  sorry

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.5** (`lem:hom_vanishing`). Let `H` be coproduct-compact and let the aisle `t.le 0` be
compactly generated by `H`. If `Hom(H, H⟦n⟧) = 0` for all `n ≥ n₀`, then
`Hom(H, Y) = 0` for every `Y ∈ t.le (-n₀)`.

Rendering of compact generation: the hypothesis `hgen` is literally
`t.le 0 = Coprod {H⟦n⟧ | n ≥ 0}`, using the project's inductive `Coprod` and
`shiftTail`. Compactness is the project's `IsCoproductCompact`. No additional
coproduct-existence or retract-closure hypothesis is imposed.

Source statement: Let $\mathcal{T}$ be a triangulated category admitting small coproducts. Choose
$H\in \mathcal{T}^c$. Denote by $\mathcal{T}^{\leq 0}$ the aisle compactly generated by $H$. Assume
that $\operatorname{Hom}(H,H[n])=0$ for all $n\geq n_0$. Then
$\operatorname{Hom}(H,\mathcal{T}^{\leq -n_0})=0$. -/
theorem lem_hom_vanishing (t : TStructure C) (H : C) [IsCompactAb H] (n₀ : ℤ)
    (hgen : t.le 0 = Coprod (shiftTail H 0))
    (h : ∀ n : ℤ, n₀ ≤ n → ∀ f : H ⟶ H⟦n⟧, f = 0)
    {Y : C} (hY : t.le (-n₀) Y) : ∀ f : H ⟶ Y, f = 0 := by
  sorry

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe w v u
variable {C : Type u} [Category.{v} C]
variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable (H : C) (a b : ℤ)

/-- **Lemma 3.1(1)** (`lem:closures1`), coproduct part.

Source statement: $\overline{\langle H\rangle}^{[a,b]}$ is closed under small coproducts,
extensions, and direct summands; in fact, it is the smallest strictly full subcategory of
$\mathcal{T}$ closed under these operations that contains $H[a,b]$. -/
theorem lem_closures1_coproducts [HasCoproducts.{v} C] (J : Type v) :
    (envelope H a b).IsClosedUnderColimitsOfShape (Discrete J) := by
  sorry

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe w v u
variable {C : Type u} [Category.{v} C]
variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable (H : C) (a b : ℤ)

/-- **Lemma 3.1(1)** (`lem:closures1`), extension part.

Source statement: $\overline{\langle H\rangle}^{[a,b]}$ is closed under small coproducts,
extensions, and direct summands; in fact, it is the smallest strictly full subcategory of
$\mathcal{T}$ closed under these operations that contains $H[a,b]$. -/
theorem lem_closures1_extensions : (envelope H a b).IsTriangulatedClosed₂ := by
  sorry

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe w v u
variable {C : Type u} [Category.{v} C]
variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable (H : C) (a b : ℤ)

/-- **Lemma 3.1(1)** (`lem:closures1`), direct-summand part.

Source statement: $\overline{\langle H\rangle}^{[a,b]}$ is closed under small coproducts,
extensions, and direct summands; in fact, it is the smallest strictly full subcategory of
$\mathcal{T}$ closed under these operations that contains $H[a,b]$. -/
theorem lem_closures1_direct_summands : (envelope H a b).IsStableUnderRetracts := by
  sorry

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe w v u
variable {C : Type u} [Category.{v} C]
variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable (H : C) (a b : ℤ)

/-- **Lemma 3.1(1)** (`lem:closures1`): the envelope is strictly full.

Source statement: $\overline{\langle H\rangle}^{[a,b]}$ is closed under small coproducts,
extensions, and direct summands; in fact, it is the smallest strictly full subcategory of
$\mathcal{T}$ closed under these operations that contains $H[a,b]$. -/
theorem lem_closures1_strictly_full : (envelope H a b).IsClosedUnderIsomorphisms := by
  sorry

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe w v u
variable {C : Type u} [Category.{v} C]
variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable (H : C) (a b : ℤ)

/-- **Lemma 3.1(1)** (`lem:closures1`): the envelope contains `H[a,b]`.

Source statement: $\overline{\langle H\rangle}^{[a,b]}$ is closed under small coproducts,
extensions, and direct summands; in fact, it is the smallest strictly full subcategory of
$\mathcal{T}$ closed under these operations that contains $H[a,b]$. -/
theorem lem_closures1_contains_shiftInterval : shiftInterval H a b ≤ envelope H a b := by
  sorry

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe w v u
variable {C : Type u} [Category.{v} C]
variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable (H : C) (a b : ℤ)

/-- **Lemma 3.1(1)** (`lem:closures1`), minimality.

Source statement: $\overline{\langle H\rangle}^{[a,b]}$ is closed under small coproducts,
extensions, and direct summands; in fact, it is the smallest strictly full subcategory of
$\mathcal{T}$ closed under these operations that contains $H[a,b]$. -/
theorem lem_closures1_smallest {Q : ObjectProperty C} [Q.IsClosedUnderIsomorphisms]
    [∀ (J : Type v), Q.IsClosedUnderColimitsOfShape (Discrete J)]
    [Q.IsTriangulatedClosed₂] [Q.IsStableUnderRetracts]
    (hQ : shiftInterval H a b ≤ Q) : envelope H a b ≤ Q := by
  sorry

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.1(2)** (`lem:closures2`), shift formula.  The paper's
`⟨H⟩^{[a,b]}[s] = ⟨H⟩^{[a-s,b-s]}`, with `H[a,b] = {H[-k] : a ≤ k ≤ b}`: the paper's shift `[n]` is
Mathlib's `⟦n⟧`, its `[s]` on a subcategory is `shiftImage _ s` and `⟨H⟩^{[a,b]}` is
`envelope H a b`, with the same sign of `s`. (`shiftTail H n₀ = {H⟦n⟧ : n ≥ n₀}` instead raises its
cutoff to `n₀ + s` under `⟦s⟧`, because it is indexed by `H[n]`, not by `H[-k]`.)

Source statement: $\overline{\langle H\rangle}^{[a,b]}[s] = \overline{\langle H\rangle}^{[a-s,b-s]}$
and $\overline{\langle H\rangle}^{[a,b]} \subseteq \overline{\langle
H\rangle}^{[a^\prime,b^\prime]}$ for all $s\in \mathbb{Z}$, $a^\prime\leq a$, and $b\leq b^\prime$.
-/
theorem lem_closures2_shift (H : C) (a b s : ℤ) :
    shiftImage (envelope H a b) s = envelope H (a - s) (b - s) := by
  sorry

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.1(2)** (`lem:closures2`), enlargement of the interval.

Source statement: $\overline{\langle H\rangle}^{[a,b]}[s] = \overline{\langle H\rangle}^{[a-s,b-s]}$
and $\overline{\langle H\rangle}^{[a,b]} \subseteq \overline{\langle
H\rangle}^{[a^\prime,b^\prime]}$ for all $s\in \mathbb{Z}$, $a^\prime\leq a$, and $b\leq b^\prime$.
-/
theorem lem_closures2_enlargement (H : C) {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b') :
    envelope H a b ≤ envelope H a' b' := by
  sorry

end

section

open RelativeWeakApprox
open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.CategoryTheory.Pretriangulated _root_.CategoryTheory.Triangulated
universe v v2 u u2
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable {D : Type u2} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **Lemma 3.1(3)** (`lem:closures3`).

Source statement: $F(\overline{\langle H\rangle}^{[a,b]}) \subseteq \overline{\langle
H^\prime\rangle}^{[a+c,b+d]}$ for any small coproduct preserving exact $F\colon \mathcal{T}\to
\mathcal{T}^\prime$ and $H^\prime \in \mathcal{T}^\prime$ with $F(H)\in \overline{\langle
H^\prime\rangle}^{[c,d]}$. -/
theorem lem_closures3 [HasCoproducts.{v} C] [HasCoproducts.{v} D] (G : C ⥤ D) [G.CommShift ℤ]
    [G.IsTriangulated]
    [∀ (ι : Type v), PreservesColimitsOfShape (Discrete ι) G]
    (H : C) (H' : D) (a b c d : ℤ) (hF : envelope H' c d (G.obj H)) {X : C}
    (hX : envelope H a b X) : envelope H' (a + c) (b + d) (G.obj X) := by
  sorry

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.1(4)** (`lem:closures4`), first part. If `H⟦-k⟧` has no nonzero maps to `Y`
for `a ≤ k ≤ b`, then no object of `⟨H⟩^[a,b]` has a nonzero map to `Y`.
No compactness hypothesis is needed.

Source statement: Let $Y\in \mathcal{T}$. If $\operatorname{Hom}(H[-k],Y)=0$ for all $a\leq k\leq
b$, then $\operatorname{Hom}(X,Y)=0$ for all $X\in \overline{\langle H\rangle}^{[a,b]}$. If $H$ is
compact, then $\{Y\in \mathcal{T} : \operatorname{Hom}(H,Y)=0\}$ is closed under small coproducts,
extensions, and direct summands. -/
theorem lem_closures4_first_claim {H X Y : C} {a b : ℤ}
    (h : ∀ k : ℤ, a ≤ k → k ≤ b → ∀ f : H⟦-k⟧ ⟶ Y, f = 0)
    (hX : envelope H a b X) : ∀ f : X ⟶ Y, f = 0 := by
  sorry

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.1(4)** (`lem:closures4`), compactness part, combined. If `H` is compact (in the
coproduct-preserving sense above), then `{Y | Hom(H,Y) = 0}` is closed under
small coproducts, extensions and direct summands.

Source statement: Let $Y\in \mathcal{T}$. If $\operatorname{Hom}(H[-k],Y)=0$ for all $a\leq k\leq
b$, then $\operatorname{Hom}(X,Y)=0$ for all $X\in \overline{\langle H\rangle}^{[a,b]}$. If $H$ is
compact, then $\{Y\in \mathcal{T} : \operatorname{Hom}(H,Y)=0\}$ is closed under small coproducts,
extensions, and direct summands. -/
theorem lem_closures4_second_claim (H : C) [IsCompactAb H] :
    (∀ J : Type v, (homZeroRight H).IsClosedUnderColimitsOfShape (Discrete J)) ∧
      (homZeroRight H).IsTriangulatedClosed₂ ∧
      (homZeroRight H).IsStableUnderRetracts := by
  sorry

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe w vZ uZ vD uD
variable {C : Type uD} [Category.{vD} C]
variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.1(5)** (`lem:closures5`) for the official `Coprod`: every direct summand of an
object of `Coprod(H[a,b])` belongs to `Coprod(H[a,b+1])`.  The swindle is
indexed by `ULift ℕ : Type v`, so it uses exactly the small coproducts in the
definition of `Coprod`.

Source statement: $\operatorname{smd}(\operatorname{Coprod}(H[a,b])) \subseteq
\operatorname{Coprod}(H[a,b+1])$. -/
theorem lem_closures5 [HasCoproducts.{vD} C] (H : C) (a b : ℤ) :
    envelope H a b ≤ Coprod (shiftInterval H a (b + 1)) := by
  sorry

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C]
variable {X Y Z C_f C_g C_gf : C}
variable (f : X ⟶ Y) (g : Y ⟶ Z)
variable (u : Y ⟶ C_f) (v : C_f ⟶ X⟦(1 : ℤ)⟧)
variable (p_g : Z ⟶ C_g) (w : C_g ⟶ Y⟦(1 : ℤ)⟧)
variable (p_gf : Z ⟶ C_gf) (x : C_gf ⟶ X⟦(1 : ℤ)⟧)
variable (hf : Triangle.mk f u v ∈ distTriang C)
variable (hg : Triangle.mk g p_g w ∈ distTriang C)
variable (hgf : Triangle.mk (f ≫ g) p_gf x ∈ distTriang C)

include hf hg hgf in
/-- **Remark 3.2(1)** (`rmk:octahedraloc`).  For composable `f : X ⟶ Y` and `g : Y ⟶ Z` and
chosen cone triangles for `f`, `g`, and `f ≫ g`, there is a distinguished triangle
`C_f ⟶ C_gf ⟶ C_g ⟶ C_f⟦1⟧` whose second map `h` satisfies `p_gf ≫ h = p_g`; its third map is
the composite `C_g ⟶ Y⟦1⟧ ⟶ C_f⟦1⟧`.

Source statement: Choose distinguished triangles $X\xrightarrow{f} Y\to C_f\to X[1]$,
$Y\xrightarrow{g} Z\xrightarrow{p_g} C_g\to Y[1]$ and $X\xrightarrow{gf}
Z\xrightarrow{p_{gf}} C_{gf}\to X[1]$. There is a distinguished triangle $C_f\to
C_{gf}\xrightarrow{h} C_g\to C_f[1]$ with $h\circ p_{gf} = p_g$. -/
theorem rmk_octahedraloc :
    ∃ (m : C_f ⟶ C_gf) (h : C_gf ⟶ C_g),
      Triangle.mk m h (w ≫ u⟦(1 : ℤ)⟧') ∈ distTriang C ∧ p_gf ≫ h = p_g := by
  sorry

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C]
variable {X Y Z F_f F_g F_gf : C}
variable (f : X ⟶ Y) (g : Y ⟶ Z)
variable (a : F_f ⟶ X) (b : Y ⟶ F_f⟦(1 : ℤ)⟧)
variable (c : F_g ⟶ Y) (d : Z ⟶ F_g⟦(1 : ℤ)⟧)
variable (e : F_gf ⟶ X) (k : Z ⟶ F_gf⟦(1 : ℤ)⟧)
variable (hf : Triangle.mk a f b ∈ distTriang C)
variable (hg : Triangle.mk c g d ∈ distTriang C)
variable (hgf : Triangle.mk e (f ≫ g) k ∈ distTriang C)

include f g a b c d e k hf hg hgf in
/-- **Remark 3.2(2)** (`rmk:octahedralof`), existential form.  For composable `f : X ⟶ Y` and
`g : Y ⟶ Z` and chosen cocone triangles for `f`, `g`, and `f ≫ g`, there is a
distinguished triangle `F_f ⟶ F_gf ⟶ F_g ⟶ F_f⟦1⟧`.

Source statement: Choose distinguished triangles $F_f\to X\xrightarrow{f} Y\to F_f[1]$, $F_g\to
Y\xrightarrow{g} Z\to F_g[1]$ and $F_{gf}\to X\xrightarrow{gf} Z\to F_{gf}[1]$. There is a
distinguished triangle $F_f\to F_{gf}\to F_g\to F_f[1]$. Indeed, take the distinguished triangle
$C_f\to C_{gf}\xrightarrow{h} C_g\to C_f[1]$ and shift by $[-1]$. Here we use that $F_? \cong
C_?[-1]$. -/
theorem rmk_octahedralof :
    ∃ (p : F_f ⟶ F_gf) (q : F_gf ⟶ F_g),
      Triangle.mk p q (c ≫ b) ∈ distTriang C := by
  sorry

end

section

open RelativeWeakApprox RelativeWeakApprox.PaperM2
open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.4** (`lem:iterate`), iterated weak approximation.  For weak approximation data
`W`, every `F` in its degree-zero aisle and every integer `m ≥ 1` admit a
distinguished triangle with the stated envelope and aisle bounds.

The additional `[IsTriangulated C]` assumption (compared with the bare
`PaperWeakApproximationData` structure) is the paper's octahedron axiom.

Source statement: Let $(H,\mathcal{T}^{\leq 0},A)$ be weak approximation data for $\mathcal{T}$. For
every $F\in \mathcal{T}^{\leq 0}$ and every $m\geq 1$, there exists a distinguished triangle
\begin{displaymath} E_m\to F\to D_m\to E_m[1] \end{displaymath} with $E_m\in \overline{\langle
H\rangle}^{[1-m-A,A]} \cap \mathcal{T}^{\leq 0}$ and $D_m\in \mathcal{T}^{\leq -m}$. -/
theorem lem_iterate (W : PaperWeakApproximationData C)
    [IsTriangulated C]
    {F : C} (hF : W.t.le 0 F) {m : ℤ} (hm : 1 ≤ m) :
    ∃ (E D : C) (a : E ⟶ F) (f : F ⟶ D) (b : D ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk a f b ∈ distTriang C ∧
      envelope W.G (1 - m - W.A) W.A E ∧ W.t.le 0 E ∧ W.t.le (-m) D := by
  sorry

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open scoped ZeroObject
universe vD uD vZ uZ vU uU
variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
variable {DZ : Type uZ} [Category.{vZ} DZ] [Preadditive DZ] [HasZeroObject DZ]
  [HasShift DZ ℤ] [∀ (n : ℤ), (shiftFunctor DZ n).Additive] [Pretriangulated DZ]
variable {DU : Type uU} [Category.{vU} DU] [Preadditive DU] [HasZeroObject DU]
  [HasShift DU ℤ] [∀ (n : ℤ), (shiftFunctor DU n).Additive] [Pretriangulated DU]

/-- **Lemma 4.2** (`lem:glued`), shifted description of the glued aisle.  If `tD` is the
glued `t`-structure, in the sense that its degree-zero aisle is the one from
Setup 4.1, then for every integer `n` its degree-`n` aisle is detected by
`i^*` and `j^*` in degree `n`.

The existence of `tD` is assumed; only its degree-zero gluing identity is
needed.

Source statement: Assume \Cref{setup:recollement}. Consider $t$-structures $(\mathcal{D}_Z^{\leq
0},\mathcal{D}_Z^{\geq 0})$ and $(\mathcal{D}_U^{\leq 0},\mathcal{D}_U^{\geq 0})$ respectively on
$\mathcal{D}_Z$ and $\mathcal{D}_U$. Denote by $(\mathcal{D}^{\leq 0},\mathcal{D}^{\geq 0})$ the
glued $t$-structure. For every $n\in \mathbb{Z}$, \begin{displaymath} \mathcal{D}^{\leq n} = \{E\in
\mathcal{D} :\ i^\ast E\in \mathcal{D}_Z^{\leq n}\ \textrm{and}\ j^\ast E\in \mathcal{D}_U^{\leq
n}\}. \end{displaymath} In particular, \begin{displaymath} i^\ast \mathcal{D}^{\leq n}\subseteq
\mathcal{D}_Z^{\leq n}, \qquad j^\ast \mathcal{D}^{\leq n}\subseteq \mathcal{D}_U^{\leq n}, \qquad
i_\ast \mathcal{D}_Z^{\leq n}\subseteq \mathcal{D}^{\leq n}, \qquad j_! \mathcal{D}_U^{\leq
n}\subseteq \mathcal{D}^{\leq n}. \end{displaymath} -/
theorem lem_glued_aisles (iStar : D ⥤ DZ) (jStar : D ⥤ DU)
    [iStar.CommShift ℤ] [jStar.CommShift ℤ]
    (tD : TStructure D) (tZ : TStructure DZ) (tU : TStructure DU)
    (hzero : tD.le 0 = gluedLe iStar jStar tZ tU 0) (n : ℤ) :
    tD.le n = gluedLe iStar jStar tZ tU n := by
  sorry

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open scoped ZeroObject
universe vD uD vZ uZ vU uU
variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
variable {DZ : Type uZ} [Category.{vZ} DZ] [Preadditive DZ] [HasZeroObject DZ]
  [HasShift DZ ℤ] [∀ (n : ℤ), (shiftFunctor DZ n).Additive] [Pretriangulated DZ]
variable {DU : Type uU} [Category.{vU} DU] [Preadditive DU] [HasZeroObject DU]
  [HasShift DU ℤ] [∀ (n : ℤ), (shiftFunctor DU n).Additive] [Pretriangulated DU]

/-- **Lemma 4.2** (`lem:glued`), first containment: `i^* D^{≤n} ⊆ D_Z^{≤n}`.

Source statement: Assume \Cref{setup:recollement}. Consider $t$-structures $(\mathcal{D}_Z^{\leq
0},\mathcal{D}_Z^{\geq 0})$ and $(\mathcal{D}_U^{\leq 0},\mathcal{D}_U^{\geq 0})$ respectively on
$\mathcal{D}_Z$ and $\mathcal{D}_U$. Denote by $(\mathcal{D}^{\leq 0},\mathcal{D}^{\geq 0})$ the
glued $t$-structure. For every $n\in \mathbb{Z}$, \begin{displaymath} \mathcal{D}^{\leq n} = \{E\in
\mathcal{D} :\ i^\ast E\in \mathcal{D}_Z^{\leq n}\ \textrm{and}\ j^\ast E\in \mathcal{D}_U^{\leq
n}\}. \end{displaymath} In particular, \begin{displaymath} i^\ast \mathcal{D}^{\leq n}\subseteq
\mathcal{D}_Z^{\leq n}, \qquad j^\ast \mathcal{D}^{\leq n}\subseteq \mathcal{D}_U^{\leq n}, \qquad
i_\ast \mathcal{D}_Z^{\leq n}\subseteq \mathcal{D}^{\leq n}, \qquad j_! \mathcal{D}_U^{\leq
n}\subseteq \mathcal{D}^{\leq n}. \end{displaymath} -/
theorem lem_glued_i_upper_star (iStar : D ⥤ DZ) (jStar : D ⥤ DU)
    [iStar.CommShift ℤ] [jStar.CommShift ℤ]
    (tD : TStructure D) (tZ : TStructure DZ) (tU : TStructure DU)
    (hzero : tD.le 0 = gluedLe iStar jStar tZ tU 0) (n : ℤ)
    {E : D} (hE : tD.le n E) : tZ.le n (iStar.obj E) := by
  sorry

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open scoped ZeroObject
universe vD uD vZ uZ vU uU
variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
variable {DZ : Type uZ} [Category.{vZ} DZ] [Preadditive DZ] [HasZeroObject DZ]
  [HasShift DZ ℤ] [∀ (n : ℤ), (shiftFunctor DZ n).Additive] [Pretriangulated DZ]
variable {DU : Type uU} [Category.{vU} DU] [Preadditive DU] [HasZeroObject DU]
  [HasShift DU ℤ] [∀ (n : ℤ), (shiftFunctor DU n).Additive] [Pretriangulated DU]

/-- **Lemma 4.2** (`lem:glued`), second containment: `j^* D^{≤n} ⊆ D_U^{≤n}`.

Source statement: Assume \Cref{setup:recollement}. Consider $t$-structures $(\mathcal{D}_Z^{\leq
0},\mathcal{D}_Z^{\geq 0})$ and $(\mathcal{D}_U^{\leq 0},\mathcal{D}_U^{\geq 0})$ respectively on
$\mathcal{D}_Z$ and $\mathcal{D}_U$. Denote by $(\mathcal{D}^{\leq 0},\mathcal{D}^{\geq 0})$ the
glued $t$-structure. For every $n\in \mathbb{Z}$, \begin{displaymath} \mathcal{D}^{\leq n} = \{E\in
\mathcal{D} :\ i^\ast E\in \mathcal{D}_Z^{\leq n}\ \textrm{and}\ j^\ast E\in \mathcal{D}_U^{\leq
n}\}. \end{displaymath} In particular, \begin{displaymath} i^\ast \mathcal{D}^{\leq n}\subseteq
\mathcal{D}_Z^{\leq n}, \qquad j^\ast \mathcal{D}^{\leq n}\subseteq \mathcal{D}_U^{\leq n}, \qquad
i_\ast \mathcal{D}_Z^{\leq n}\subseteq \mathcal{D}^{\leq n}, \qquad j_! \mathcal{D}_U^{\leq
n}\subseteq \mathcal{D}^{\leq n}. \end{displaymath} -/
theorem lem_glued_j_upper_star (iStar : D ⥤ DZ) (jStar : D ⥤ DU)
    [iStar.CommShift ℤ] [jStar.CommShift ℤ]
    (tD : TStructure D) (tZ : TStructure DZ) (tU : TStructure DU)
    (hzero : tD.le 0 = gluedLe iStar jStar tZ tU 0) (n : ℤ)
    {E : D} (hE : tD.le n E) : tU.le n (jStar.obj E) := by
  sorry

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open scoped ZeroObject
universe vD uD vZ uZ vU uU
variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
variable {DZ : Type uZ} [Category.{vZ} DZ] [Preadditive DZ] [HasZeroObject DZ]
  [HasShift DZ ℤ] [∀ (n : ℤ), (shiftFunctor DZ n).Additive] [Pretriangulated DZ]
variable {DU : Type uU} [Category.{vU} DU] [Preadditive DU] [HasZeroObject DU]
  [HasShift DU ℤ] [∀ (n : ℤ), (shiftFunctor DU n).Additive] [Pretriangulated DU]

/-- **Lemma 4.2** (`lem:glued`), third containment: `i_* D_Z^{≤n} ⊆ D^{≤n}`.
The counit of `i^* ⊣ i_*` is an isomorphism because `i_*` is fully faithful,
and `j^*i_*` vanishes.

Source statement: Assume \Cref{setup:recollement}. Consider $t$-structures $(\mathcal{D}_Z^{\leq
0},\mathcal{D}_Z^{\geq 0})$ and $(\mathcal{D}_U^{\leq 0},\mathcal{D}_U^{\geq 0})$ respectively on
$\mathcal{D}_Z$ and $\mathcal{D}_U$. Denote by $(\mathcal{D}^{\leq 0},\mathcal{D}^{\geq 0})$ the
glued $t$-structure. For every $n\in \mathbb{Z}$, \begin{displaymath} \mathcal{D}^{\leq n} = \{E\in
\mathcal{D} :\ i^\ast E\in \mathcal{D}_Z^{\leq n}\ \textrm{and}\ j^\ast E\in \mathcal{D}_U^{\leq
n}\}. \end{displaymath} In particular, \begin{displaymath} i^\ast \mathcal{D}^{\leq n}\subseteq
\mathcal{D}_Z^{\leq n}, \qquad j^\ast \mathcal{D}^{\leq n}\subseteq \mathcal{D}_U^{\leq n}, \qquad
i_\ast \mathcal{D}_Z^{\leq n}\subseteq \mathcal{D}^{\leq n}, \qquad j_! \mathcal{D}_U^{\leq
n}\subseteq \mathcal{D}^{\leq n}. \end{displaymath} -/
theorem lem_glued_i_lower_star (iStar : D ⥤ DZ) (iLower : DZ ⥤ D) (jStar : D ⥤ DU)
    [iStar.CommShift ℤ] [jStar.CommShift ℤ]
    (tD : TStructure D) (tZ : TStructure DZ) (tU : TStructure DU)
    (hzero : tD.le 0 = gluedLe iStar jStar tZ tU 0)
    (adj : iStar ⊣ iLower) [iLower.Full] [iLower.Faithful]
    (hvanish : iLower ⋙ jStar ≅ 0) (n : ℤ)
    {Y : DZ} (hY : tZ.le n Y) : tD.le n (iLower.obj Y) := by
  sorry

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open scoped ZeroObject
universe vD uD vZ uZ vU uU
variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
variable {DZ : Type uZ} [Category.{vZ} DZ] [Preadditive DZ] [HasZeroObject DZ]
  [HasShift DZ ℤ] [∀ (n : ℤ), (shiftFunctor DZ n).Additive] [Pretriangulated DZ]
variable {DU : Type uU} [Category.{vU} DU] [Preadditive DU] [HasZeroObject DU]
  [HasShift DU ℤ] [∀ (n : ℤ), (shiftFunctor DU n).Additive] [Pretriangulated DU]

/-- **Lemma 4.2** (`lem:glued`), fourth containment: `j_! D_U^{≤n} ⊆ D^{≤n}`.
The unit of `j_! ⊣ j^*` is an isomorphism because `j_!` is fully faithful,
and `i^*j_!` vanishes.

Source statement: Assume \Cref{setup:recollement}. Consider $t$-structures $(\mathcal{D}_Z^{\leq
0},\mathcal{D}_Z^{\geq 0})$ and $(\mathcal{D}_U^{\leq 0},\mathcal{D}_U^{\geq 0})$ respectively on
$\mathcal{D}_Z$ and $\mathcal{D}_U$. Denote by $(\mathcal{D}^{\leq 0},\mathcal{D}^{\geq 0})$ the
glued $t$-structure. For every $n\in \mathbb{Z}$, \begin{displaymath} \mathcal{D}^{\leq n} = \{E\in
\mathcal{D} :\ i^\ast E\in \mathcal{D}_Z^{\leq n}\ \textrm{and}\ j^\ast E\in \mathcal{D}_U^{\leq
n}\}. \end{displaymath} In particular, \begin{displaymath} i^\ast \mathcal{D}^{\leq n}\subseteq
\mathcal{D}_Z^{\leq n}, \qquad j^\ast \mathcal{D}^{\leq n}\subseteq \mathcal{D}_U^{\leq n}, \qquad
i_\ast \mathcal{D}_Z^{\leq n}\subseteq \mathcal{D}^{\leq n}, \qquad j_! \mathcal{D}_U^{\leq
n}\subseteq \mathcal{D}^{\leq n}. \end{displaymath} -/
theorem lem_glued_j_lower_shriek (iStar : D ⥤ DZ) (jShriek : DU ⥤ D) (jStar : D ⥤ DU)
    [iStar.CommShift ℤ] [jStar.CommShift ℤ]
    (tD : TStructure D) (tZ : TStructure DZ) (tU : TStructure DU)
    (hzero : tD.le 0 = gluedLe iStar jStar tZ tU 0)
    (adj : jShriek ⊣ jStar) [jShriek.Full] [jShriek.Faithful]
    (hvanish : jShriek ⋙ iStar ≅ 0) (n : ℤ)
    {Y : DU} (hY : tU.le n Y) : tD.le n (jShriek.obj Y) := by
  sorry

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open scoped ZeroObject
universe w v u u' u''
universe uZ uD uU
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
variable (R : Recollement DZ D DU)

/-- **Lemma 4.3(2)** (`lem:normalize2`).  Let `D_Z → D → D_U` be a recollement, `G'` a compact
generator of `D`, `G_U` a compact object of `D_U` and `m` an integer.  Then
`G = G'[m] ⊕ j_!G_U` is a compact generator of `D`, and `i^*G` is a compact generator of `D_Z`.

Source statement: $G := G^\prime[m]\oplus j_! G_U$ is a compact generator of $\mathcal{D}$,
and $i^\ast G$ is a compact generator of $\mathcal{D}_Z$. -/
theorem lem_normalize2 (G' : D) (GU : DU) (m : ℤ) (hG'c : IsCompactAb G')
    (hG'g : IsPaperGenerator G') (hGUc : IsCompactAb GU) :
    (IsCompactAb (G'⟦m⟧ ⊞ R.jShriek.obj GU) ∧ IsPaperGenerator (G'⟦m⟧ ⊞ R.jShriek.obj GU)) ∧
      (IsCompactAb (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU)) ∧
        IsPaperGenerator (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU))) := by
  sorry

/-- **Lemma 4.3(3)** (`lem:normalize3`).  The aisle compactly generated by the normalized `G` is
exactly the glued aisle.  All three compactly generated aisles are rendered by
`Coprod (shiftTail _ 0)`, as in Lemma 3.5 (`lem_hom_vanishing`; no retract closure is
added).  No preferred-equivalence-class assertion is needed in this statement;
the three categories use the common hom universe `v`.

Source statement: the $t$-structure on $\mathcal{D}$ compactly generated by $G$ is the gluing of the
$t$-structure on $\mathcal{D}_Z$ compactly generated by $i^\ast G$ with $(\mathcal{D}_U^{\leq
0},\mathcal{D}_U^{\geq 0})$ -/
theorem lem_normalize3 (tD : TStructure D) (tZ : TStructure DZ)
    (tU : TStructure DU)
    (G' : D) (GU : DU) (m : ℤ)
    (hjG' : tU.le m (R.jStar.obj G'))
    (hgenD : tD.le 0 = Coprod (shiftTail (G'⟦m⟧ ⊞ R.jShriek.obj GU) 0))
    (hgenZ : tZ.le 0 = Coprod
      (shiftTail (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU)) 0))
    (hgenU : tU.le 0 = Coprod (shiftTail GU 0)) :
    tD.le 0 = gluedLe R.iStar R.jStar tZ tU 0 := by
  sorry

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe w vZ uZ vD uD
variable {DZ : Type uZ} {D : Type uD} [Category.{vZ} DZ] [Category.{vD} D]
  [HasZeroObject DZ] [HasZeroObject D] [HasShift DZ ℤ] [HasShift D ℤ]
  [Preadditive DZ] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [IsTriangulated DZ] [IsTriangulated D]
  (iStar : D ⥤ DZ) [iStar.CommShift ℤ] [iStar.IsTriangulated]
  (P K : ObjectProperty D) [P.IsClosedUnderIsomorphisms]
  [K.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂]
  [K.IsTriangulatedClosed₂]
  [HasCoproducts.{vZ} DZ] [HasCoproducts.{vZ} D]
  [∀ (J : Type vZ), PreservesColimitsOfShape (Discrete J) iStar]
  [∀ (J : Type vZ), P.IsClosedUnderColimitsOfShape (Discrete J)]

/-- **Proposition 4.8** (`prop:closure`).  The class of objects admitting `P`-lifts is strictly
full, closed under small coproducts and extensions, contains the shifts handled
by Lemma 4.6, and satisfies the two displayed inclusions.  The target aisle is
represented by `K` together with `hPK` and `hKshift`; small coproducts are
indexed by `Type vZ`, the hom universe of `DZ`.

Source statement: Assume \Cref{setup:standing}. The subcategory $\mathcal{C}$ is strictly full,
closed under small coproducts and extensions, and contains $(i^\ast G)[n]$ for $-A-1\leq n\leq A$.
Consequently, \begin{displaymath} \overline{\langle i^\ast G\rangle}^{[-A,A]}\subseteq
\operatorname{Coprod}((i^\ast G)[-A,A+1])\subseteq \mathcal{C}. \end{displaymath} -/
theorem prop_closure (G : D) (A : ℤ)
    (hPK : P ≤ K) (hKshift : ∀ {X : D}, K X → K (X⟦(1 : ℤ)⟧))
    (hlemma46 : ∀ n : ℤ, -A - 1 ≤ n → n ≤ A →
      liftableClass iStar P K ((iStar.obj G)⟦n⟧)) :
    (liftableClass iStar P K).IsClosedUnderIsomorphisms ∧
    (∀ J : Type vZ, (liftableClass iStar P K).IsClosedUnderColimitsOfShape (Discrete J)) ∧
    (liftableClass iStar P K).IsTriangulatedClosed₂ ∧
    (∀ n : ℤ, -A - 1 ≤ n → n ≤ A → liftableClass iStar P K ((iStar.obj G)⟦n⟧)) ∧
    envelope (iStar.obj G) (-A) A ≤ Coprod (shiftInterval (iStar.obj G) (-A) (A + 1)) ∧
    Coprod (shiftInterval (iStar.obj G) (-A) (A + 1)) ≤ liftableClass iStar P K := by
  sorry

end

section

open RelativeWeakApprox RelativeWeakApprox.PaperM2
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v uZ uD uU
variable {DZ : Type uZ} {D : Type uD} {DU : Type uU}
  [Category.{v} DZ] [Category.{v} D] [Category.{v} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [IsTriangulated DZ] [IsTriangulated D] [IsTriangulated DU]

/-- **Remark 4.9** (unlabelled).  Under Setup 4.4, with `G = G'[m] ⊕ j_!G_U`, `K = A+1`,
`B = 3A` and `P = ⟨G⟩^[-B,B] ∩ D^{≤K}`, every morphism `f' : E' ⟶ i^*Y` with
`E' ∈ ⟨i^*G⟩^[-A,A]` and `Y ∈ D^{≤K}` admits a `P`-lift, with no approximability of `D` assumed.

Source statement: \Cref{prop:closure} replaces the induction on the number of cones in
\cite[Lemmas 5.4 and 5.5]{Burke/Neeman/Pauwels:2023}, which requires approximability. -/
theorem remark_4_9 (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} DZ] [HasCoproducts.{v} D] [HasCoproducts.{v} DU]
    {E' : DZ} (hE' : envelope (S.R.iStar.obj (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU)) (-S.A) S.A E')
    {Y : D} (hY : S.tD.le (S.A + 1) Y) (f' : E' ⟶ S.R.iStar.obj Y) :
    Nonempty (PLift S.R.iStar
      (envelope (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) (-(3 * S.A)) (3 * S.A) ⊓ S.tD.le (S.A + 1))
      f') := by
  sorry

/-- **Remark 5.1** (unlabelled), the stage on `D_Z` of the proof of Theorem 1.1.  Under Setup 4.4,
every `F ∈ D^{≤0}` admits a distinguished triangle `E ⟶ F ⟶ N ⟶ E⟦1⟧` with
`E ∈ ⟨G⟩^[-B,B] ∩ D^{≤K}` and `i^*N ∈ D_Z^{≤-1}`, the approximation of `i^*F` being lifted by
Proposition 4.8.

Source statement: (On $\mathcal{D}_Z$) In \cite{Burke/Neeman/Pauwels:2023}, the approximation
$E^\prime \to i^\ast X$ has $E^\prime \in \overline{\langle i^\ast G\rangle}^{[-A,A]}_A$ (see loc.\
cit.\ for notation). By \cite[Lemma 5.5]{Burke/Neeman/Pauwels:2023}, it can be lifted. In fact,
loc.\ cit.\ proceeds by induction on the number of cones, which requires approximability. Here
$E^\prime$ is only known to lie in $\overline{\langle i^\ast G\rangle}^{[-A,A]}$. Instead, it is
lifted by \Cref{prop:closure}. -/
theorem remark_5_1_on_D_Z (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} DZ] [HasCoproducts.{v} D] [HasCoproducts.{v} DU]
    {F : D} (hF : S.tD.le 0 F) :
    ∃ (E N : D) (q : E ⟶ F) (r : F ⟶ N) (s : N ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk q r s ∈ distTriang D ∧
      envelope (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) (-(3 * S.A)) (3 * S.A) E ∧
      S.tD.le (S.A + 1) E ∧ S.tZ.le (-1) (S.R.iStar.obj N) := by
  sorry

/-- **Remark 5.1** (unlabelled), the stage on `D_U` of the proof of Theorem 1.1.  For weak
approximation data `(H, T^{≤0}, A)` and `M ∈ T^{≤A+1}`, there is a distinguished triangle
`V ⟶ M ⟶ R ⟶ V⟦1⟧` with `V ∈ ⟨H⟩^[-A,2A+1]` and `R ∈ T^{≤-1}`, by Lemma 3.4.

Source statement: (On $\mathcal{D}_U$) [...] Here \Cref{lem:iterate} is in place of the estimate
for approximable categories used in loc.\ cit.  The step: Apply \Cref{lem:iterate} [...] to the
object $(j^\ast N)[K]$, with $K+1$ in place of $m$. [...] $V\in \overline{\langle
G_U\rangle}^{[-A,2A+1]}$. Moreover, $R\in \mathcal{D}_U^{\leq -1}$. -/
theorem remark_5_1_on_D_U (W : PaperWeakApproximationData DU) {M : DU}
    (hM : W.t.le (W.A + 1) M) :
    ∃ (V R : DU) (c : V ⟶ M) (r : M ⟶ R) (d : R ⟶ V⟦(1 : ℤ)⟧),
      Triangle.mk c r d ∈ distTriang DU ∧ envelope W.G (-W.A) (2 * W.A + 1) V ∧
        W.t.le (-1) R := by
  sorry

/-- **Remark 5.1** (unlabelled), the octahedra of the last paragraph of the proof of Theorem 1.1.
Under Setup 4.4, given the triangle `E₁ ⟶ F ⟶ N ⟶ E₁⟦1⟧` of the stage on `D_Z` and the triangle
`V ⟶ j^*N ⟶ R ⟶ V⟦1⟧` of the stage on `D_U` (with `V ∈ ⟨G_U⟩^[-B,B]`, implied by the printed
`[-A,2A+1]` as `2A+1 ≤ 3A`), completing `ψ = ε_N ∘ j_!(c)` to `j_!V ⟶ N ⟶ D'' ⟶ j_!V⟦1⟧` gives
`D'' ∈ D^{≤-1}` and a distinguished triangle `E ⟶ F ⟶ D'' ⟶ E⟦1⟧` (second map `ρ ∘ r`) with
`E ∈ ⟨G⟩^[-B,B]`.

Source statement: (On $\mathcal{D}_U$) The octahedra are those in the last paragraph of the proof
of \cite[Theorem 5.1]{Burke/Neeman/Pauwels:2023}.  The last paragraph: Complete to a
distinguished triangle $j_! V\xrightarrow{\psi} N \xrightarrow{\rho} D^{\prime\prime}\to j_!
V[1]$. [...] Complete to a distinguished triangle $E\to X\xrightarrow{\rho\circ r}
D^{\prime\prime}\to E[1]$. [...] Thus, $E\to X\to D^{\prime\prime}\to E[1]$ is a distinguished
triangle with $E\in \overline{\langle G\rangle}^{[-3A,3A]}$ and $D^{\prime\prime}\in
\mathcal{D}^{\leq -1}$. -/
theorem remark_5_1_octahedra (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} D] [HasCoproducts.{v} DU]
    {E₁ F N : D} (q : E₁ ⟶ F) (r : F ⟶ N) (s : N ⟶ E₁⟦(1 : ℤ)⟧)
    (hT : Triangle.mk q r s ∈ distTriang D)
    (hE₁ : envelope (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) (-(3 * S.A)) (3 * S.A) E₁)
    (hiN : S.tZ.le (-1) (S.R.iStar.obj N))
    {V R : DU} (c : V ⟶ S.R.jStar.obj N) (c' : S.R.jStar.obj N ⟶ R) (d : R ⟶ V⟦(1 : ℤ)⟧)
    (hVR : Triangle.mk c c' d ∈ distTriang DU) (hV : envelope S.GU (-(3 * S.A)) (3 * S.A) V)
    (hR : S.tU.le (-1) R) :
    ∃ (D'' E : D) (ρ : N ⟶ D'') (δ : D'' ⟶ (S.R.jShriek.obj V)⟦(1 : ℤ)⟧) (f : E ⟶ F)
      (h : D'' ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk ((S.R.jShriekAdj.homEquiv V N).symm c) ρ δ ∈ distTriang D ∧
      Triangle.mk f (r ≫ ρ) h ∈ distTriang D ∧
      envelope (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) (-(3 * S.A)) (3 * S.A) E ∧
      S.tD.le (-1) D'' := by
  sorry

end

end LP26
