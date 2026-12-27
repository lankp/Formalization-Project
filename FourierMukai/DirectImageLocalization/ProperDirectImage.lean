/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.DerivedCategory.Defs
public import FourierMukai.Tags.Attribute
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleProjectionFormulaIso
import FourierMukai.AlgebraicSpace.Coherent.Permanence
import FourierMukai.BaseChange.BoundedCoherent.TrivialFibre
import FourierMukai.BaseChange.Properness.PreservesPerfect
import FourierMukai.Duality.RepresentedCoherent
import FourierMukai.IntegralTransform.Kernels.Basic
import FourierMukai.Invariance.BoundedBelow
import FourierMukai.Openness.ProperPushforward
import FourierMukai.Perfectness.AffineThickSubcategory
import FourierMukai.WeakApproximability.AlgebraicSpace.Recollement
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedSerreInducedTStructure
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedSupportTriangulated
import StacksFrontier.AlgebraicGeometry.Spaces.DualityRightAdjointBoundedBelow

/-!
# Direct and inverse images along a proper morphism

Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces.  The derived direct image
`Rf_*` has bounded cohomological dimension on complexes with quasi-coherent cohomology and preserves
`D^-_coh` and `D^b_coh`, the derived inverse image `Lf^*` preserves `D^-_coh`, both are compatible
with supports, and the projection formula holds.  The truncations of a complex with coherent
cohomology have coherent cohomology and no larger support.

## Main results

* `FourierMukai.DirectImageLocalization.exists_isLE_push`: the bound on `Rf_*`.
* `FourierMukai.DirectImageLocalization.dminusCoh_push`,
  `FourierMukai.DirectImageLocalization.dbCoh_push`,
  `FourierMukai.DirectImageLocalization.supp_push_subset`,
  `FourierMukai.DirectImageLocalization.dbCohSupported_push`: `Rf_*` on coherent complexes and
  their supports.
* `FourierMukai.DirectImageLocalization.dminusCoh_pull`,
  `FourierMukai.DirectImageLocalization.supp_pull_subset`: the same for `Lf^*`.
* `FourierMukai.DirectImageLocalization.isIso_projectionFormulaMap`: the projection formula.
* `FourierMukai.DirectImageLocalization.dminusCoh_truncLT`,
  `FourierMukai.DirectImageLocalization.dbCoh_truncGE_of_dminusCoh`,
  `FourierMukai.DirectImageLocalization.dbCohSupported_truncLT`,
  `FourierMukai.DirectImageLocalization.dbCohSupported_truncGE`: truncations.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 2.9.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08FA, 08GK, 08H4, 08IK, 08IN.

## Tags

proper morphism, derived direct image, projection formula, support, truncation
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space DerivedCategory

universe u

namespace FourierMukai.DirectImageLocalization

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-! ### Truncations -/

section Truncation

/-- The class `coh X` is AxiomMath's class of coherent modules. -/
theorem coh_eq_isCoherent (X : AlgebraicSpaces B S hS) :
    coh X = isCoherent.{u, u} B S hS X.1 X.2 := by
  ext M
  exact Duality.coh_iff_isCoherent X M

/-- The coherent modules on an algebraic space are a weak Serre class. -/
theorem isWeakSerre_coh (X : AlgebraicSpaces B S hS) : WeakSerre.IsWeakSerre (coh X) := by
  rw [coh_eq_isCoherent]
  exact isWeakSerre_isCoherent B S hS X.1 X.2

/-- `D^-_coh(X)` is a triangulated subcategory of `D(X)`. -/
instance isTriangulated_dminusCoh (X : AlgebraicSpaces B S hS) : (DminusCoh X).IsTriangulated :=
  DerivedCategoryB.derivedCategoryBMinus_isTriangulated (coh X) (isWeakSerre_coh X)

/-- `D^-_coh(X)` is closed under isomorphisms in `D(X)`. -/
instance isClosedUnderIsomorphisms_dminusCoh (X : AlgebraicSpaces B S hS) :
    (DminusCoh X).IsClosedUnderIsomorphisms :=
  DerivedCategoryB.derivedCategoryBMinus_isClosedUnderIsomorphisms (coh X) (isWeakSerre_coh X)

variable {E : D B S hS X} (n : ℤ)

/-- The truncation `τ^{<n}E` of an object of `D^-_coh(X)` lies in `D^-_coh(X)`. -/
theorem dminusCoh_truncLT (hE : DminusCoh X E) : DminusCoh X ((TStructure.t.truncLT n).obj E) :=
  ⟨⟨n - 1, fun i hi ↦ isZero_of_isLE ((TStructure.t.truncLT n).obj E) (n - 1) i hi⟩,
    DerivedCategoryB.derivedCategoryB_truncLT_obj _ (isWeakSerre_coh X) n E hE.2⟩

/-- The truncation `τ^{≥n}E` of an object of `D^-_coh(X)` lies in `D^-_coh(X)`. -/
theorem dminusCoh_truncGE (hE : DminusCoh X E) : DminusCoh X ((TStructure.t.truncGE n).obj E) := by
  refine ⟨?_, DerivedCategoryB.derivedCategoryB_truncGE_obj _ (isWeakSerre_coh X) n E hE.2⟩
  obtain ⟨b, hb⟩ := hE.1
  refine ⟨b, fun i hi ↦ ?_⟩
  by_cases hin : n ≤ i
  · exact (hb i hi).of_iso ((truncGECompHomologyFunctorIso n i hin).app E).symm
  · exact isZero_of_isGE ((TStructure.t.truncGE n).obj E) n i (by lia)

/-- The truncation `τ^{≥n}E` of an object of `D^-_coh(X)` lies in `D^b_coh(X)`, for `X`
Noetherian. -/
theorem dbCoh_truncGE_of_dminusCoh (hX : IsNoetherianSpace X) (hE : DminusCoh X E) :
    DbCoh X ((TStructure.t.truncGE n).obj E) :=
  (Invariance.dbCoh_iff_dminusCoh_and_isGE hX _).2 ⟨dminusCoh_truncGE n hE, n, inferInstance⟩

/-- The truncation `τ^{≥n}E` of an object of `D^b_coh(X)` lies in `D^b_coh(X)`, for `X`
Noetherian. -/
theorem dbCoh_truncGE (hX : IsNoetherianSpace X) (hE : DbCoh X E) :
    DbCoh X ((TStructure.t.truncGE n).obj E) :=
  dbCoh_truncGE_of_dminusCoh n hX (dminusCoh_of_dbCoh hX hE)

/-- The truncation `τ^{<n}E` of an object of `D^b_coh(X)` lies in `D^b_coh(X)`, for `X`
Noetherian. -/
theorem dbCoh_truncLT (hX : IsNoetherianSpace X) (hE : DbCoh X E) :
    DbCoh X ((TStructure.t.truncLT n).obj E) := by
  refine (Invariance.dbCoh_iff_dminusCoh_and_isGE hX _).2
    ⟨dminusCoh_truncLT n (dminusCoh_of_dbCoh hX hE), ?_⟩
  exact (DerivedCategoryB.isBoundedBelow_iff_exists_isGE _).1
    (DerivedCategoryB.isBounded_truncLT_obj n E hE.1.1).1

/-- The support of the truncation `τ^{<n}E` lies in the support of `E`. -/
theorem supp_truncLT_subset (E : D B S hS X) :
    supp X ((TStructure.t.truncLT n).obj E) ⊆ supp X E := by
  have := supportedModules_isSerreClass B S hS X (supp X E)
  exact (cohomologySupportedOn_iff_supp_subset X _ _).1
    (DerivedCategoryB.derivedCategoryB_truncLT_obj (supportedModules B S hS X (supp X E))
      (WeakSerre.isWeakSerre_of_isWeakSerreClass _) n E
      ((cohomologySupportedOn_iff_supp_subset X _ _).2 subset_rfl))

/-- The support of the truncation `τ^{≥n}E` lies in the support of `E`. -/
theorem supp_truncGE_subset (E : D B S hS X) :
    supp X ((TStructure.t.truncGE n).obj E) ⊆ supp X E := by
  have := supportedModules_isSerreClass B S hS X (supp X E)
  exact (cohomologySupportedOn_iff_supp_subset X _ _).1
    (DerivedCategoryB.derivedCategoryB_truncGE_obj (supportedModules B S hS X (supp X E))
      (WeakSerre.isWeakSerre_of_isWeakSerreClass _) n E
      ((cohomologySupportedOn_iff_supp_subset X _ _).2 subset_rfl))

/-- The truncation `τ^{<n}E` of an object of `D^b_{coh,T}(X)` lies in `D^b_{coh,T}(X)`, for `X`
Noetherian. -/
theorem dbCohSupported_truncLT (hX : IsNoetherianSpace X) {T : Set (Pts X)}
    (hE : DbCohSupported X T E) : DbCohSupported X T ((TStructure.t.truncLT n).obj E) :=
  ⟨dbCoh_truncLT n hX hE.1, (supp_truncLT_subset n E).trans hE.2⟩

/-- The truncation `τ^{≥n}E` of an object of `D^b_{coh,T}(X)` lies in `D^b_{coh,T}(X)`, for `X`
Noetherian. -/
theorem dbCohSupported_truncGE (hX : IsNoetherianSpace X) {T : Set (Pts X)}
    (hE : DbCohSupported X T E) : DbCohSupported X T ((TStructure.t.truncGE n).obj E) :=
  ⟨dbCoh_truncGE n hX hE.1, (supp_truncGE_subset n E).trans hE.2⟩

end Truncation

/-! ### The derived direct image -/

/-- **Lemma 2.9 (1)** (`lem:basic-r`): for a proper morphism `f : Y ⟶ X` to a Noetherian algebraic
space there is `r ≥ 0` such that `Rf_*` maps the objects of `D_qc(Y)` in degrees `≤ m` to objects of
`D_qc(X)` in degrees `≤ m + r`, for every `m`.  This is Stacks 08FA, AxiomMath's
`AlgebraicGeometry.Space.exists_isLE_derivedModulePushforward_obj`.

Source statement: There exists an integer $r \geq 0$ such that $\mathbf{R}f_\ast$ maps
$D^{\leq 0}_{\operatorname{qc}}(Y)$ into $D^{\leq r}_{\operatorname{qc}}(X)$.

The printed statement is the case `m = 0`; the others follow by shifting. -/
@[paper Lan26m "lem:basic-r"]
theorem exists_isLE_push (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f) :
    ∃ r : ℕ, ∀ E : D B S hS Y, Dqc Y E → ∀ m : ℤ, E.IsLE m →
      Dqc X ((push f).obj E) ∧ ((push f).obj E).IsLE (m + r) := by
  have hqc := isQuasiCompact_of_isProper hf
  have hqs := isQuasiSeparated_of_isProper hf
  obtain ⟨N, hN⟩ := exists_isLE_derivedModulePushforward_obj f hqc hqs hX.1
  refine ⟨N.toNat, fun E hE m hm ↦
    ⟨qcohDerived_derivedModulePushforward_obj B S hS f hqc hqs E hE, ?_⟩⟩
  have : ((push f).obj E).IsLE (m + N) := hN E hE m hm
  exact TStructure.t.isLE_of_le ((push f).obj E) (m + N) (m + N.toNat) (by lia)

/-- **Lemma 2.9 (2)** (`lem:basic-coh`), second claim: for a proper morphism `f : Y ⟶ X` to a
Noetherian algebraic space, `Rf_*` maps `D^b_coh(Y)` into `D^b_coh(X)` (Stacks 08GK).

Source statement: The functor $\mathbf{R}f_\ast$ maps [...] $D^b_{\operatorname{coh}}(Y)$ into
$D^b_{\operatorname{coh}}(X)$. -/
@[paper Lan26m "lem:basic-coh" "(bounded)"]
theorem dbCoh_push (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f) :
    DbCoh Y ≤ (DbCoh X).inverseImage (push f) :=
  fun _ hE ↦ BaseChange.dbCoh_push_of_isProper f hX hf hE

/-- **Lemma 2.9 (2)** (`lem:basic-coh`), first claim: for a proper morphism `f : Y ⟶ X` to a
Noetherian algebraic space, `Rf_*` maps `D^-_coh(Y)` into `D^-_coh(X)`.  With `r` as in
`exists_isLE_push`, the cohomology sheaf `H^i(Rf_*E)` is that of `Rf_*τ^{≥ i - r}E`, which lies in
`D^b_coh(X)`.

Source statement: The functor $\mathbf{R}f_\ast$ maps $D^-_{\operatorname{coh}}(Y)$ into
$D^-_{\operatorname{coh}}(X)$. -/
@[paper Lan26m "lem:basic-coh" "(bounded above)"]
theorem dminusCoh_push (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f) :
    DminusCoh Y ≤ (DminusCoh X).inverseImage (push f) := by
  intro E hE
  have hY := BaseChange.isNoetherianSpace_of_isProperHom f hX hf
  have := (isWeakSerre_coh X).isClosedUnderIsomorphisms
  obtain ⟨r, hr⟩ := exists_isLE_push f hX hf
  obtain ⟨b, hb⟩ := hE.1
  have hEb := (hr E (BaseChange.dqc_of_dminusCoh hE) b ((isLE_iff _ _).2 hb)).2
  refine ⟨⟨b + r, fun i hi ↦ isZero_of_isLE _ (b + r) i hi⟩, fun i ↦ ?_⟩
  have hT := (push f).map_distinguished _ (TStructure.t.triangleLTGE_distinguished (i - r) E)
  have h₁ := (hr _ (BaseChange.dqc_of_dminusCoh (dminusCoh_truncLT (i - r) hE)) (i - r - 1)
    (inferInstanceAs (((TStructure.t.truncLT (i - r)).obj E).IsLE (i - r - 1)))).2
  have hz (j : ℤ) (hj : i ≤ j) :=
    isZero_of_isLE ((push f).obj ((TStructure.t.truncLT (i - r)).obj E)) (i - r - 1 + r) j (by lia)
  have := Stacks.TruncationLevel.isIso_homologyMap_mor₂ _ hT i (hz i le_rfl) (hz _ (by lia))
  have h₂ := dbCoh_push f hX hf _ (dbCoh_truncGE_of_dminusCoh (i - r) hY hE)
  exact (coh X).prop_of_iso (asIso ((homologyFunctor _ i).map
    (((push f).mapTriangle.obj ((TStructure.t.triangleLTGE (i - r)).obj E)).mor₂))).symm
      ((dminusCoh_of_dbCoh hX h₂).2 i)

/-- **Lemma 2.9 (2)** (`lem:basic-coh`), third claim: `Rf_*` maps objects supported in `|f|⁻¹(T)` to
objects supported in the closed subset `T`.  It holds for every morphism of algebraic spaces.

Source statement: It maps objects supported in $|f|^{-1}(T)$ to objects supported in $T$. -/
@[paper Lan26m "lem:basic-coh" "(supports)"]
theorem supp_push_subset (f : Y ⟶ X) {T : Set (Pts X)} (hT : IsClosed T) {E : D B S hS Y}
    (hs : supp Y E ⊆ ptsMap f ⁻¹' T) : supp X ((push f).obj E) ⊆ T :=
  (cohomologySupportedOn_iff_supp_subset X _ _).1
    (WeakApproximability.push_supported T f hT
      ((cohomologySupportedOn_iff_supp_subset Y _ _).2 hs))

/-- **Lemma 2.9 (2)** (`lem:basic-coh`), last claim: `Rf_*` maps `D^b_{coh,|f|⁻¹(T)}(Y)` into
`D^b_{coh,T}(X)`.

Source statement: In particular, $D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)$ is mapped into
$D^b_{\operatorname{coh},T}(X)$. -/
@[paper Lan26m "lem:basic-coh" "(bounded with supports)"]
theorem dbCohSupported_push (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    {T : Set (Pts X)} (hT : IsClosed T) :
    DbCohSupported Y (ptsMap f ⁻¹' T) ≤ (DbCohSupported X T).inverseImage (push f) :=
  fun E hE ↦ ⟨dbCoh_push f hX hf E hE.1, supp_push_subset f hT hE.2⟩

/-- The preimage of `T` under `b ∘ a` is the preimage under `a` of the preimage under `b`. -/
theorem ptsMap_comp_preimage {V W : AlgebraicSpaces B S hS} (a : V ⟶ W) (b : W ⟶ X)
    (T : Set (Pts X)) :
    ptsMap (a ≫ b) ⁻¹' T = ptsMap a ⁻¹' (ptsMap b ⁻¹' T) :=
  Set.ext fun q ↦ iff_of_eq (congrArg (· ∈ T) (BaseChange.ptsMap_comp_apply a b q))

/-! ### The derived inverse image -/

/-- **Lemma 2.9 (3)** (`lem:basic-pullback`), first claim: `Lf^*` maps `D^-_coh(X)` into
`D^-_coh(Y)`, for every morphism `f : Y ⟶ X` of Noetherian algebraic spaces: the objects of
`D^-_coh` are the pseudo-coherent ones (Stacks 08IK), and `Lf^*` preserves these (Stacks 08H4).

Source statement: The functor $\mathbf{L}f^\ast$ maps $D^-_{\operatorname{coh}}(X)$ into
$D^-_{\operatorname{coh}}(Y)$. -/
@[paper Lan26m "lem:basic-pullback" "(bounded above)"]
theorem dminusCoh_pull (f : Y ⟶ X) (hY : IsNoetherianSpace Y) (hX : IsNoetherianSpace X) :
    DminusCoh X ≤ (DminusCoh Y).inverseImage (pull f) := fun E hE ↦
  BaseChange.dminusCoh_of_isPseudoCoherent hY
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS f E
      (BaseChange.dqc_of_dminusCoh hE))
    (isPseudoCoherent_smallEtaleDerivedModulePullback f E
      (BaseChange.isPseudoCoherent_of_dminusCoh hX hE))

/-- **Lemma 2.9 (3)** (`lem:basic-pullback`), second claim: `Lf^*` maps objects supported in `T` to
objects supported in `|f|⁻¹(T)`.  It holds for every morphism of algebraic spaces and every subset
`T`.

Source statement: The functor $\mathbf{L}f^\ast$ maps [...] objects supported in $T$ to objects
supported in $|f|^{-1}(T)$. -/
@[paper Lan26m "lem:basic-pullback" "(supports)"]
theorem supp_pull_subset (f : Y ⟶ X) {T : Set (Pts X)} {E : D B S hS X} (hs : supp X E ⊆ T) :
    supp Y ((pull f).obj E) ⊆ ptsMap f ⁻¹' T :=
  (Perfectness.supp_pull_subset f E).trans (Set.preimage_mono hs)

/-! ### The projection formula -/

/-- **Lemma 2.9 (4)** (`lem:basic-projection`), the projection formula: for a proper morphism
`f : Y ⟶ X`, `F ∈ D_qc(Y)` and `E ∈ D_qc(X)`, the projection morphism
`Rf_*F ⊗^L E ⟶ Rf_*(F ⊗^L Lf^*E)` is an isomorphism.  This is Stacks 08IN, AxiomMath's
`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`.

Source statement: For $F \in D_{\operatorname{qc}}(Y)$ and $E \in D_{\operatorname{qc}}(X)$, the
projection morphism $\mathbf{R}f_\ast F \otimes^{\mathbf{L}} E \to
\mathbf{R}f_\ast(F \otimes^{\mathbf{L}} \mathbf{L}f^\ast E)$ is an isomorphism. -/
@[paper Lan26m "lem:basic-projection"]
theorem isIso_projectionFormulaMap (f : Y ⟶ X) (hf : IsProperHom f) {F : D B S hS Y} (hF : Dqc Y F)
    {E : D B S hS X} (hE : Dqc X E) : IsIso (smallEtaleProjectionFormulaMap B S hS f F E) :=
  isIso_smallEtaleProjectionFormulaMap B S hS f (isQuasiCompact_of_isProper hf)
    (isQuasiSeparated_of_isProper hf) F hF E hE

end FourierMukai.DirectImageLocalization
