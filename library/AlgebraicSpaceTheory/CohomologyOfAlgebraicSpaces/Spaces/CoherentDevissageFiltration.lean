/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentDevissageFiltration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentIrreducibleIdealInjection
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerQuasicoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePushforwardQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointsIrreducible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InjectiveQuasicoherentPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportMonoEpi
public import Preliminaries.Tags.StacksAttribute

/-!
# The dévissage filtration of a coherent module on a Noetherian algebraic space

A coherent module `F` on a Noetherian algebraic space `X` has a finite filtration by coherent
submodules whose quotients are direct images `i_* I` of quasi-coherent sheaves of ideals `I` of
`𝒪_Z`, for reduced closed subspaces `i : Z ⟶ X` with irreducible `|Z|`.

## Main definitions

* `AlgebraicGeometry.Space.Splice.Filtration`: a finite filtration of an object of an abelian
  category, with a property for its terms and one for its quotients.
* `AlgebraicGeometry.Space.IsIdealPushforward`: a module is isomorphic to such an `i_* I`.
* `AlgebraicGeometry.Space.HasIntegralIdealFiltration`: a module has a filtration as above.

## Main results

* `AlgebraicGeometry.Space.schemeTheoreticSupport_eq_reducedClosedSubspace`: the scheme-theoretic
  support of a coherent module that is annihilated by the ideal of the reduced closed subspace on
  its support.
* `AlgebraicGeometry.Space.hasIntegralIdealFiltration_of_isCoherent`: the filtration exists.
* `AlgebraicGeometry.Space.hasIdealDevissage_of_isCoherent`: the same as a finite chain of
  submodules, `AlgebraicGeometry.Space.HasIdealDevissage`.

## References

* [Stacks Project, Tag 07UR](https://stacks.math.columbia.edu/tag/07UR)
* [Stacks Project, Tag 07UP](https://stacks.math.columbia.edu/tag/07UP)
* [Stacks Project, Tag 07UK](https://stacks.math.columbia.edu/tag/07UK)
* [Stacks Project, Tag 07UQ](https://stacks.math.columbia.edu/tag/07UQ)
* [Stacks Project, Tag 07U0](https://stacks.math.columbia.edu/tag/07U0)
* [Stacks Project, Tag 03JJ](https://stacks.math.columbia.edu/tag/03JJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace AlgebraicGeometry.Space

/-! ### Filtrations by subobjects with prescribed quotients -/

namespace Splice

open CategoryTheory.Subobject CategoryTheory.Abelian.Subobject

variable {C : Type*} [Category* C] [Abelian C]

/-- The subobjects `U ≤ V` of `M` have a quotient `V / U` with the property `P`. -/
def Step {M : C} (P : ObjectProperty C) (U V : Subobject M) : Prop :=
  ∃ h : U ≤ V, P (cokernel (Subobject.ofLE U V h))

/-- A finite filtration of `M` by subobjects, starting at a zero subobject and ending at `M`
itself, whose terms satisfy `Q` and whose successive quotients satisfy `P`.  The index runs
over all of `ℕ`, with the length recorded separately. -/
structure Filtration (Q P : ObjectProperty C) (M : C) where
  /-- The length of the filtration. -/
  len : ℕ
  /-- The terms of the filtration. -/
  sub : ℕ → Subobject M
  /-- The filtration is increasing. -/
  mono : Monotone sub
  /-- The filtration starts at a zero subobject. -/
  isZero : IsZero ((sub 0 : C))
  /-- The filtration ends at `M`. -/
  isIso : IsIso (sub len).arrow
  /-- Every term satisfies `Q`. -/
  term : ∀ k, Q ((sub k : C))
  /-- Every successive quotient satisfies `P`. -/
  quot : ∀ k, k < len → Step P (sub k) (sub (k + 1))

/-- The identity is a cokernel of a morphism from a zero object. -/
def isColimitCokernelCoforkId {X Y : C} (f : X ⟶ Y) (h : IsZero X) :
    IsColimit (CokernelCofork.ofπ (f := f) (𝟙 Y) (by rw [h.eq_zero_of_src f, zero_comp])) :=
  CokernelCofork.IsColimit.ofπ _ _ (fun {_} g' _ ↦ g')
    (fun {_} _ _ ↦ Category.id_comp _) (fun {_} _ _ m hm ↦ by simpa using hm)

/-- The cokernel of a morphism from a zero object is its target. -/
def cokernelIsoOfIsZeroSrc {X Y : C} (f : X ⟶ Y) (h : IsZero X) : cokernel f ≅ Y :=
  (cokernelIsCokernel f).coconePointUniqueUpToIso (isColimitCokernelCoforkId f h)

variable {Q P : ObjectProperty C}

/-- The filtration of length zero of a zero object. -/
def Filtration.ofIsZero [Q.IsClosedUnderIsomorphisms] [Q.ContainsZero] {M : C} (h : IsZero M) :
    Filtration Q P M where
  len := 0
  sub _ := ⊤
  mono := monotone_const
  isZero := h.of_iso (asIso (⊤ : Subobject M).arrow)
  isIso := (isIso_arrow_iff_eq_top (⊤ : Subobject M)).2 rfl
  term _ := Q.prop_of_iso (asIso (⊤ : Subobject M).arrow).symm (Q.prop_of_isZero h)
  quot k hk := absurd hk (Nat.not_lt_zero k)

/-- A subobject that is a zero object is the least subobject. -/
theorem eq_bot_of_isZero {M : C} (U : Subobject M) (h : IsZero ((U : C))) : U = ⊥ := by
  rw [← Subobject.mk_arrow U, Subobject.mk_eq_bot_iff_zero]
  exact h.eq_zero_of_src _

/-- The images of `U ≤ V` under a monomorphism have the same quotient. -/
theorem step_map [P.IsClosedUnderIsomorphisms] {M N : C} (n : N ⟶ M) [Mono n] {U V : Subobject N}
    (h : Step P U V) :
    Step P ((Subobject.map n).obj U) ((Subobject.map n).obj V) := by
  obtain ⟨hUV, hq⟩ := h
  exact ⟨(Subobject.map n).monotone hUV, P.prop_of_iso (cokernelOfLEMapIso n hUV).symm hq⟩

/-- The inverse images of `U ≤ V` under an epimorphism have the same quotient. -/
theorem step_pullback [P.IsClosedUnderIsomorphisms] {M E : C} (q : M ⟶ E) [Epi q]
    {U V : Subobject E} (h : Step P U V) :
    Step P ((Subobject.pullback q).obj U) ((Subobject.pullback q).obj V) := by
  obtain ⟨hUV, hq⟩ := h
  exact ⟨(Subobject.pullback q).monotone hUV, P.prop_of_iso (cokernelOfLEPullbackIso q hUV).symm hq⟩

/-- The filtration of an object that is isomorphic to `M` given by one of `M`. -/
def Filtration.ofIso [Q.IsClosedUnderIsomorphisms] [P.IsClosedUnderIsomorphisms]
    {M N : C} (e : M ≅ N)
    (F : Filtration Q P M) : Filtration Q P N where
  len := F.len
  sub k := (Subobject.map e.hom).obj (F.sub k)
  mono _ _ h := (Subobject.map e.hom).monotone (F.mono h)
  isZero := F.isZero.of_iso (mapObjIso e.hom (F.sub 0))
  isIso := by
    rw [isIso_arrow_iff_eq_top, (isIso_arrow_iff_eq_top (F.sub F.len)).1 F.isIso,
      Subobject.map_top, Subobject.mk_eq_top_of_isIso]
  term k := Q.prop_of_iso (mapObjIso e.hom (F.sub k)).symm (F.term k)
  quot k hk := step_map e.hom (F.quot k hk)

/-- Let `Q` be closed under extensions and isomorphisms, and `g` an epimorphism whose kernel has
`Q`. The inverse image under `g` of a subobject with `Q` has `Q`. -/
theorem q_pullback [Q.IsClosedUnderIsomorphisms]
    [Q.IsClosedUnderExtensions]
    {M E : C} (g : M ⟶ E) [Epi g] (hker : Q (((Subobject.pullback g).obj ⊥ : C)))
    (Y : Subobject E) (hY : Q ((Y : C))) : Q (((Subobject.pullback g).obj Y : C)) := by
  have hz : IsZero (((⊥ : Subobject E) : C)) :=
    (isZero_zero C).of_iso Subobject.botCoeIsoZero
  have hcol := isColimitPullbackπCokernelCofork g (bot_le : (⊥ : Subobject E) ≤ Y)
  refine Q.prop_X₂_of_shortExact (S := ShortComplex.mk
    (Subobject.ofLE _ _ ((Subobject.pullback g).monotone (bot_le : (⊥ : Subobject E) ≤ Y)))
    (pullbackπ g Y ≫ cokernel.π (Subobject.ofLE (⊥ : Subobject E) Y bot_le))
    (by rw [ofLE_pullback_comp_pullbackπ_assoc g (bot_le : (⊥ : Subobject E) ≤ Y),
      cokernel.condition, comp_zero])) ?_ hker ?_
  · exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ hcol)
      inferInstance (epi_of_isColimit_cofork hcol)
  · exact Q.prop_of_iso (cokernelIsoOfIsZeroSrc _ (hz.of_iso (Iso.refl _))).symm hY

section Concatenation

variable {M : C} (A : Subobject M) (a : ℕ) (s₁ : ℕ → Subobject ((A : C)))
  (s₂ : ℕ → Subobject (cokernel A.arrow))

/-- The subobjects of `M` given by subobjects of a subobject `A` of `M` in the degrees up to `a`,
and by subobjects of `M / A` in the degrees after `a`. -/
def spliceSub : ℕ → Subobject M := fun k ↦
  if k ≤ a then (Subobject.map A.arrow).obj (s₁ k)
  else (Subobject.pullback (cokernel.π A.arrow)).obj (s₂ (k - a))

/-- Up to `a`, the subobjects are the images of the first family. -/
theorem spliceSub_of_le (k : ℕ) (h : k ≤ a) :
    spliceSub A a s₁ s₂ k = (Subobject.map A.arrow).obj (s₁ k) := by
  simp only [spliceSub, h, ite_true]

/-- The kernel of `M ⟶ M / A` is `A`. -/
theorem pullback_cokernelπ_bot :
    (Subobject.pullback (cokernel.π A.arrow)).obj ⊥ = A := by
  rw [Subobject.pullback_bot, ← imageSubobject_eq_kernelSubobject, imageSubobject_mono,
    Subobject.mk_arrow]

/-- From `a` on, the subobjects are the inverse images of the second family, if the first family
ends at `A` and the second begins at zero. -/
theorem spliceSub_of_ge (h₁ : s₁ a = ⊤) (h₂ : s₂ 0 = ⊥) (k : ℕ) (h : a ≤ k) :
    spliceSub A a s₁ s₂ k =
      (Subobject.pullback (cokernel.π A.arrow)).obj (s₂ (k - a)) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · rw [spliceSub_of_le A a s₁ s₂ a le_rfl, h₁, map_arrow_top, Nat.sub_self, h₂,
      pullback_cokernelπ_bot]
  · simp only [spliceSub, show ¬ k ≤ a by lia, ite_false]

end Concatenation

section

variable {M : C} (A : Subobject M) (F₁ : Filtration Q P ((A : C)))
  (F₂ : Filtration Q P (cokernel A.arrow))

/-- From the length of the first filtration on, the concatenation is the preimage of the second. -/
theorem Filtration.spliceSub_of_len_le (k : ℕ) (h : F₁.len ≤ k) :
    spliceSub A F₁.len F₁.sub F₂.sub k =
      (Subobject.pullback (cokernel.π A.arrow)).obj (F₂.sub (k - F₁.len)) :=
  spliceSub_of_ge A _ _ _ ((isIso_arrow_iff_eq_top _).1 F₁.isIso)
    (eq_bot_of_isZero _ F₂.isZero) k h

/-- The concatenation of two filtrations is increasing. -/
theorem Filtration.monotone_spliceSub : Monotone (spliceSub A F₁.len F₁.sub F₂.sub) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hk : k + 1 ≤ F₁.len
  · rw [spliceSub_of_le _ _ _ _ k (by lia), spliceSub_of_le _ _ _ _ (k + 1) hk]
    exact (Subobject.map A.arrow).monotone (F₁.mono (Nat.le_succ k))
  · rw [spliceSub_of_len_le A F₁ F₂ k (by lia), spliceSub_of_len_le A F₁ F₂ (k + 1) (by lia)]
    exact (Subobject.pullback _).monotone (F₂.mono (by lia))

/-- The terms of the concatenation of two filtrations satisfy `Q`. -/
theorem Filtration.prop_spliceSub [Q.IsClosedUnderIsomorphisms] [Q.IsClosedUnderExtensions]
    (k : ℕ) : Q ((spliceSub A F₁.len F₁.sub F₂.sub k : C)) := by
  by_cases hk : k ≤ F₁.len
  · rw [spliceSub_of_le _ _ _ _ k hk]
    exact Q.prop_of_iso (mapObjIso A.arrow (F₁.sub k)).symm (F₁.term k)
  · rw [spliceSub_of_len_le A F₁ F₂ k (by lia)]
    have := F₁.isIso
    refine q_pullback _ ?_ _ (F₂.term _)
    rw [pullback_cokernelπ_bot]
    exact Q.prop_of_iso (asIso (F₁.sub F₁.len).arrow) (F₁.term F₁.len)

/-- The successive quotients of the concatenation of two filtrations satisfy `P`. -/
theorem Filtration.step_spliceSub [P.IsClosedUnderIsomorphisms] (k : ℕ)
    (hk : k < F₁.len + F₂.len) :
    Step P (spliceSub A F₁.len F₁.sub F₂.sub k) (spliceSub A F₁.len F₁.sub F₂.sub (k + 1)) := by
  by_cases hk' : k + 1 ≤ F₁.len
  · rw [spliceSub_of_le _ _ _ _ k (by lia), spliceSub_of_le _ _ _ _ (k + 1) hk']
    exact step_map A.arrow (F₁.quot k (by lia))
  · have h : F₁.len ≤ k := by lia
    rw [spliceSub_of_len_le A F₁ F₂ k h, spliceSub_of_len_le A F₁ F₂ (k + 1) (by lia),
      Nat.succ_sub h]
    exact step_pullback _ (F₂.quot (k - F₁.len) (by lia))

/-- A filtration of a subobject `A` of `M` and one of `M / A` give a filtration of `M`. -/
def Filtration.splice [Q.IsClosedUnderIsomorphisms] [P.IsClosedUnderIsomorphisms]
    [Q.IsClosedUnderExtensions] : Filtration Q P M where
  len := F₁.len + F₂.len
  sub := spliceSub A F₁.len F₁.sub F₂.sub
  mono := monotone_spliceSub A F₁ F₂
  isZero := by
    rw [spliceSub_of_le _ _ _ _ 0 (Nat.zero_le _)]
    exact F₁.isZero.of_iso (mapObjIso A.arrow (F₁.sub 0))
  isIso := by
    rw [spliceSub_of_len_le A F₁ F₂ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      isIso_arrow_iff_eq_top, (isIso_arrow_iff_eq_top (F₂.sub F₂.len)).1 F₂.isIso,
      Subobject.pullback_top]
  term := prop_spliceSub A F₁ F₂
  quot := step_spliceSub A F₁ F₂

end

/-- A filtration of `A` and one of the cokernel of a monomorphism `A ⟶ M` give a filtration of `M`.
-/
def Filtration.ofMono [Q.IsClosedUnderIsomorphisms] [P.IsClosedUnderIsomorphisms]
    [Q.IsClosedUnderExtensions]
    {A M : C} (i : A ⟶ M) [Mono i] (F₁ : Filtration Q P A)
    (F₂ : Filtration Q P (cokernel i)) : Filtration Q P M :=
  Filtration.splice (Subobject.mk i)
    (F₁.ofIso (Subobject.underlyingIso i).symm)
    (F₂.ofIso (cokernel.mapIso i (Subobject.mk i).arrow
      (Subobject.underlyingIso i).symm (Iso.refl M) (by simp)))

/-- A filtration as a finite family of subobjects, with cokernels for its quotients. -/
theorem Filtration.exists_spec {M : C} (F : Filtration Q P M) :
    ∃ (n : ℕ) (G : Fin (n + 1) → Subobject M) (hG : Monotone G),
      IsZero ((G 0 : C)) ∧ IsIso (G (Fin.last n)).arrow ∧
      (∀ j : Fin (n + 1), Q ((G j : C))) ∧
      ∀ j : Fin n, ∃ (W : C) (q : ((G j.succ : C)) ⟶ W)
        (hq : Subobject.ofLE (G j.castSucc) (G j.succ) (hG j.castSucc_le_succ) ≫ q = 0),
        Nonempty (IsColimit (CokernelCofork.ofπ q hq)) ∧ P W := by
  refine ⟨F.len, fun j ↦ F.sub j.val, fun i j h ↦ F.mono h, F.isZero, F.isIso,
    fun j ↦ F.term _, fun j ↦ ?_⟩
  obtain ⟨h, hPq⟩ := F.quot j.val j.isLt
  exact ⟨cokernel (Subobject.ofLE (F.sub j.val) (F.sub (j.val + 1)) h), cokernel.π _,
    cokernel.condition _, ⟨cokernelIsCokernel _⟩, hPq⟩

/-- A filtration as a finite family of subobjects, whose quotients are given by isomorphic objects
with a property `R`. -/
theorem Filtration.exists_spec_of {M : C} (F : Filtration Q P M) (R : ObjectProperty C)
    (hPR : ∀ W : C, P W → ∃ W' : C, R W' ∧ Nonempty (W ≅ W')) :
    ∃ (n : ℕ) (G : Fin (n + 1) → Subobject M) (hG : Monotone G),
      IsZero ((G 0 : C)) ∧ IsIso (G (Fin.last n)).arrow ∧
      (∀ j : Fin (n + 1), Q ((G j : C))) ∧
      ∀ j : Fin n, ∃ W : C, R W ∧ ∃ (q : ((G j.succ : C)) ⟶ W)
        (hq : Subobject.ofLE (G j.castSucc) (G j.succ) (hG j.castSucc_le_succ) ≫ q = 0),
        Nonempty (IsColimit (CokernelCofork.ofπ q hq)) := by
  obtain ⟨n, G, hG, hzero, hiso, hterm, hstep⟩ := F.exists_spec
  refine ⟨n, G, hG, hzero, hiso, hterm, fun j ↦ ?_⟩
  obtain ⟨W, q, hq, ⟨hcolimit⟩, hPW⟩ := hstep j
  obtain ⟨W', hR, ⟨e⟩⟩ := hPR W hPW
  refine ⟨W', hR, q ≫ e.hom, by rw [← Category.assoc, hq, zero_comp], ?_⟩
  exact ⟨IsColimit.ofIsoColimit hcolimit (Cofork.ext e rfl)⟩

/-- The filtration `0 ≤ M` of length one. -/
def Filtration.single [Q.IsClosedUnderIsomorphisms] [P.IsClosedUnderIsomorphisms] [Q.ContainsZero]
    {M : C} (hQM : Q M) (hPM : P M) : Filtration Q P M where
  len := 1
  sub k := if k = 0 then ⊥ else ⊤
  mono i j h := by
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      exact bot_le
    · have hj : j ≠ 0 := by lia
      simp only [hi, hj, ite_false, le_refl]
  isZero := (isZero_zero C).of_iso (Subobject.botCoeIsoZero (B := M))
  isIso := (isIso_arrow_iff_eq_top (⊤ : Subobject M)).2 rfl
  term k := by
    split_ifs
    · exact Q.prop_of_isZero ((isZero_zero C).of_iso Subobject.botCoeIsoZero)
    · exact Q.prop_of_iso (asIso (⊤ : Subobject M).arrow).symm hQM
  quot k hk := by
    obtain rfl : k = 0 := by lia
    change Step P (⊥ : Subobject M) ⊤
    refine ⟨bot_le, P.prop_of_iso ?_ hPM⟩
    exact (asIso (⊤ : Subobject M).arrow).symm ≪≫ (cokernelIsoOfIsZeroSrc _
      ((isZero_zero C).of_iso Subobject.botCoeIsoZero)).symm

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- The filtration of the direct sum of `r` copies of `M` with quotients `M`. -/
def Filtration.biproductConst [Q.IsClosedUnderIsomorphisms] [P.IsClosedUnderIsomorphisms]
    [Q.IsClosedUnderExtensions]
    [Q.ContainsZero] {M : C} (hQM : Q M) (hPM : P M) :
    ∀ r : ℕ, Filtration Q P (⨁ fun _ : Fin r ↦ M)
  | 0 => by
    have hz : IsZero (⨁ fun _ : Fin 0 ↦ M) :=
      (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j ↦ j.elim0)
    exact Filtration.ofIsZero hz
  | r + 1 =>
    Filtration.ofMono (biproduct.ι (fun _ : Fin (r + 1) ↦ M) (Fin.last r))
      (Filtration.single hQM hPM)
      ((Filtration.biproductConst hQM hPM r).ofIso
        (biproduct.whiskerEquiv (finSuccAboveEquiv (Fin.last r)) (fun _ ↦ Iso.refl M) ≪≫
          (cokernelBiproductιIso (fun _ : Fin (r + 1) ↦ M) (Fin.last r)).symm))

end Splice

/-! ### The dévissage filtration -/

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The modules on an algebraic space form an abelian category. -/
abbrev spaceModulesAbelian (X : AlgebraicSpaces B S hS) :
    Abelian (Modules.{u, u} B S hS X.1 X.2) :=
  SheafOfModules.instAbelian _

/-- The support of a module, as a set of points of `X`. -/
abbrev moduleSupportSet (X : AlgebraicSpaces B S hS) (F : Modules.{u, m} B S hS X.1 X.2) :
    Set (points B S hS X.1) :=
  supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj F)

/-- The support of a coherent module is closed. -/
theorem isClosed_moduleSupportSet (X : AlgebraicSpaces B S hS)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : IsCoherent B S hS X.1 X.2 F) :
    IsClosed (moduleSupportSet B S hS X F) :=
  let := hF
  let := isFiniteTypeOnSite_of_isCoherentOnSite B S hS X F
  isClosed_supportOfSheaf_of_isFiniteTypeOnSite B S hS X.1 X.2 F

/-- A module is the direct image `i_* I` of a quasi-coherent sheaf of ideals of `𝒪_Z` for a reduced
closed subspace `i : Z ⟶ X` with irreducible `|Z|`. -/
def IsIdealPushforwardTarget (X : AlgebraicSpaces B S hS)
    (W : Modules.{u, u} B S hS X.1 X.2) : Prop :=
  ∃ (Z : Subfunctor X.1) (hZ : IsClosedSubspace B S hS Z),
    IsReducedIrreducible B S hS Z ∧
      ∃ I : QuasicoherentIdeals B S hS (closedSubfunctorSpace B S hS hZ),
        W = (modulePushforward B S hS (closedSubfunctorι B S hS hZ)).obj I.1.toSheafOfModules

/-- A module is isomorphic to the direct image `i_* I` of a quasi-coherent sheaf of ideals of `𝒪_Z`
for a reduced closed subspace `i : Z ⟶ X` with irreducible `|Z|`. -/
def IsIdealPushforward (X : AlgebraicSpaces B S hS) :
    ObjectProperty (Modules.{u, u} B S hS X.1 X.2) := fun W ↦
  ∃ W' : Modules.{u, u} B S hS X.1 X.2,
    IsIdealPushforwardTarget B S hS X W' ∧ Nonempty (W ≅ W')

/-- The property `IsIdealPushforward` is invariant under isomorphisms. -/
instance isClosedUnderIsomorphisms_isIdealPushforward (X : AlgebraicSpaces B S hS) :
    (IsIdealPushforward B S hS X).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨W, hW, ⟨f⟩⟩ ↦ ⟨W, hW, ⟨e.symm.trans f⟩⟩

/-- The module has a finite filtration by coherent submodules whose quotients are isomorphic to
direct images of quasi-coherent sheaves of ideals on reduced closed subspaces with irreducible space
of points. -/
abbrev HasIntegralIdealFiltration (X : AlgebraicSpaces B S hS)
    (M : Modules.{u, u} B S hS X.1 X.2) : Prop :=
  Nonempty (@Splice.Filtration.{u + 1, u + 1} (Modules.{u, u} B S hS X.1 X.2) _
    (spaceModulesAbelian B S hS X) (isCoherent.{u, u} B S hS X.1 X.2)
    (IsIdealPushforward B S hS X) M)

/-- A filtration with quotients isomorphic to modules `i_* I` gives a finite chain of coherent
submodules as in `HasIdealDevissage`. -/
theorem hasIdealDevissage_of_hasIntegralIdealFiltration (X : AlgebraicSpaces B S hS)
    (M : Modules.{u, u} B S hS X.1 X.2) (F : HasIntegralIdealFiltration B S hS X M) :
    HasIdealDevissage B S hS X M := by
  let _ : Abelian (Modules.{u, u} B S hS X.1 X.2) := spaceModulesAbelian B S hS X
  obtain ⟨F⟩ := F
  obtain ⟨n, G, hG, hzero, hiso, hcoh, hstep⟩ :=
    F.exists_spec_of (IsIdealPushforwardTarget B S hS X) (fun _ h ↦ h)
  refine ⟨n, G, hG, hzero, hiso, hcoh, fun j ↦ ?_⟩
  obtain ⟨W, ⟨Z, hZ, hint, I, hWeq⟩, q, hq, hcolimit⟩ := hstep j
  subst hWeq
  exact ⟨Z, hZ, hint, I, q, hq, hcolimit⟩

/-! ### Modules annihilated by a sheaf of ideals -/

/-- Let `φ : A ⟶ M` be a morphism whose image contains the products of the sections of a sheaf of
ideals `J` with those of `M`. Then `J` annihilates the cokernel of `φ`. -/
theorem le_annihilatorIdealSheaf_cokernel (X : AlgebraicSpaces B S hS)
    (J : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    {A M : Modules.{u, u} B S hS X.1 X.2} (φ : A ⟶ M)
    (h : ∀ (W : (SmallEtale B S hS X.1)ᵒᵖ)
      (b : (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O).obj.obj W),
      b ∈ J.obj W → ∀ s : M.val.obj W, ∃ y : A.val.obj W, φ.val.app W y = b • s) :
    J ≤ annihilatorIdealSheaf B S hS X (cokernel (C := Modules.{u, u} B S hS X.1 X.2) φ) := by
  intro U a ha W g t
  have hb := J.map_mem g ha
  obtain ⟨Sv, hSv, hcov⟩ := DCAG.SheafOfModules.EpiMono.exists_covering_of_epi
    (cokernel.π (C := Modules.{u, u} B S hS X.1 X.2) φ) t
  refine (Presheaf.IsSheaf.isSeparated
    (cokernel (C := Modules.{u, u} B S hS X.1 X.2) φ).isSheaf) W.unop Sv hSv _ 0 ?_
  intro Y f hf
  obtain ⟨s, hs⟩ := hcov f hf
  obtain ⟨y, hy⟩ := h (op Y) _ (J.map_mem f.op hb) s
  rw [map_zero]
  refine ((cokernel (C := Modules.{u, u} B S hS X.1 X.2) φ).val.map_smul f.op _ t).trans ?_
  rw [show (cokernel (C := Modules.{u, u} B S hS X.1 X.2) φ).val.map f.op t =
    (cokernel.π (C := Modules.{u, u} B S hS X.1 X.2) φ).val.app (op Y) s from hs.symm]
  refine (((cokernel.π (C := Modules.{u, u} B S hS X.1 X.2) φ).val.app (op Y)).hom.map_smul
    _ s).symm.trans ?_
  refine (congrArg _ hy.symm).trans ?_
  exact congrArg (fun k : A ⟶ cokernel (C := Modules.{u, u} B S hS X.1 X.2) φ =>
    k.val.app (op Y) y) (cokernel.condition (C := Modules.{u, u} B S hS X.1 X.2) φ)

/-- The sheaf of ideals `J` annihilates `F / J F`. -/
theorem le_annihilatorIdealSheaf_cokernel_idealPowModuleι_one (X : AlgebraicSpaces B S hS)
    (J : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    J ≤ annihilatorIdealSheaf B S hS X
      (cokernel (C := Modules.{u, u} B S hS X.1 X.2) (idealPowModuleι J 1 F)) := by
  refine le_annihilatorIdealSheaf_cokernel B S hS X J _ fun W b hb s ↦ ?_
  exact ⟨⟨b • s, smul_mem_idealPowSubmodule J
    (SheafOfModules.Submodule.le_iff.1 (DCAG.Sites.idealPow_one J).ge W hb) s⟩, rfl⟩

/-- The sheaf of ideals `J` annihilates `Jᵏ F / Jᵏ⁺¹ F`. -/
theorem le_annihilatorIdealSheaf_cokernel_idealPowModuleSuccHom (X : AlgebraicSpaces B S hS)
    (J : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (F : Modules.{u, u} B S hS X.1 X.2) (k : ℕ) :
    J ≤ annihilatorIdealSheaf B S hS X
      (cokernel (C := Modules.{u, u} B S hS X.1 X.2) (idealPowModuleSuccHom J k F)) := by
  refine le_annihilatorIdealSheaf_cokernel B S hS X J _ fun W b hb s ↦ ?_
  have hb1 : b ∈ (DCAG.Sites.idealPow J 1).obj W :=
    SheafOfModules.Submodule.le_iff.1 (DCAG.Sites.idealPow_one J).ge W hb
  have hmem := idealPowSmul_idealPowSubmodule_le J 1 k F W
    (DCAG.Sites.smul_mem_idealPowSmul J hb1 s.2)
  rw [add_comm] at hmem
  exact ⟨⟨b • s.1, hmem⟩, rfl⟩

/-- The support of a coherent module is the set of points of its scheme-theoretic support. -/
private theorem moduleSupportSet_eq_range_pointsMap_schemeTheoreticSupport
    (X : AlgebraicSpaces B S hS) (C : Modules.{u, u} B S hS X.1 X.2)
    (hC : IsCoherent B S hS X.1 X.2 C) :
    moduleSupportSet B S hS X C = Set.range (pointsMap B S hS
      (schemeTheoreticSupport B S hS X C).toFunctor (schemeTheoreticSupport B S hS X C).ι) :=
  let := hC
  supportOfSheaf_eq_range_pointsMap_schemeTheoreticSupport B S hS X C
    hC.toIsQuasicoherentOnSite (isFiniteTypeOnSite_of_isCoherentOnSite B S hS X C)

/-- Let `C` be a coherent module that is annihilated by the ideal of the reduced closed subspace on
its support. Then this closed subspace is the scheme-theoretic support of `C`. -/
theorem schemeTheoreticSupport_eq_reducedClosedSubspace (X : AlgebraicSpaces B S hS)
    (C : Modules.{u, u} B S hS X.1 X.2) (hC : IsCoherent B S hS X.1 X.2 C)
    (T : Set (points B S hS X.1)) (hT : IsClosed T)
    (hann : reducedIdealSheaf B S hS X T hT ≤ annihilatorIdealSheaf B S hS X C)
    (hsupp : moduleSupportSet B S hS X C = T) :
    schemeTheoreticSupport B S hS X C = reducedClosedSubspace B S hS X.1 X.2 T hT := by
  let := hC
  obtain ⟨hZ, -⟩ := exists_isClosedSubspace_schemeTheoreticSupport B S hS X C
    hC.toIsQuasicoherentOnSite hC.toIsCoherentOnSite.isFiniteType
  have hpts := moduleSupportSet_eq_range_pointsMap_schemeTheoreticSupport B S hS X C hC
  have hWc := isClosedSubspace_reducedClosedSubspace B S hS X.1 X.2 T hT
  refine le_antisymm (sInf_le ⟨hWc, hann⟩) ?_
  obtain ⟨g, hg⟩ := (exists_lift_closedSubspace_iff_pointsMap_range_subset B S hS X.2 hWc.1
    (schemeTheoreticSupport B S hS X C) hZ
    (hasEtaleLocalProperty_isReduced_reducedClosedSubspace B S hS X.1 X.2 T hT)
    (reducedClosedSubspace B S hS X.1 X.2 T hT).ι).2 (by
      rw [range_pointsMap_ι_reducedClosedSubspace, ← hpts]
      exact hsupp.ge)
  exact Subfunctor.le_of_comp_eq_ι g hg

/-- Let `C` be a coherent module with irreducible support that is annihilated by the ideal of the
reduced closed subspace on its support. Then its scheme-theoretic support is reduced with
irreducible space of points. -/
theorem isReducedIrreducible_schemeTheoreticSupport (X : AlgebraicSpaces B S hS)
    (C : Modules.{u, u} B S hS X.1 X.2) (hC : IsCoherent B S hS X.1 X.2 C)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) (hTirr : IsIrreducible T)
    (hann : reducedIdealSheaf B S hS X T hT ≤ annihilatorIdealSheaf B S hS X C)
    (hsupp : moduleSupportSet B S hS X C = T) :
    IsReducedIrreducible B S hS (schemeTheoreticSupport B S hS X C) := by
  rw [schemeTheoreticSupport_eq_reducedClosedSubspace B S hS X C hC T hT hann hsupp]
  have hWc := isClosedSubspace_reducedClosedSubspace B S hS X.1 X.2 T hT
  have hrange := range_pointsMap_ι_reducedClosedSubspace B S hS X.1 X.2 T hT
  refine ⟨hasEtaleLocalProperty_isReduced_reducedClosedSubspace B S hS X.1 X.2 T hT, ?_⟩
  have hpre := preirreducibleSpace_points_of_isPreirreducible_range_pointsMap B S hS X.2 _
    (isImmersion_of_isClosedImmersion B S hS hWc.2) (by rw [hrange]; exact hTirr.2)
  obtain ⟨x, hx⟩ := hTirr.1
  rw [← hrange] at hx
  obtain ⟨y, -⟩ := hx
  exact { toPreirreducibleSpace := hpre, toNonempty := ⟨y⟩ }

/-! ### The irreducible-support case -/

/-- The direct image of a quasi-coherent sheaf of ideals on a reduced closed subspace with
irreducible space of points has the property `IsIdealPushforward`. -/
theorem isIdealPushforward_modulePushforward (X : AlgebraicSpaces B S hS) {Z : Subfunctor X.1}
    (hZ : IsClosedSubspace B S hS Z) (hint : IsReducedIrreducible B S hS Z)
    (I : QuasicoherentIdeals B S hS (closedSubfunctorSpace B S hS hZ)) :
    IsIdealPushforward B S hS X
      ((modulePushforward B S hS (closedSubfunctorι B S hS hZ)).obj I.1.toSheafOfModules) :=
  ⟨_, ⟨Z, hZ, hint, I, rfl⟩, ⟨Iso.refl _⟩⟩

/-- If a submodule and its quotient have the filtration, then so has the module. -/
theorem hasIntegralIdealFiltration_of_mono (X : AlgebraicSpaces B S hS)
    {A M : Modules.{u, u} B S hS X.1 X.2} (i : A ⟶ M) [Mono i]
    (hA : HasIntegralIdealFiltration B S hS X A) {Q : Modules.{u, u} B S hS X.1 X.2} (q : M ⟶ Q)
    (hq : i ≫ q = 0) (hcol : IsColimit (CokernelCofork.ofπ q hq))
    (hQ : HasIntegralIdealFiltration B S hS X Q) : HasIntegralIdealFiltration B S hS X M := by
  let _ : Abelian (Modules.{u, u} B S hS X.1 X.2) := spaceModulesAbelian B S hS X
  obtain ⟨FA⟩ := hA
  obtain ⟨FQ⟩ := hQ
  exact ⟨Splice.Filtration.ofMono i FA
    (FQ.ofIso (hcol.coconePointUniqueUpToIso (colimit.isColimit _)))⟩

/-- A module that is isomorphic to one with the filtration has the filtration. -/
theorem hasIntegralIdealFiltration_of_iso (X : AlgebraicSpaces B S hS)
    {A M : Modules.{u, u} B S hS X.1 X.2} (e : A ≅ M) (hA : HasIntegralIdealFiltration B S hS X A) :
    HasIntegralIdealFiltration B S hS X M := by
  let _ : Abelian (Modules.{u, u} B S hS X.1 X.2) := spaceModulesAbelian B S hS X
  obtain ⟨FA⟩ := hA
  exact ⟨FA.ofIso e⟩

/-- Let `Z` be a reduced closed subspace with irreducible `|Z|` and `I` a quasi-coherent sheaf of
ideals of `𝒪_Z` with coherent `i_* I`. A finite direct sum of copies of `i_* I` has the filtration.
-/
theorem hasIntegralIdealFiltration_biproductConst_modulePushforward (X : AlgebraicSpaces B S hS)
    {Z : Subfunctor X.1} (hZ : IsClosedSubspace B S hS Z) (hint : IsReducedIrreducible B S hS Z)
    (I : QuasicoherentIdeals B S hS (closedSubfunctorSpace B S hS hZ))
    (hI : IsCoherent B S hS X.1 X.2
      ((modulePushforward B S hS (closedSubfunctorι B S hS hZ)).obj I.1.toSheafOfModules))
    (r : ℕ) :
    HasIntegralIdealFiltration B S hS X (⨁ fun _ : Fin r ↦
      (modulePushforward B S hS (closedSubfunctorι B S hS hZ)).obj I.1.toSheafOfModules) := by
  let _ : Abelian (Modules.{u, u} B S hS X.1 X.2) := spaceModulesAbelian B S hS X
  exact ⟨Splice.Filtration.biproductConst hI
    (isIdealPushforward_modulePushforward B S hS X hZ hint I) r⟩

/-- Let `X` be Noetherian. Let `T` be an irreducible closed set, and let every coherent module with
support strictly smaller than `T` have the filtration. Then so has every coherent module with
support in `T` that is annihilated by the ideal of the reduced closed subspace on `T`. -/
theorem hasIntegralIdealFiltration_of_le_annihilatorIdealSheaf
    (X : AlgebraicSpaces B S hS) (hX : IsNoetherian B S hS X.1)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) (hTirr : IsIrreducible T)
    (IH : ∀ G : Modules.{u, u} B S hS X.1 X.2, IsCoherent B S hS X.1 X.2 G →
      moduleSupportSet B S hS X G ⊂ T → HasIntegralIdealFiltration B S hS X G)
    (C : Modules.{u, u} B S hS X.1 X.2) (hC : IsCoherent B S hS X.1 X.2 C)
    (hann : reducedIdealSheaf B S hS X T hT ≤ annihilatorIdealSheaf B S hS X C)
    (hsupp : moduleSupportSet B S hS X C ⊆ T) :
    HasIntegralIdealFiltration B S hS X C := by
  rcases hsupp.eq_or_ssubset with heq | hlt
  swap
  · exact IH C hC hlt
  have hint := isReducedIrreducible_schemeTheoreticSupport B S hS X C hC T hT hTirr hann heq
  obtain ⟨hZ, r, I, hIq, -, -, hsum, φ, hφ, Q, q, w, ⟨hcol⟩, T', -, hT'ne, hQsupp⟩ :=
    exists_mono_modulePushforward_idealSum_of_schemeTheoreticSupport B S hS X hX C hC hint
  have hQlt : moduleSupportSet B S hS X Q ⊂ T := by
    refine hQsupp.trans_ssubset ?_
    rw [← heq, moduleSupportSet_eq_range_pointsMap_schemeTheoreticSupport B S hS X C hC,
      ← Set.image_univ]
    exact (pointsMap_hom_injective_of_isClosedImmersion B S hS (closedSubfunctorι B S hS hZ)
      hZ.2).image_strictMono (Set.ssubset_univ_iff.2 hT'ne)
  have hQcoh : IsCoherent B S hS X.1 X.2 Q :=
    isCoherent_of_iso B S hS X.2 (hcol.coconePointUniqueUpToIso (colimit.isColimit _)).symm
      (isCoherent_cokernel B S hS X.1 X.2 hsum hC φ)
  have e := modulePushforwardBiproductConstIso B S hS X (closedSubfunctorι B S hS hZ) r
    I.toSheafOfModules ≪≫ ((modulePushforward B S hS (closedSubfunctorι B S hS hZ)).mapIso
      (biproduct.isoProduct fun _ : Fin r ↦ I.toSheafOfModules)).symm
  have _ := hφ
  exact hasIntegralIdealFiltration_of_mono B S hS X φ
    (hasIntegralIdealFiltration_of_iso B S hS X e
      (hasIntegralIdealFiltration_biproductConst_modulePushforward
      B S hS X hZ hint ⟨I, hIq⟩ (isCoherent_modulePushforward_quasicoherentIdeal B S hS hX.2.2
        (closedSubfunctorι B S hS hZ) hZ.2 ⟨I, hIq⟩) r))
    q w hcol (IH Q hQcoh hQlt)

/-- Let `X` be Noetherian. Let `T` be an irreducible closed set, and let every coherent module with
support strictly smaller than `T` have the filtration. Let `A` be a coherent submodule of a coherent
module `M` supported in `T` such that the ideal of `T` annihilates `M / A`. If `A` has the
filtration, then so has `M`. -/
theorem hasIntegralIdealFiltration_of_mono_of_le_annihilatorIdealSheaf (X : AlgebraicSpaces B S hS)
    (hX : IsNoetherian B S hS X.1) (T : Set (points B S hS X.1)) (hT : IsClosed T)
    (hTirr : IsIrreducible T)
    (IH : ∀ G : Modules.{u, u} B S hS X.1 X.2, IsCoherent B S hS X.1 X.2 G →
      moduleSupportSet B S hS X G ⊂ T → HasIntegralIdealFiltration B S hS X G)
    {A M : Modules.{u, u} B S hS X.1 X.2} (i : A ⟶ M) [Mono i]
    (hA : IsCoherent B S hS X.1 X.2 A) (hFA : HasIntegralIdealFiltration B S hS X A)
    (hM : IsCoherent B S hS X.1 X.2 M) (hMT : moduleSupportSet B S hS X M ⊆ T)
    (hann : reducedIdealSheaf B S hS X T hT ≤ annihilatorIdealSheaf B S hS X (cokernel i)) :
    HasIntegralIdealFiltration B S hS X M :=
  hasIntegralIdealFiltration_of_mono B S hS X i hFA _ (cokernel.condition _)
    (cokernelIsCokernel _)
    (hasIntegralIdealFiltration_of_le_annihilatorIdealSheaf B S hS X hX T hT hTirr IH _
      (isCoherent_cokernel B S hS X.1 X.2 hA hM _) hann
      ((supportOfSheaf_toSheaf_subset_of_epi B S hS X (cokernel.π i)).trans hMT))

/-- Let `X` be Noetherian. Let `F` be a coherent module with irreducible support. If every coherent
module with strictly smaller support has the filtration, then so has `F`. -/
theorem hasIntegralIdealFiltration_of_isIrreducible
    (X : AlgebraicSpaces B S hS) (hX : IsNoetherian B S hS X.1)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : IsCoherent B S hS X.1 X.2 F)
    (hirr : IsIrreducible (moduleSupportSet B S hS X F))
    (IH : ∀ G : Modules.{u, u} B S hS X.1 X.2, IsCoherent B S hS X.1 X.2 G →
      moduleSupportSet B S hS X G ⊂ moduleSupportSet B S hS X F →
      HasIntegralIdealFiltration B S hS X G) :
    HasIntegralIdealFiltration B S hS X F := by
  have _ : Fact (HasEtaleLocalProperty B S hS X.1
    (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) := ⟨hX.2.2⟩
  have hT : IsClosed (moduleSupportSet B S hS X F) := isClosed_moduleSupportSet B S hS X F hF
  let J := reducedIdealSheaf B S hS X _ hT
  have hJq : J.toSheafOfModules.IsQuasicoherentOnSite :=
    isQuasicoherentOnSite_reducedIdealSheaf B S hS X _ hT
  obtain ⟨n, hn⟩ := (exists_idealPowSmul_eq_bot_iff_supportOfSheaf_subset_idealZeroLocus B S hS
    X hX F hF J hJq).2 (idealZeroLocus_reducedIdealSheaf B S hS X _ hT).ge
  have hcoh (k) : IsCoherent B S hS X.1 X.2 (idealPowModule J k F) :=
    isCoherent_idealPowModule_of_isQuasicoherentOnSite B S hS X.1 X.2 J k F hF hJq
  have chain (m : ℕ) : ∀ k, k + m = n →
      HasIntegralIdealFiltration B S hS X (idealPowModule J (k + 1) F) := by
    induction m with
    | zero =>
      intro k hk
      let _ : Abelian (Modules.{u, u} B S hS X.1 X.2) := spaceModulesAbelian B S hS X
      have hbot : idealPowSubmodule J (k + 1) F = ⊥ :=
        eq_bot_iff.2 ((idealPowSubmodule_antitone J F (hk.ge.trans k.le_succ)).trans hn.le)
      exact ⟨Splice.Filtration.ofIsZero
        (SheafOfModules.Submodule.isZero_toSheafOfModules_of_eq_bot hbot)⟩
    | succ m ih =>
      intro k hk
      exact hasIntegralIdealFiltration_of_mono_of_le_annihilatorIdealSheaf B S hS X hX _ hT
        hirr IH (idealPowModuleSuccHom J (k + 1) F) (hcoh _)
        (ih (k + 1) ((Nat.succ_add_eq_add_succ k m).trans hk)) (hcoh _)
        (supportOfSheaf_toSheaf_subset_of_mono B S hS X (idealPowModuleι J (k + 1) F))
        (le_annihilatorIdealSheaf_cokernel_idealPowModuleSuccHom B S hS X J F (k + 1))
  exact hasIntegralIdealFiltration_of_mono_of_le_annihilatorIdealSheaf B S hS X hX _ hT
    hirr IH (idealPowModuleι J 1 F) (hcoh _) (chain n 0 n.zero_add) hF le_rfl
    (le_annihilatorIdealSheaf_cokernel_idealPowModuleι_one B S hS X J F)

/-- Let `X` be Noetherian. Let the support of the coherent module `F` be the union of two closed
subsets, neither of which contains it. If every coherent module with support strictly smaller than
that of `F` has the filtration, then so has `F`. -/
theorem hasIntegralIdealFiltration_of_not_isPreirreducible
    (X : AlgebraicSpaces B S hS) (hX : IsNoetherian B S hS X.1)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : IsCoherent B S hS X.1 X.2 F)
    (hirr : ¬ IsPreirreducible (moduleSupportSet B S hS X F))
    (IH : ∀ G : Modules.{u, u} B S hS X.1 X.2, IsCoherent B S hS X.1 X.2 G →
      moduleSupportSet B S hS X G ⊂ moduleSupportSet B S hS X F →
      HasIntegralIdealFiltration B S hS X G) :
    HasIntegralIdealFiltration B S hS X F := by
  let _ : Abelian (Modules.{u, u} B S hS X.1 X.2) := spaceModulesAbelian B S hS X
  simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at hirr
  obtain ⟨z₁, z₂, hz₁, hz₂, hcover, hn₁, hn₂⟩ := hirr
  have hF' := isClosed_moduleSupportSet B S hS X F hF
  obtain ⟨G', G, i, p, hip, hSE, hG', hG, hsupp', hsupp⟩ :=
    exists_shortExact_coherent_supportOfSheaf_subset B S hS X hX F hF
      (moduleSupportSet B S hS X F ∩ z₁) (moduleSupportSet B S hS X F ∩ z₂)
      (hF'.inter hz₁) (hF'.inter hz₂)
      (by rw [← Set.inter_union_distrib_left]; exact (Set.inter_eq_left.2 hcover).symm)
  have := hSE.mono_f
  exact hasIntegralIdealFiltration_of_mono B S hS X i
    (IH G' hG' (hsupp'.trans_ssubset (Set.inter_ssubset_left_iff.2 hn₂))) p hip hSE.gIsCokernel
    (IH G hG (hsupp.trans_ssubset (Set.inter_ssubset_left_iff.2 hn₁)))

/-- Every coherent module on a Noetherian algebraic space has the filtration. -/
theorem hasIntegralIdealFiltration_of_isCoherent
    (X : AlgebraicSpaces B S hS) (hX : IsNoetherian B S hS X.1)
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : IsCoherent B S hS X.1 X.2 M) :
    HasIntegralIdealFiltration B S hS X M := by
  let _ : Abelian (Modules.{u, u} B S hS X.1 X.2) := spaceModulesAbelian B S hS X
  have _ : TopologicalSpace.NoetherianSpace (points B S hS X.1) :=
    noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian B S hS X.1 X.2 hX.1 hX.2.2
  suffices key : ∀ (T : TopologicalSpace.Closeds (points B S hS X.1))
      (F : Modules.{u, u} B S hS X.1 X.2), IsCoherent B S hS X.1 X.2 F →
      moduleSupportSet B S hS X F = T → HasIntegralIdealFiltration B S hS X F from
    key ⟨moduleSupportSet B S hS X M, isClosed_moduleSupportSet B S hS X M hM⟩ M hM rfl
  intro T
  induction T using WellFoundedLT.induction with | ind T IH =>
  intro F hF hFT
  have step (G : Modules.{u, u} B S hS X.1 X.2) (hG : IsCoherent B S hS X.1 X.2 G)
      (hGF : moduleSupportSet B S hS X G ⊂ moduleSupportSet B S hS X F) :
      HasIntegralIdealFiltration B S hS X G :=
    IH ⟨moduleSupportSet B S hS X G, isClosed_moduleSupportSet B S hS X G hG⟩
      (SetLike.coe_ssubset_coe.1 (hGF.trans_eq hFT)) G hG rfl
  rcases Set.eq_empty_or_nonempty (moduleSupportSet B S hS X F) with hempty | hne
  · exact ⟨Splice.Filtration.ofIsZero (isZero_of_supportOfSheaf_eq_empty B S hS X F hempty)⟩
  by_cases hpre : IsPreirreducible (moduleSupportSet B S hS X F)
  · exact hasIntegralIdealFiltration_of_isIrreducible B S hS X hX F hF ⟨hne, hpre⟩ step
  · exact hasIntegralIdealFiltration_of_not_isPreirreducible B S hS X hX F hF hpre step

/-- Let `X` be a Noetherian algebraic space and `M` a coherent module on `X`. There is a filtration
`0 = M₀ ≤ M₁ ≤ … ≤ M_n = M` by coherent submodules such that `M_j / M_{j-1}` is the direct image
`i_* I` of a quasi-coherent sheaf of ideals `I` of `𝒪_Z`, for a reduced closed subspace `i : Z ⟶ X`
with irreducible `|Z|`. -/
@[stacks 07UR]
theorem hasIdealDevissage_of_isCoherent
    (X : AlgebraicSpaces B S hS) (noeth : IsNoetherian B S hS X.1)
    (M : Modules.{u, u} B S hS X.1 X.2) (coh : IsCoherent B S hS X.1 X.2 M) :
    HasIdealDevissage B S hS X M :=
  hasIdealDevissage_of_hasIntegralIdealFiltration B S hS X M
    (hasIntegralIdealFiltration_of_isCoherent B S hS X noeth M coh)

end AlgebraicGeometry.Space

end
