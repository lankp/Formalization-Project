/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/DivisorFirstDifference.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.Divisors.IdealSheafSequence.Basic
public import SchemeTheory.Divisors.InvertibleSheaf
public import SchemeTheory.MorphismsOfSchemes.FiniteType.NoetherianSource
public import SchemeTheory.Varieties.NumericalIntersections.DivisorDifference

/-!
# The intersection number and effective Cartier divisors

Let `X` be a scheme proper over a field, let `Z` be a closed subscheme and let `𝓛_1, …, 𝓛_{d+1}` be
invertible `𝒪_X`-modules. If `D ⊆ Z` is an effective Cartier divisor with `𝓛_1|_Z ≅ 𝒪_Z(D)`, then
`(𝓛_1 ⋯ 𝓛_{d+1} · Z) = (𝓛_2 ⋯ 𝓛_{d+1} · D)`. The sequence `0 ⟶ 𝒪_Z(-D) ⟶ 𝒪_Z ⟶ 𝒪_D ⟶ 0`, twisted by
the other modules, gives the first difference of the Euler characteristics.

## Main definitions

* `AlgebraicGeometry.twistedSheafCongrIso`: twists with equal exponents are isomorphic.
* `AlgebraicGeometry.twistedSheafConsZeroIso`: a factor with exponent zero can be dropped from a
  twist.
* `AlgebraicGeometry.twistedSheafNegativeTwistConsZeroIso`: a twist of `𝒪_Z(-D)` as a twist of `𝒪_Z`
  with first exponent `-1`.

## Main results

* `AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible`: an invertible module on a proper
  scheme over a field is coherent.
* `AlgebraicGeometry.eulerCharacteristic_twistedSheaf_unit_sub_eq_of_isEffectiveCartierDivisor`: the
  first difference of the Euler characteristics on `Z` is the Euler characteristic on `D`.
* `AlgebraicGeometry.intersectionNumber_eq_of_isEffectiveCartierDivisor`: the intersection number
  with `Z` is that with `D`.

## References

* [Stacks Project, Tag 0BEU](https://stacks.math.columbia.edu/tag/0BEU)
* [Stacks Project, Tag 0C6K](https://stacks.math.columbia.edu/tag/0C6K)
* [Stacks Project, Tag 01WX](https://stacks.math.columbia.edu/tag/01WX)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

open DCAG.SheafOfModules.Invertible
open DCAG.Divisors

/-! ### Generic comparisons of twists -/

section Twists

variable {X : Scheme.{u}} {r : ℕ}

/-- The isomorphism between the twists of a module `ℱ` with two equal exponent vectors. -/
def twistedSheafCongrIso (F : X.Modules) (L : Fin r → X.Modules)
    [∀ t, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L t)] {n₁ n₂ : Fin r → ℤ}
    (h : n₁ = n₂) : twistedSheaf F L n₁ ≅ twistedSheaf F L n₂ :=
  twistListCongrIso L (List.finRange r) (fun t _ ↦ by rw [h]) F

/-- The successive twists of a module by `𝓜_0, …, 𝓜_r` with exponents `a, e_1, …, e_r` along the
indices `t + 1`, for `t` in a list `l`, are the successive twists by `𝓜_1, …, 𝓜_r` with exponents
`e_1, …, e_r` along `l`. -/
theorem twistList_map_succ (M : Fin (r + 1) → X.Modules)
    [∀ t, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M t)] (a : ℤ)
    (e : Fin r → ℤ) :
    ∀ (l : List (Fin r)) (G : X.Modules),
      twistList M (Fin.cons a e) (l.map Fin.succ) G = twistList (fun t ↦ M t.succ) e l G := by
  intro l
  induction l with
  | nil => intro G; rfl
  | cons t ts ih => intro G; exact ih _

/-- A module with exponent zero can be left out of a twist. For a family `𝓜_0, …, 𝓜_r` of invertible
modules this is the isomorphism

`ℱ ⊗ 𝓜_0^{⊗ 0} ⊗ 𝓜_1^{⊗ e_1} ⊗ ⋯ ⊗ 𝓜_r^{⊗ e_r} ≅ ℱ ⊗ 𝓜_1^{⊗ e_1} ⊗ ⋯ ⊗ 𝓜_r^{⊗ e_r}`. -/
def twistedSheafConsZeroIso (F : X.Modules) (M : Fin (r + 1) → X.Modules)
    [∀ t, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M t)] (e : Fin r → ℤ) :
    twistedSheaf F M (Fin.cons 0 e) ≅ twistedSheaf F (fun t ↦ M t.succ) e :=
  have key : twistedSheaf F M (Fin.cons 0 e) =
      twistedSheaf (twistList M (Fin.cons (0 : ℤ) e) [(0 : Fin (r + 1))] F)
        (fun t ↦ M t.succ) e := by
    change twistList M (Fin.cons 0 e) (List.finRange (r + 1)) F = _
    rw [List.finRange_succ]
    exact twistList_map_succ M 0 e (List.finRange r) _
  eqToIso key ≪≫
    twistedSheafIsoOfIso (fun t ↦ M t.succ)
      (twistListCongrIso M [(0 : Fin (r + 1))] (fun t ht ↦ by
          simp only [List.mem_singleton] at ht
          subst ht
          simp) F ≪≫
        twistListZeroIso M [(0 : Fin (r + 1))] F) e

/-- An invertible module on a proper scheme over a field is coherent. -/
theorem SheafOfModules.isCoherent_of_isInvertible (k : Type u) [Field k]
    (f : X ⟶ Spec (.of k)) [IsProper f] (A : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] :
    _root_.SheafOfModules.IsCoherent A :=
  have h1 : _root_.SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
    DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k f
  have h2 : _root_.SheafOfModules.IsCoherent
      ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.toRingedSpace.presheaf,
        X.toRingedSpace.IsSheaf⟩).obj ((SheafOfModules.unit X.ringCatSheaf))).obj (A)) :
          X.Modules) :=
    @SheafOfModules.isCoherent_tensorSheaf_of_isInvertible X _ A h1 ‹_›
  @DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso _ _ X.ringCatSheaf A _
    (SheafOfModules.tensorSheafUnitLeftIso X.toRingedSpace A).symm h2

end Twists

/-! ### The ideal sheaf of the divisor as a negative first exponent -/

/-- Let `D ⊆ Z` be an effective Cartier divisor and let `𝓛_1, …, 𝓛_{d+1}` be invertible
`𝒪_Z`-modules with `𝓛_1 ≅ 𝒪_Z(D)`. This is the isomorphism

`𝒪_Z(-D) ⊗ 𝓛_1^{⊗ 0} ⊗ 𝓛_2^{⊗ e_2} ⊗ ⋯ ≅ 𝒪_Z ⊗ 𝓛_1^{⊗ -1} ⊗ 𝓛_2^{⊗ e_2} ⊗ ⋯`,

which comes from `𝒪_Z(-D) ⊗ 𝒪_Z(D) ≅ 𝒪_Z` ([Stacks, Tag 01WX]). See also [EGA, IV 21.2.8]. -/
def twistedSheafNegativeTwistConsZeroIso {Z : Scheme.{u}} {d : ℕ} (Dv : Z.IdealSheafData)
    [hDv : IsEffectiveCartierDivisor Dv] (L : Fin (d + 1) → Z.Modules)
    [∀ t, DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 (L t)]
    (hL : L 0 ≅ (invertibleSheaf Dv : Z.Modules)) (e : Fin d → ℤ) :
    twistedSheaf (negativeTwist Dv : Z.Modules) L (Fin.cons 0 e) ≅
      twistedSheaf (SheafOfModules.unit Z.ringCatSheaf) L (Fin.cons (-1) e) :=
  have hupd : Function.update (Fin.cons (-1 : ℤ) e : Fin (d + 1) → ℤ) 0
      ((Fin.cons (-1 : ℤ) e : Fin (d + 1) → ℤ) 0 + 1) = Fin.cons 0 e := by
    refine funext fun t ↦ ?_
    refine Fin.cases ?_ (fun l ↦ ?_) t
    · simp
    · simp
  have hNL : ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨Z.presheaf,
      Presheaf.isSheaf_of_isSheaf_comp _ (Z.presheaf) (forget₂ CommRingCat RingCat)
        (Z.ringCatSheaf.2)⟩).obj ((negativeTwist Dv))).obj ((L 0))) : Z.Modules) ≅
      (SheafOfModules.unit Z.ringCatSheaf : Z.Modules) :=
    tensorProductIso Z.presheaf Z.ringCatSheaf.2 (Iso.refl _) hL ≪≫ invertibleSheafPairing' Dv
  twistedSheafCongrIso _ L hupd.symm ≪≫
    twistedSheafUpdateIso (negativeTwist Dv : Z.Modules) L (Fin.cons (-1) e) 0 ≪≫
    (twistedSheafTensorIso L (negativeTwist Dv : Z.Modules) (Fin.cons (-1) e) 0).symm ≪≫
    twistedSheafIsoOfIso L hNL (Fin.cons (-1) e)

/-! ### The first-difference relation -/

section Difference

variable (k : Type u) [Field k] {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  (i : Z ⟶ X) [IsClosedImmersion i] {d : ℕ} (L : Fin (d + 1) → X.Modules)
  [∀ t, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L t)]
  (Dv : Z.IdealSheafData) [hDv : IsEffectiveCartierDivisor Dv]

/-- `χ(X, i_* 𝒪_Z(-D) ⊗ 𝓛_2^{⊗ e_2} ⊗ ⋯) = χ(Z, 𝓛_1^{⊗ -1} ⊗ 𝓛_2^{⊗ e_2} ⊗ ⋯|_Z)` for an effective
Cartier divisor `D ⊆ Z` with `𝓛_1|_Z ≅ 𝒪_Z(D)`. -/
private theorem eulerCharacteristic_twistedSheaf_pushforward_negativeTwist
    (hL : (Scheme.Modules.pullback i).obj (L 0) ≅ (invertibleSheaf Dv : Z.Modules))
    (e : Fin d → ℤ)
    (h₁ : _root_.SheafOfModules.IsCoherent (twistedSheaf
      ((Scheme.Modules.pushforward i).obj (negativeTwist Dv : Z.Modules)) L (Fin.cons 0 e)))
    (h₂ : _root_.SheafOfModules.IsCoherent (twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
      (fun t ↦ (Scheme.Modules.pullback i).obj (L t)) (Fin.cons (-1) e))) :
    @eulerCharacteristic k _ X f _ (twistedSheaf
        ((Scheme.Modules.pushforward i).obj (negativeTwist Dv : Z.Modules)) L (Fin.cons 0 e)) h₁ =
      @eulerCharacteristic k _ Z (i ≫ f) _ (twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
        (fun t ↦ (Scheme.Modules.pullback i).obj (L t)) (Fin.cons (-1) e)) h₂ := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hinv (t) : DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2
      ((Scheme.Modules.pullback i).obj (L t)) := SheafOfModules.isInvertible_pullback i (L t)
  have hN : _root_.SheafOfModules.IsCoherent (negativeTwist Dv : Z.Modules) :=
    @SheafOfModules.isCoherent_of_isInvertible Z k _ (i ≫ f) _ _ hDv
  have hNe : _root_.SheafOfModules.IsCoherent (twistedSheaf (negativeTwist Dv : Z.Modules)
      (fun t ↦ (Scheme.Modules.pullback i).obj (L t)) (Fin.cons 0 e)) :=
    @twistedSheaf_isCoherent Z (d + 1) _ _ hinv hN _
  exact (@eulerCharacteristic_twistedSheaf_pushforward_of_isClosedImmersion k _ Z X i f _ _ _
      (d + 1) L _ hinv (negativeTwist Dv) (Fin.cons 0 e) h₁ hNe).trans
    (@eulerCharacteristic_eq_of_iso k _ Z (i ≫ f) _ _ _ hNe h₂
      (@twistedSheafNegativeTwistConsZeroIso Z d Dv hDv
        (fun t ↦ (Scheme.Modules.pullback i).obj (L t)) hinv hL e))

omit hDv in
/-- `χ(X, i_* 𝒪_D ⊗ 𝓛_2^{⊗ e_2} ⊗ ⋯) = χ(D, 𝓛_2^{⊗ e_2} ⊗ ⋯|_D)` for a closed subscheme `D ⊆ Z`. -/
private theorem eulerCharacteristic_twistedSheaf_pushforward_pushforward_unit (e : Fin d → ℤ)
    (h₁ : _root_.SheafOfModules.IsCoherent (twistedSheaf ((Scheme.Modules.pushforward i).obj
      ((Scheme.Modules.pushforward Dv.subschemeι).obj
        (SheafOfModules.unit Dv.subscheme.ringCatSheaf))) L (Fin.cons 0 e)))
    (h₂ : _root_.SheafOfModules.IsCoherent (twistedSheaf
      (SheafOfModules.unit Dv.subscheme.ringCatSheaf)
      (fun t : Fin d ↦ (Scheme.Modules.pullback (Dv.subschemeι ≫ i)).obj (L t.succ)) e)) :
    @eulerCharacteristic k _ X f _ (twistedSheaf ((Scheme.Modules.pushforward i).obj
        ((Scheme.Modules.pushforward Dv.subschemeι).obj
          (SheafOfModules.unit Dv.subscheme.ringCatSheaf))) L (Fin.cons 0 e)) h₁ =
      @eulerCharacteristic k _ Dv.subscheme ((Dv.subschemeι ≫ i) ≫ f) _
        (twistedSheaf (SheafOfModules.unit Dv.subscheme.ringCatSheaf)
          (fun t : Fin d ↦ (Scheme.Modules.pullback (Dv.subschemeι ≫ i)).obj (L t.succ)) e) h₂ := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hinv (t) : DCAG.SheafOfModules.IsInvertible Dv.subscheme.presheaf Dv.subscheme.ringCatSheaf.2
      ((Scheme.Modules.pullback (Dv.subschemeι ≫ i)).obj (L t)) :=
    SheafOfModules.isInvertible_pullback _ (L t)
  have hO : _root_.SheafOfModules.IsCoherent
      (SheafOfModules.unit Dv.subscheme.ringCatSheaf : Dv.subscheme.Modules) :=
    DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k ((Dv.subschemeι ≫ i) ≫ f)
  have hP : _root_.SheafOfModules.IsCoherent (twistedSheaf
      ((Scheme.Modules.pushforward (Dv.subschemeι ≫ i)).obj
        (SheafOfModules.unit Dv.subscheme.ringCatSheaf)) L (Fin.cons 0 e)) :=
    @twistedSheaf_isCoherent X (d + 1) _ L _
      (@isCoherent_pushforward_of_isClosedImmersion Dv.subscheme X (Dv.subschemeι ≫ i) _ _ _ hO) _
  have hD := isCoherent_twistedSheafUnitPullback k f (Dv.subschemeι ≫ i) L (Fin.cons 0 e)
  exact (@eulerCharacteristic_eq_of_iso k _ X f _ _ _ h₁ hP
      (twistedSheafIsoOfIso L ((Scheme.Modules.pushforwardComp Dv.subschemeι i).app _) _)).trans <|
    (@eulerCharacteristic_twistedSheaf_pushforward_of_isClosedImmersion k _ Dv.subscheme X
      (Dv.subschemeι ≫ i) f _ _ _ (d + 1) L _ hinv _ _ hP hD).trans
    (@eulerCharacteristic_eq_of_iso k _ Dv.subscheme ((Dv.subschemeι ≫ i) ≫ f) _ _ _ hD h₂
      (@twistedSheafConsZeroIso Dv.subscheme d _ _ hinv e))

end Difference

/-- The first-difference relation of [Stacks, Tag 0BEU]. Let `Z` be a closed subscheme of a scheme
`X` proper over a field, let `𝓛_1, …, 𝓛_{d+1}` be invertible `𝒪_X`-modules and let `D ⊆ Z` be an
effective Cartier divisor with `𝓛_1|_Z ≅ 𝒪_Z(D)`. Then for every `S ⊆ {2, …, d + 1}`, with
`𝓛_S = ⨂_{t ∈ S} 𝓛_t`,

`χ(Z, 𝓛_S|_Z) - χ(Z, 𝓛_1^{⊗ -1} ⊗ 𝓛_S|_Z) = χ(D, 𝓛_S|_D)`. -/
theorem eulerCharacteristic_twistedSheaf_unit_sub_eq_of_isEffectiveCartierDivisor
    (k : Type u) [Field k] {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (i : Z ⟶ X) [IsClosedImmersion i] (d : ℕ) (L : Fin (d + 1) → X.Modules)
    [∀ t, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L t)]
    (Dv : Z.IdealSheafData) [hDv : IsEffectiveCartierDivisor Dv]
    (hL : (Scheme.Modules.pullback i).obj (L 0) ≅ (invertibleSheaf Dv : Z.Modules))
    (S : Finset (Fin d)) :
    (@eulerCharacteristic k _ Z (i ≫ f) inferInstance
        (twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
          (fun t ↦ (Scheme.Modules.pullback i).obj (L t))
          (Fin.cons 0 fun t ↦ if t ∈ S then 1 else 0))
        (isCoherent_twistedSheafUnitPullback k f i L
          (Fin.cons 0 fun t ↦ if t ∈ S then 1 else 0)) : ℤ) -
      (@eulerCharacteristic k _ Z (i ≫ f) inferInstance
        (twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
          (fun t ↦ (Scheme.Modules.pullback i).obj (L t))
          (Fin.cons (-1) fun t ↦ if t ∈ S then 1 else 0))
        (isCoherent_twistedSheafUnitPullback k f i L
          (Fin.cons (-1) fun t ↦ if t ∈ S then 1 else 0)) : ℤ) =
    (@eulerCharacteristic k _ Dv.subscheme ((Dv.subschemeι ≫ i) ≫ f) inferInstance
      (twistedSheaf (SheafOfModules.unit Dv.subscheme.ringCatSheaf)
        (fun t : Fin d ↦ (Scheme.Modules.pullback (Dv.subschemeι ≫ i)).obj (L t.succ))
        (fun t ↦ if t ∈ S then 1 else 0))
      (isCoherent_twistedSheafUnitPullback k f (Dv.subschemeι ≫ i)
        (fun t : Fin d ↦ L t.succ) fun t ↦ if t ∈ S then 1 else 0) : ℤ) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hinv (t) : DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2
      ((Scheme.Modules.pullback i).obj (L t)) := SheafOfModules.isInvertible_pullback i (L t)
  obtain ⟨w, hD⟩ := DCAG.IdealSheafSequence.divisorIdeal_shortExact Dv
  have hT := ShortComplex.ShortExact.map_of_exact (S := ShortComplex.mk (C := Z.Modules)
    (DCAG.IdealSheafSequence.divisorIdealMap Dv) (DCAG.IdealSheafSequence.divisorQuotientMap Dv) w)
    hD (Scheme.Modules.pushforward i)
  have hOZ : _root_.SheafOfModules.IsCoherent (SheafOfModules.unit Z.ringCatSheaf : Z.Modules) :=
    DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (i ≫ f)
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  have hOD : _root_.SheafOfModules.IsCoherent
      (SheafOfModules.unit Dv.subscheme.ringCatSheaf : Dv.subscheme.Modules) :=
    DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k ((Dv.subschemeι ≫ i) ≫ f)
  have h₁ := @isCoherent_pushforward_of_isClosedImmersion Z X i _ _ _
    (@SheafOfModules.isCoherent_of_isInvertible Z k _ (i ≫ f) _ _ hDv)
  have h₂ := @isCoherent_pushforward_of_isClosedImmersion Z X i _ _ _ hOZ
  have h₃ := @isCoherent_pushforward_of_isClosedImmersion Z X i _ _ _
    (@isCoherent_pushforward_of_isClosedImmersion Dv.subscheme Z Dv.subschemeι _ _ _ hOD)
  have hadd := eulerCharacteristic_twistedSheaf_add_of_shortExact k f L hT h₁ h₂ h₃
    (Fin.cons 0 fun t ↦ if t ∈ S then (1 : ℤ) else 0)
  have hmid := @eulerCharacteristic_twistedSheaf_pushforward_of_isClosedImmersion k _ Z X i f _ _ _
    (d + 1) L _ hinv (SheafOfModules.unit Z.ringCatSheaf) _
    (@twistedSheaf_isCoherent X (d + 1) _ L _ h₂ _)
    (isCoherent_twistedSheafUnitPullback k f i L
      (Fin.cons 0 fun t ↦ if t ∈ S then (1 : ℤ) else 0))
  exact sub_eq_iff_eq_add'.mpr (hmid.symm.trans (hadd.trans (congrArg₂ (· + ·)
    (eulerCharacteristic_twistedSheaf_pushforward_negativeTwist k f i L Dv hL _ _ _)
    (eulerCharacteristic_twistedSheaf_pushforward_pushforward_unit k f i L Dv _ _ _))))

/-! ### Intersection with an effective Cartier divisor -/

/-- **[Stacks, Tag 0BEU]** Let `X` be a scheme proper over a field, let `Z` be a closed subscheme of
dimension at most `d + 1` and let `𝓛_1, …, 𝓛_{d+1}` be invertible `𝒪_X`-modules. Let `D ⊆ Z` be an
effective Cartier divisor of dimension at most `d` with `𝓛_1|_Z ≅ 𝒪_Z(D)`. Then `(𝓛_1 ⋯ 𝓛_{d+1} · Z)
= (𝓛_2 ⋯ 𝓛_{d+1} · D)`. -/
@[stacks 0BEU "taking the divisor's dimension bound as an argument"]
theorem intersectionNumber_eq_of_isEffectiveCartierDivisor
    (k : Type u) [Field k] {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (i : Z ⟶ X) [IsClosedImmersion i] (d : ℕ)
    (hd : topologicalKrullDim Z ≤ (d + 1 : ℕ)) (L : Fin (d + 1) → X.Modules)
    [∀ t, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L t)]
    (Dv : Z.IdealSheafData) [hDv : IsEffectiveCartierDivisor Dv]
    (hdD : topologicalKrullDim Dv.subscheme ≤ d)
    (hL : (Scheme.Modules.pullback i).obj (L 0) ≅ (invertibleSheaf Dv : Z.Modules)) :
    intersectionNumber k f i (d + 1) hd L =
      intersectionNumber k f (Dv.subschemeι ≫ i) d hdD fun t : Fin d ↦ L t.succ :=
  intersectionNumber_eq_of_sub_eulerCharacteristic_eq k f i (Dv.subschemeι ≫ i) d hd hdD L fun S ↦
    eulerCharacteristic_twistedSheaf_unit_sub_eq_of_isEffectiveCartierDivisor k f i d L Dv hL S

end AlgebraicGeometry
