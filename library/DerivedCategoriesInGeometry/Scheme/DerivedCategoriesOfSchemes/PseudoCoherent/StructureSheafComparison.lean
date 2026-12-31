/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/StructureSheafComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.BaseLocalization
import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.AffinePairStructureSheaf

/-!
# Relative pseudo-coherence of the structure sheaf

Let `f : X ⟶ S` be locally of finite type. The sheaf `𝒪_X` is `m`-pseudo-coherent relative to `S` if
and only if, for all affine opens `U ⊆ f⁻¹(V)`, the ring `Γ(X, U)` is `m`-pseudo-coherent relative
to `Γ(S, V)`; and this holds as soon as it holds for some affine open coverings. So `f` is
pseudo-coherent if and only if it is locally of finite type and `𝒪_X` is pseudo-coherent relative to
`S`.

## Main definitions

* `AlgebraicGeometry.SectionsRelativelyPseudoCoherentFrom`

## Main results

* `AlgebraicGeometry.affinePairComparison_structureSheaf`
* `AlgebraicGeometry.relativeStructureSheafComparison`
* `AlgebraicGeometry.pseudoCoherent_iff_isModulePseudoCoherent`

## References

* [Stacks Project, Tag 0679](https://stacks.math.columbia.edu/tag/0679)
* [Stacks Project, Tag 067D](https://stacks.math.columbia.edu/tag/067D)
* [Stacks Project, Tag 067Y](https://stacks.math.columbia.edu/tag/067Y)
* [Stacks Project, Tag 09UI](https://stacks.math.columbia.edu/tag/09UI)
* [Stacks Project, Tag 09UJ](https://stacks.math.columbia.edu/tag/09UJ)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- For affine opens `U ⊆ f⁻¹(V)`, the ring `Γ(X, U)` is `m`-pseudo-coherent relative to `Γ(S, V)`.
-/
public abbrev SectionsRelativelyPseudoCoherentFrom [LocallyOfFiniteType f] (m : ℤ)
    (U : X.Opens) (hU : IsAffineOpen U) (V : S.Opens) (hV : IsAffineOpen V)
    (e : U ≤ f ⁻¹ᵁ V) : Prop :=
  letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
  letI : Algebra.FiniteType Γ(S, V) Γ(X, U) := algebraFiniteType_appLE f U hU V hV e
  PseudoCoherence.IsModuleRelativelyPseudoCoherentFrom (R := Γ(S, V)) (A := Γ(X, U)) Γ(X, U) m

/-! ### Transport along an equality of opens

The affineness hypothesis and the compatibility of the pair are propositions, so replacing one of
the two opens by an equal one changes nothing. -/

/-- The condition for `(U, V)` depends on `V` only as an open. -/
public theorem sectionsRelativelyPseudoCoherentFrom_congr_target [LocallyOfFiniteType f] (m : ℤ)
    {U : X.Opens} (hU : IsAffineOpen U)
    {V₁ V₂ : S.Opens} (hV : V₁ = V₂) (hV₁ : IsAffineOpen V₁) (hV₂ : IsAffineOpen V₂)
    (e₁ : U ≤ f ⁻¹ᵁ V₁) (e₂ : U ≤ f ⁻¹ᵁ V₂)
    (h : SectionsRelativelyPseudoCoherentFrom f m U hU V₁ hV₁ e₁) :
    SectionsRelativelyPseudoCoherentFrom f m U hU V₂ hV₂ e₂ := by
  subst hV
  exact h

/-! ### Shrinking the source to a standard open, with the target fixed -/

/-- Algebras given by ring maps `g`, `h` and `g ≫ h` form a scalar tower. -/
private theorem isScalarTower_toAlgebra {R A B : CommRingCat} (g : R ⟶ A) (h : A ⟶ B)
    (k : R ⟶ B) (H : g ≫ h = k) :
    letI := g.hom.toAlgebra
    letI := h.hom.toAlgebra
    letI := k.hom.toAlgebra
    IsScalarTower R A B := by
  let := g.hom.toAlgebra
  let := h.hom.toAlgebra
  let := k.hom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq' (by subst H; rfl)

/-- The condition for `(U, V)` passes to the standard open of `U` given by an element of `Γ(S, V)`.
-/
public theorem sectionsRelativelyPseudoCoherentFrom_basicOpen_appLE [LocallyOfFiniteType f]
    (m : ℤ) {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens} (hV : IsAffineOpen V)
    (e : U ≤ f ⁻¹ᵁ V) (c : Γ(S, V))
    {W : X.Opens} (hWeq : W = X.basicOpen (f.appLE V U e c)) (hW : IsAffineOpen W)
    (eW : W ≤ f ⁻¹ᵁ V)
    (h : SectionsRelativelyPseudoCoherentFrom f m U hU V hV e) :
    SectionsRelativelyPseudoCoherentFrom f m W hW V hV eW := by
  subst hWeq
  let algU : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
  let hFTU : Algebra.FiniteType Γ(S, V) Γ(X, U) := algebraFiniteType_appLE f U hU V hV e
  let algW : Algebra Γ(S, V) Γ(X, X.basicOpen (f.appLE V U e c)) :=
    (f.appLE V _ eW).hom.toAlgebra
  let hloc : IsLocalization.Away (f.appLE V U e c) Γ(X, X.basicOpen (f.appLE V U e c)) :=
    hU.isLocalization_basicOpen _
  let hone : IsLocalization.Away (1 : Γ(S, V)) Γ(S, V) :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one Function.bijective_id
  have htow : IsScalarTower Γ(S, V) Γ(X, U) Γ(X, X.basicOpen (f.appLE V U e c)) :=
    isScalarTower_toAlgebra _ _ _ (by simp)
  exact PseudoCoherence.moduleRelativelyPseudoCoherentFrom_localizationAway
    (R := Γ(S, V)) (Rs := Γ(S, V)) (A := Γ(X, U))
    (Aa := Γ(X, X.basicOpen (f.appLE V U e c))) (1 : Γ(S, V)) (f.appLE V U e c) m h

/-! ### Shrinking the target to a standard open -/

/-- The condition for `(U, V)` passes to a standard open of `V` that contains the image of `U`. -/
public theorem sectionsRelativelyPseudoCoherentFrom_basicOpen_target [LocallyOfFiniteType f]
    (m : ℤ) {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens} (hV : IsAffineOpen V)
    (e : U ≤ f ⁻¹ᵁ V) (c : Γ(S, V))
    {V' : S.Opens} (hV'eq : V' = S.basicOpen c) (hV' : IsAffineOpen V')
    (e' : U ≤ f ⁻¹ᵁ V')
    (h : SectionsRelativelyPseudoCoherentFrom f m U hU V hV e) :
    SectionsRelativelyPseudoCoherentFrom f m U hU V' hV' e' := by
  subst hV'eq
  let algU : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
  let algU' : Algebra Γ(S, S.basicOpen c) Γ(X, U) := (f.appLE _ U e').hom.toAlgebra
  let hFTU' : Algebra.FiniteType Γ(S, S.basicOpen c) Γ(X, U) :=
    algebraFiniteType_appLE f U hU _ hV' e'
  let hloc : IsLocalization.Away c Γ(S, S.basicOpen c) := hV.isLocalization_basicOpen c
  have htow : IsScalarTower Γ(S, V) Γ(S, S.basicOpen c) Γ(X, U) :=
    isScalarTower_toAlgebra _ _ _ (by simp)
  exact (PseudoCoherence.moduleRelativelyPseudoCoherent_iff_baseLocalizationAway
    (R := Γ(S, V)) (Rs := Γ(S, S.basicOpen c)) (B := Γ(X, U)) c Γ(X, U) m).1.mpr h

/-! ### Growing the target back and shrinking the source -/

/-- If the condition holds for `(W, V')`, where `V'` is a standard open of `V`, then it holds for
`(U', V)` for every standard open `U'` of `W`. -/
public theorem sectionsRelativelyPseudoCoherentFrom_of_basicOpen_target [LocallyOfFiniteType f]
    (m : ℤ) {W : X.Opens} (hW : IsAffineOpen W) {V : S.Opens} (hV : IsAffineOpen V) (b : Γ(S, V))
    {V' : S.Opens} (hV'eq : V' = S.basicOpen b) (hV' : IsAffineOpen V')
    (eW' : W ≤ f ⁻¹ᵁ V') (eW : W ≤ f ⁻¹ᵁ V) (p : Γ(X, W))
    {U' : X.Opens} (hU'eq : U' = X.basicOpen p) (hU' : IsAffineOpen U') (e' : U' ≤ f ⁻¹ᵁ V)
    (h : SectionsRelativelyPseudoCoherentFrom f m W hW V' hV' eW') :
    SectionsRelativelyPseudoCoherentFrom f m U' hU' V hV e' := by
  subst hV'eq
  subst hU'eq
  let algW : Algebra Γ(S, V) Γ(X, W) := (f.appLE V W eW).hom.toAlgebra
  let algW' : Algebra Γ(S, S.basicOpen b) Γ(X, W) := (f.appLE _ W eW').hom.toAlgebra
  let hFTW' : Algebra.FiniteType Γ(S, S.basicOpen b) Γ(X, W) :=
    algebraFiniteType_appLE f W hW _ hV' eW'
  let algU' : Algebra Γ(S, V) Γ(X, X.basicOpen p) := (f.appLE V _ e').hom.toAlgebra
  let hlocb : IsLocalization.Away b Γ(S, S.basicOpen b) := hV.isLocalization_basicOpen b
  let hlocp : IsLocalization.Away p Γ(X, X.basicOpen p) := hW.isLocalization_basicOpen p
  have htowb : IsScalarTower Γ(S, V) Γ(S, S.basicOpen b) Γ(X, W) :=
    isScalarTower_toAlgebra _ _ _ (by simp)
  have htowp : IsScalarTower Γ(S, V) Γ(X, W) Γ(X, X.basicOpen p) :=
    isScalarTower_toAlgebra _ _ _ (by simp)
  exact PseudoCoherence.moduleRelativelyPseudoCoherentFrom_localizationAway
    (R := Γ(S, V)) (Rs := Γ(S, S.basicOpen b)) (A := Γ(X, W))
    (Aa := Γ(X, X.basicOpen p)) b p m h

/-! ### From one pair of the covers to a standard open neighbourhood of a point -/

/-- Let the condition hold for `(U₀, V₀)`, and let `U ⊆ f⁻¹(V)` be affine opens. Every point of
`U ∩ U₀` has a standard open neighbourhood in `U` for which the condition holds over `V`. -/
public theorem exists_basicOpen_sectionsRelativelyPseudoCoherentFrom [LocallyOfFiniteType f]
    (m : ℤ) {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens} (hV : IsAffineOpen V)
    (e : U ≤ f ⁻¹ᵁ V)
    {U₀ : X.Opens} (hU₀ : IsAffineOpen U₀) {V₀ : S.Opens} (hV₀ : IsAffineOpen V₀)
    (e₀ : U₀ ≤ f ⁻¹ᵁ V₀)
    (h : SectionsRelativelyPseudoCoherentFrom f m U₀ hU₀ V₀ hV₀ e₀)
    (u : X) (huU : u ∈ U) (huU₀ : u ∈ U₀) :
    ∃ q : Γ(X, U), u ∈ X.basicOpen q ∧
      SectionsRelativelyPseudoCoherentFrom f m (X.basicOpen q) (hU.basicOpen q) V hV
        ((X.basicOpen_le q).trans e) := by
  obtain ⟨b, c, hbc, hub⟩ := exists_basicOpen_le_affine_inter hV hV₀ (f.base u) ⟨e huU, e₀ huU₀⟩
  have hWeq : X.basicOpen (f.appLE V₀ U₀ e₀ c) = U₀ ⊓ f ⁻¹ᵁ (S.basicOpen c) :=
    Scheme.basicOpen_appLE f U₀ V₀ e₀ c
  have hW : IsAffineOpen (X.basicOpen (f.appLE V₀ U₀ e₀ c)) := hU₀.basicOpen _
  have eWV₀ : X.basicOpen (f.appLE V₀ U₀ e₀ c) ≤ f ⁻¹ᵁ V₀ := (X.basicOpen_le _).trans e₀
  have eWc : X.basicOpen (f.appLE V₀ U₀ e₀ c) ≤ f ⁻¹ᵁ (S.basicOpen c) := hWeq ▸ inf_le_right
  have eWb : X.basicOpen (f.appLE V₀ U₀ e₀ c) ≤ f ⁻¹ᵁ (S.basicOpen b) := hbc ▸ eWc
  have eWV : X.basicOpen (f.appLE V₀ U₀ e₀ c) ≤ f ⁻¹ᵁ V :=
    eWb.trans ((Opens.map f.base).map (homOfLE (S.basicOpen_le b))).le
  have hW₀ := sectionsRelativelyPseudoCoherentFrom_basicOpen_appLE f m hU₀ hV₀ e₀ c rfl hW eWV₀ h
  have hWc := sectionsRelativelyPseudoCoherentFrom_basicOpen_target f m hW hV₀ eWV₀ c rfl
    (hV₀.basicOpen c) eWc hW₀
  have hWb := sectionsRelativelyPseudoCoherentFrom_congr_target f m hW hbc.symm
    (hV₀.basicOpen c) (hV.basicOpen b) eWc eWb hWc
  have huW : u ∈ X.basicOpen (f.appLE V₀ U₀ e₀ c) := by
    rw [hWeq]
    exact ⟨huU₀, hbc ▸ hub⟩
  obtain ⟨p, q, hpq, hup⟩ := exists_basicOpen_le_affine_inter hW hU u ⟨huW, huU⟩
  exact ⟨q, hpq ▸ hup, sectionsRelativelyPseudoCoherentFrom_of_basicOpen_target f m hW hV b rfl
    (hV.basicOpen b) eWb eWV p hpq.symm (hU.basicOpen q) ((X.basicOpen_le q).trans e) hWb⟩

/-! ### Gluing along a finite standard cover of the source -/

/-- The condition holds for `(U, V)` if every point of `U` has a standard open neighbourhood in `U`
for which it holds over `V`. -/
public theorem sectionsRelativelyPseudoCoherentFrom_of_forall_mem [LocallyOfFiniteType f] (m : ℤ)
    {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens} (hV : IsAffineOpen V) (e : U ≤ f ⁻¹ᵁ V)
    (h : ∀ u ∈ U, ∃ q : Γ(X, U), u ∈ X.basicOpen q ∧
      SectionsRelativelyPseudoCoherentFrom f m (X.basicOpen q) (hU.basicOpen q) V hV
        ((X.basicOpen_le q).trans e)) :
    SectionsRelativelyPseudoCoherentFrom f m U hU V hV e := by
  classical
  let algU : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
  let hFTU : Algebra.FiniteType Γ(S, V) Γ(X, U) := algebraFiniteType_appLE f U hU V hV e
  set s : Set Γ(X, U) := {q | SectionsRelativelyPseudoCoherentFrom f m (X.basicOpen q)
    (hU.basicOpen q) V hV ((X.basicOpen_le q).trans e)}
  have hle : U ≤ ⨆ q : s, X.basicOpen (q : Γ(X, U)) := by
    intro x hx
    obtain ⟨q, hq, hqpc⟩ := h x hx
    exact Opens.mem_iSup.mpr ⟨⟨q, hqpc⟩, hq⟩
  obtain ⟨t, hts, htspan⟩ :=
    (Ideal.span_eq_top_iff_finite s).mp (hU.self_le_iSup_basicOpen_iff.mp hle)
  refine PseudoCoherence.moduleRelativelyPseudoCoherentFrom_of_span_eq_top
    (R := Γ(S, V)) (A := Γ(X, U)) (ι := {x // x ∈ t}) (fun i ↦ (i : Γ(X, U)))
    (by rwa [show Set.range (fun i : {x // x ∈ t} ↦ (i : Γ(X, U))) = (t : Set Γ(X, U)) from
      Subtype.range_coe]) m fun i ↦ ?_
  have hi : SectionsRelativelyPseudoCoherentFrom f m (X.basicOpen (i : Γ(X, U)))
      (hU.basicOpen _) V hV ((X.basicOpen_le _).trans e) := hts i.2
  let algQ : Algebra Γ(S, V) Γ(X, X.basicOpen (i : Γ(X, U))) :=
    (f.appLE V _ ((X.basicOpen_le _).trans e)).hom.toAlgebra
  let hFTQ : Algebra.FiniteType Γ(S, V) Γ(X, X.basicOpen (i : Γ(X, U))) :=
    algebraFiniteType_appLE f _ (hU.basicOpen _) V hV ((X.basicOpen_le _).trans e)
  let hlocQ : IsLocalization.Away (i : Γ(X, U)) Γ(X, X.basicOpen (i : Γ(X, U))) :=
    hU.isLocalization_basicOpen _
  have htowQ : IsScalarTower Γ(S, V) Γ(X, U) Γ(X, X.basicOpen (i : Γ(X, U))) :=
    isScalarTower_toAlgebra _ _ _ (by simp)
  exact PseudoCoherence.isModuleRelativelyPseudoCoherentFrom_of_algEquiv
    ((IsLocalization.algEquiv (Submonoid.powers (i : Γ(X, U)))
      Γ(X, X.basicOpen (i : Γ(X, U)))
      (Localization.Away (i : Γ(X, U)))).restrictScalars Γ(S, V)) m hi

/-! ### From some covers to every compatible pair -/

/-- If the condition holds for some affine open coverings of `S` and of the inverse images, then it
holds for all affine opens `U ⊆ f⁻¹(V)`. -/
public theorem forall_sectionsRelativelyPseudoCoherentFrom_of_exists_cover
    [LocallyOfFiniteType f] (m : ℤ)
    (hcov : ∃ (ι : Type u) (Vc : ι → S.affineOpens), (⨆ i, (Vc i : S.Opens)) = ⊤ ∧
      ∀ i, ∃ (κ : Type u) (Uc : κ → X.affineOpens),
        (⨆ j, (Uc j : X.Opens)) = f ⁻¹ᵁ (Vc i).1 ∧
        ∀ j, ∃ hj : (Uc j).1 ≤ f ⁻¹ᵁ (Vc i).1,
          SectionsRelativelyPseudoCoherentFrom f m (Uc j).1 (Uc j).2 (Vc i).1 (Vc i).2 hj) :
    ∀ (U : X.Opens) (hU : IsAffineOpen U) (V : S.Opens) (hV : IsAffineOpen V) (e : U ≤ f ⁻¹ᵁ V),
      SectionsRelativelyPseudoCoherentFrom f m U hU V hV e := by
  obtain ⟨ι, Vc, hVcov, hinner⟩ := hcov
  intro U hU V hV e
  refine sectionsRelativelyPseudoCoherentFrom_of_forall_mem f m hU hV e fun u hu ↦ ?_
  have hmem : f.base u ∈ (⨆ i, (Vc i : S.Opens)) := by
    rw [hVcov]
    exact Opens.mem_top _
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hmem
  obtain ⟨κ, Uc, hUcov, hUloc⟩ := hinner i
  have humem : u ∈ (⨆ j, (Uc j : X.Opens)) := by
    rw [hUcov]
    exact hi
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp humem
  obtain ⟨hle, hpc⟩ := hUloc j
  exact exists_basicOpen_sectionsRelativelyPseudoCoherentFrom f m hU hV e (Uc j).2 (Vc i).2 hle
    hpc u hu hj

/-! ### The results for the structure sheaf -/

/-- The sheaf `𝒪_X` is `m`-pseudo-coherent relative to `S` if and only if the local condition of
[Stacks, Tag 09UI] holds for all affine opens `U ⊆ f⁻¹(V)`. -/
public theorem affinePairComparison_structureSheaf (hft : LocallyOfFiniteType f) (m : ℤ) :
    letI := hft
    AffinePairComparison f ((DerivedCategory.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf)) m := by
  let := hft
  refine ⟨fun h U V hUV ↦ ?_,
    fun h ↦ Scheme.Hom.isPseudoCoherentFrom_of_forall_affinePair f _ m h⟩
  refine (affinePairStructureSheafComparison f hft m U.1 U.2 V.1 V.2 hUV).2 ?_
  refine forall_sectionsRelativelyPseudoCoherentFrom_of_exists_cover f m ?_ U.1 U.2 V.1 V.2 hUV
  obtain ⟨ι, Vc, hVcov, hinner⟩ := h
  refine ⟨ι, Vc, hVcov, fun i ↦ ?_⟩
  obtain ⟨κ, Uc, hUcov, hUloc⟩ := hinner i
  refine ⟨κ, Uc, hUcov, fun j ↦ ?_⟩
  obtain ⟨hle, hpc⟩ := hUloc j
  exact ⟨hle, (affinePairStructureSheafComparison f hft m _ (Uc j).2 _ (Vc i).2 hle).1 hpc⟩

/-- The sheaf `𝒪_X` is `m`-pseudo-coherent relative to `S` if and only if, for all affine opens
`U ⊆ f⁻¹(V)`, the ring `Γ(X, U)` is `m`-pseudo-coherent relative to `Γ(S, V)`. -/
public theorem relativeStructureSheafComparison : RelativeStructureSheafComparison f :=
  relativeStructureSheafComparison_of_affinePair f
    (fun hft m ↦ affinePairComparison_structureSheaf f hft m)
    (affinePairStructureSheafComparison f)

/-- A morphism of schemes is pseudo-coherent if and only if it is locally of finite type and `𝒪_X`
is pseudo-coherent relative to `S` ([Stacks, Tag 067Y], (2) ⟺ (3)). -/
@[sga "6 III 1.2"]
public theorem pseudoCoherent_iff_isModulePseudoCoherent :
    PseudoCoherent f ↔
      ∃ hft : LocallyOfFiniteType f,
        letI := hft
        Scheme.Hom.IsModulePseudoCoherent f (SheafOfModules.unit X.ringCatSheaf) :=
  pseudoCoherent_iff_isModulePseudoCoherent_of_relativeComparison f
    (relativeStructureSheafComparison f)

end AlgebraicGeometry

end
