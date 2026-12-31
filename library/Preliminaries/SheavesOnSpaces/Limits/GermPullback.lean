/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Limits/GermPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.LocalPredicate
public import Preliminaries.SheavesOnSpaces.StalkOfSize

/-!
# The pullback of a sheaf of sets as a sheaf of germs

Let `g : Z → Y` be a map of topological spaces and `𝒢` a presheaf of sets on `Y`. The sections of
`g⁻¹𝒢` over `W ⊆ Z` are the functions `σ` on `W` with `σ(z)` a germ of `𝒢` at `g(z)` that are
locally given by the germs of one section of `𝒢`.

## Main definitions

* `GermPullback.Germs`: the total space of germs of a presheaf of sets.
* `GermPullback.sheaf`: the sheaf `g⁻¹𝒢`.
* `GermPullback.ofSection`: the pullback `𝒢(V) → (g⁻¹𝒢)(W)` for `g(W) ⊆ V`.

## Main results

* `GermPullback.eventually_eq_of_apply_eq`: two sections with the same value at a point agree on a
  neighbourhood of it.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat Opposite

universe u t

noncomputable section

namespace GermPullback

variable {Y Z Z' Z'' : TopCat.{u}}

/-- The total space of germs of `𝒢`: the pairs of a point `y` of `Y` and an element of the stalk at
`y`. -/
def Germs (𝒢 : Y.Presheaf (Type (max u t))) : Type (max u t) := Σ y : Y, 𝒢.stalkOfSize y

/-- The condition on a function `σ : W → Germs 𝒢` that there is a section `s` of `𝒢` such that
`σ(z)` is the germ of `s` at `g(z)` for all `z`. -/
def pre (g : Z → Y) (𝒢 : Y.Presheaf (Type (max u t))) :
    PrelocalPredicate (fun _ : Z ↦ Germs 𝒢) where
  pred {W} σ := ∃ (V : Opens Y) (hV : ∀ z : W, g z.1 ∈ V) (s : 𝒢.obj (op V)),
    ∀ z : W, σ z = ⟨g z.1, 𝒢.germOfSize V (g z.1) (hV z) s⟩
  res i σ h := by
    obtain ⟨V, hV, s, hs⟩ := h
    exact ⟨V, fun z ↦ hV (i z), s, fun z ↦ hs (i z)⟩

/-- The pullback `g⁻¹𝒢`: the sheaf of functions to the total space of germs that are locally given
by the germs of a section of `𝒢`. -/
def sheaf (g : Z → Y) (𝒢 : Y.Presheaf (Type (max u t))) : Z.Sheaf (Type (max u t)) :=
  subsheafToTypes (pre g 𝒢).sheafify

variable {g : Z → Y} {𝒢 : Y.Presheaf (Type (max u t))}

/-- Two sections of `g⁻¹𝒢` with the same values are equal. -/
lemma ext {W : Opens Z} {σ τ : (sheaf g 𝒢).presheaf.obj (op W)}
    (h : ∀ z : W, σ.1 z = τ.1 z) : σ = τ :=
  Subtype.ext (funext h)

/-- The restriction of a section of `g⁻¹𝒢` has the same values. -/
@[simp]
lemma val_map_apply {W W' : Opens Z} (i : W' ⟶ W) (σ : (sheaf g 𝒢).presheaf.obj (op W)) (z : W') :
    ((sheaf g 𝒢).presheaf.map i.op σ).1 z = σ.1 (i z) := rfl

/-- Near every point, a section of `g⁻¹𝒢` is given by the germs of a section of `𝒢`. -/
lemma exists_repr {W : Opens Z} (σ : (sheaf g 𝒢).presheaf.obj (op W)) {z : Z} (hz : z ∈ W) :
    ∃ (W₀ : Opens Z) (_ : z ∈ W₀) (i : W₀ ⟶ W) (V : Opens Y) (hV : ∀ x : W₀, g x.1 ∈ V)
      (s : 𝒢.obj (op V)), ∀ x : W₀, σ.1 (i x) = ⟨g x.1, 𝒢.germOfSize V (g x.1) (hV x) s⟩ :=
  σ.2 ⟨z, hz⟩

/-- The pullback of `s ∈ 𝒢(V)` to `W`, for `g(W) ⊆ V`: the section `z ↦ s_{g(z)}` of `g⁻¹𝒢`. -/
def ofSection {W : Opens Z} {V : Opens Y} (hV : ∀ z : W, g z.1 ∈ V) (s : 𝒢.obj (op V)) :
    (sheaf g 𝒢).presheaf.obj (op W) :=
  ⟨fun z ↦ ⟨g z.1, 𝒢.germOfSize V (g z.1) (hV z) s⟩,
    PrelocalPredicate.sheafifyOf (P := pre g 𝒢) ⟨V, hV, s, fun _ ↦ rfl⟩⟩

/-- The value of the pullback of `s` at `z` is the germ of `s` at `g(z)`. -/
@[simp]
lemma ofSection_val {W : Opens Z} {V : Opens Y} (hV : ∀ z : W, g z.1 ∈ V) (s : 𝒢.obj (op V))
    (z : W) : (ofSection hV s).1 z = ⟨g z.1, 𝒢.germOfSize V (g z.1) (hV z) s⟩ := rfl

/-- A section given by the germs of `s ∈ 𝒢(V)` is given by the germs of `s|_{V'}` at the points over
`V'`. -/
private lemma sigma_apply_eq_germ_map {W A : Opens Z} {σ : ∀ _ : W, Germs 𝒢} {j : A ⟶ W}
    {V V' : Opens Y} {hV : ∀ x : A, g x.1 ∈ V} {s : 𝒢.obj (op V)}
    (hs : ∀ x : A, σ (j x) = ⟨g x.1, 𝒢.germOfSize V (g x.1) (hV x) s⟩) (k : V' ⟶ V) (x : A)
    (hx : g x.1 ∈ V') :
    σ (j x) = ⟨g x.1, 𝒢.germOfSize V' (g x.1) hx (𝒢.map k.op s)⟩ := by
  rw [hs x, 𝒢.germOfSize_res_apply]

/-- Let `g` be continuous. Two sections of `g⁻¹𝒢` with the same value at `z` agree on a
neighbourhood of `z`. -/
lemma eventually_eq_of_apply_eq (hg : Continuous g) {W₁ W₂ : Opens Z}
    {σ₁ : ∀ _ : W₁, Germs 𝒢} (h₁ : (pre g 𝒢).sheafify.pred σ₁)
    {σ₂ : ∀ _ : W₂, Germs 𝒢} (h₂ : (pre g 𝒢).sheafify.pred σ₂)
    {z : Z} (hz₁ : z ∈ W₁) (hz₂ : z ∈ W₂) (he : σ₁ ⟨z, hz₁⟩ = σ₂ ⟨z, hz₂⟩) :
    ∃ (W : Opens Z) (_ : z ∈ W) (i₁ : W ⟶ W₁) (i₂ : W ⟶ W₂),
      ∀ x : W, σ₁ (i₁ x) = σ₂ (i₂ x) := by
  obtain ⟨A₁, hzA₁, j₁, V₁, hV₁, s₁, hs₁⟩ := h₁ ⟨z, hz₁⟩
  obtain ⟨A₂, hzA₂, j₂, V₂, hV₂, s₂, hs₂⟩ := h₂ ⟨z, hz₂⟩
  have e₁ : σ₁ ⟨z, hz₁⟩ = ⟨g z, 𝒢.germOfSize V₁ (g z) (hV₁ ⟨z, hzA₁⟩) s₁⟩ := hs₁ ⟨z, hzA₁⟩
  have e₂ : σ₂ ⟨z, hz₂⟩ = ⟨g z, 𝒢.germOfSize V₂ (g z) (hV₂ ⟨z, hzA₂⟩) s₂⟩ := hs₂ ⟨z, hzA₂⟩
  have hgerm : 𝒢.germOfSize V₁ (g z) (hV₁ ⟨z, hzA₁⟩) s₁ =
      𝒢.germOfSize V₂ (g z) (hV₂ ⟨z, hzA₂⟩) s₂ :=
    eq_of_heq ((Sigma.mk.injEq _ _ _ _).mp (e₁.symm.trans (he.trans e₂))).2
  obtain ⟨V₃, hzV₃, k₁, k₂, hk⟩ :=
    𝒢.germOfSize_eq (g z) (hV₁ ⟨z, hzA₁⟩) (hV₂ ⟨z, hzA₂⟩) s₁ s₂ hgerm
  refine ⟨A₁ ⊓ A₂ ⊓ ⟨g ⁻¹' (V₃ : Set Y), V₃.isOpen.preimage hg⟩, ⟨⟨hzA₁, hzA₂⟩, hzV₃⟩,
    homOfLE (le_trans inf_le_left inf_le_left) ≫ j₁,
    homOfLE (le_trans inf_le_left inf_le_right) ≫ j₂, fun x ↦ ?_⟩
  have hxV₃ : g x.1 ∈ V₃ := x.2.2
  rw [Opens.comp_apply, Opens.comp_apply, Opens.apply_def (homOfLE _) x,
    Opens.apply_def (homOfLE _) x, sigma_apply_eq_germ_map hs₁ k₁ ⟨x.1, x.2.1.1⟩ hxV₃,
    sigma_apply_eq_germ_map hs₂ k₂ ⟨x.1, x.2.1.2⟩ hxV₃, hk]

end GermPullback
