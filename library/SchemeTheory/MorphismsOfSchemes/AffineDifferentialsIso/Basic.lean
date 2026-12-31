/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineDifferentialsIso/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AffineDifferentialsIso.Vanishing
public import SchemeTheory.MorphismsOfSchemes.DifferentialsAffine.Basic

/-!
# Derivations given on an affine open

Let `f : X ⟶ S` be a morphism of schemes, `V` an affine open of `S` and `U ⊆ f⁻¹(V)` an affine open
of `X`. A derivation of `Γ(X, U)` over `Γ(S, V)` with values in the global sections of a module `T`
on `Spec Γ(X, U)` gives a morphism from the sheaf of relative differentials of `f` to the direct
image of `T`.

## Main definitions

* `DCAG.AlgebraicGeometry.AffineDifferentialsIso.pushforwardDerivation`: the derivation of `𝒪_X`
  with values in a direct image given by derivations on sections.

## Main results

* `DCAG.AlgebraicGeometry.AffineDifferentialsIso.d_comorphism_eq_zero`: derivations on sections that
  are zero on `Γ(S, V)` are zero on all sections that come from `S`.
* `DCAG.AlgebraicGeometry.AffineDifferentialsIso.exists_relativeDifferentials_hom_of_affine`: the
  morphism from the sheaf of relative differentials.

## References

* [Stacks Project, Tag 01UO](https://stacks.math.columbia.edu/tag/01UO)
* [Stacks Project, Tag 01UT](https://stacks.math.columbia.edu/tag/01UT)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.AlgebraicGeometry.AffineDifferentialsIso

/-! ### Vanishing on the comorphism when the base open is affine -/

section AffineBase

variable {Z S : Scheme.{u}} {T : Z.Modules} (h : Z ⟶ S) {V : S.Opens} (hV : IsAffineOpen V)
  (htop : h ⁻¹ᵁ V = ⊤) (E : ∀ W : Z.Opens, Γ(Z, W) →+ Γ(T, W))
  (hmul : ∀ (W : Z.Opens) (a b : Γ(Z, W)), E W (a * b) = a • E W b + b • E W a)
  (hres : ∀ (W W' : Z.Opens) (i : W' ⟶ W) (a : Γ(Z, W)),
    E W' (Z.presheaf.map i.op a) = T.presheaf.map i.op (E W a))
  (hbase : ∀ r : Γ(S, V), E ⊤ (h.appLE V ⊤ (le_of_eq htop.symm) r) = 0)

include htop hres hbase in
/-- A compatible family of derivations on sections that is zero on the sections from an open `V` of
`S` over the whole scheme is zero on them over every open. -/
theorem appLE_base_eq_zero {W : Z.Opens} (e : W ≤ h ⁻¹ᵁ V) (r : Γ(S, V)) :
    E W (h.appLE V W e r) = 0 := by
  have hsplit : h.appLE V W e =
      h.appLE V ⊤ (le_of_eq htop.symm) ≫ Z.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op :=
    (Scheme.Hom.appLE_map h (le_of_eq htop.symm) (homOfLE (le_top : W ≤ ⊤)).op).symm
  have h1 : E W (h.appLE V W e r) =
      E W (Z.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
        (h.appLE V ⊤ (le_of_eq htop.symm) r)) :=
    congrArg (E W) (ConcreteCategory.congr_hom hsplit r)
  rw [h1, hres _ _ (homOfLE (le_top : W ≤ ⊤)), hbase r, map_zero]
include hV htop hmul hres hbase in
/-- The statement of `d_comorphism_eq_zero` for the basic open of a function on `V`. -/
private theorem d_appLE_basicOpen_eq_zero (s : Γ(S, V)) (b : Γ(S, S.basicOpen s)) :
    E (h ⁻¹ᵁ S.basicOpen s) (h.appLE (S.basicOpen s) (h ⁻¹ᵁ S.basicOpen s) le_rfl b) = 0 := by
  have hsV : S.basicOpen s ≤ V := S.basicOpen_le s
  have := hV.isLocalization_basicOpen s
  have key := DifferentialsAffine.addMonoidHom_eq_of_isLocalization
    (A := Γ(S, V)) (S := Γ(S, S.basicOpen s)) (Submonoid.powers s)
    (N := Γ(T, h ⁻¹ᵁ S.basicOpen s)) (h.appLE (S.basicOpen s) (h ⁻¹ᵁ S.basicOpen s) le_rfl).hom
    ((E (h ⁻¹ᵁ S.basicOpen s)).comp
      (h.appLE (S.basicOpen s) (h ⁻¹ᵁ S.basicOpen s) le_rfl).hom.toAddMonoidHom)
    0
    (fun y y' => by
      change E _ ((h.appLE (S.basicOpen s) (h ⁻¹ᵁ S.basicOpen s) _) (y * y')) = _
      rw [map_mul, hmul]
      rfl)
    (fun _ _ => by simp)
    (fun a => by
      have halg : (h.appLE (S.basicOpen s) (h ⁻¹ᵁ S.basicOpen s) le_rfl)
          (S.presheaf.map (homOfLE hsV).op a) = h.appLE V _ (fun _ hy => hsV hy) a := by
        rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
      exact (congrArg (E _) halg).trans (appLE_base_eq_zero h htop E hres hbase _ a))
  exact DFunLike.congr_fun key b
include hV htop hmul hres hbase in
/-- Let `h : Z ⟶ S` be a morphism with image in an affine open `V` of `S`. A compatible family of
derivations on the sections of `𝒪_Z` that is zero on the sections that come from `Γ(S, V)` is zero
on the sections that come from any open of `S`. -/
theorem d_comorphism_eq_zero (V' : S.Opens) (b : Γ(S, V')) :
    E (h ⁻¹ᵁ V') ((h.app V').hom b) = 0 := by
  refine TopCat.Presheaf.IsSheaf.section_ext T.isSheaf ?_
  intro x hx
  have hxV : h.base x ∈ V := by
    have : x ∈ h ⁻¹ᵁ V := by rw [htop]; trivial
    exact this
  obtain ⟨s, hs1, hs2⟩ :=
    hV.exists_basicOpen_le (V := V' ⊓ V) ⟨h.base x, ⟨hx, hxV⟩⟩ hxV
  have hsV' : S.basicOpen s ≤ V' := le_trans hs1 inf_le_left
  refine ⟨h ⁻¹ᵁ S.basicOpen s, fun y hy => hsV' hy, hs2, ?_⟩
  have hle : h ⁻¹ᵁ S.basicOpen s ≤ h ⁻¹ᵁ V' := fun y hy => hsV' hy
  have emor : h.app V' ≫ Z.presheaf.map (homOfLE hle).op =
      S.presheaf.map (homOfLE hsV').op ≫ h.appLE (S.basicOpen s) _ le_rfl := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  rw [← hres _ _ (homOfLE hle)]
  exact (congrArg (E _) (ConcreteCategory.congr_hom emor b)).trans
    ((d_appLE_basicOpen_eq_zero h hV htop E hmul hres hbase s _).trans (map_zero _).symm)

end AffineBase

/-! ### A derivation on `X` from a family on a scheme over it -/

section Pushforward

variable {Z X S : Scheme.{u}} (k : Z ⟶ X) (f : X ⟶ S) {T : Z.Modules}
  (E : ∀ W : Z.Opens, Γ(Z, W) →+ Γ(T, W))
  (hmul : ∀ (W : Z.Opens) (a b : Γ(Z, W)), E W (a * b) = a • E W b + b • E W a)
  (hres : ∀ (W W' : Z.Opens) (i : W' ⟶ W) (a : Γ(Z, W)),
    E W' (Z.presheaf.map i.op a) = T.presheaf.map i.op (E W a))
  (hzero : ∀ (V' : S.Opens) (b : Γ(S, V')), E ((k ≫ f) ⁻¹ᵁ V') (((k ≫ f).app V').hom b) = 0)

include hmul hres hzero

/-- Let `k : Z ⟶ X` and `f : X ⟶ S` be morphisms and `T` a module on `Z`. A compatible family of
derivations on the sections of `𝒪_Z` with values in `T` that is zero on sections from `S` gives a
derivation of `𝒪_X` over `S` with values in `k_* T`. -/
noncomputable def pushforwardDerivation :
    PresheafOfModulesOfCommRing.Derivation ((Scheme.Modules.pushforward k).obj T).val f.c where
  d {W} := (E (k ⁻¹ᵁ W.unop)).comp (k.app W.unop).hom.toAddMonoidHom
  d_mul {W} a b := by
    have h1 : E (k ⁻¹ᵁ W.unop) ((k.app W.unop).hom (a * b)) =
        (k.app W.unop).hom a • E (k ⁻¹ᵁ W.unop) ((k.app W.unop).hom b) +
          (k.app W.unop).hom b • E (k ⁻¹ᵁ W.unop) ((k.app W.unop).hom a) :=
      (congrArg (fun y => E (k ⁻¹ᵁ W.unop) y) (map_mul (k.app W.unop).hom a b)).trans
        (hmul _ _ _)
    exact h1
  d_map {W W'} i x := by
    have hnat : (k.app W'.unop).hom ((X.presheaf.map i) x) =
        (Z.presheaf.map ((Opens.map k.base).map i.unop).op) ((k.app W.unop).hom x) :=
      congrArg (fun g => (CommRingCat.Hom.hom g) x) (k.naturality i)
    have h1 : E (k ⁻¹ᵁ W'.unop) ((k.app W'.unop).hom ((X.presheaf.map i) x)) =
        (T.presheaf.map ((Opens.map k.base).map i.unop).op)
          (E (k ⁻¹ᵁ W.unop) ((k.app W.unop).hom x)) :=
      (congrArg (fun y => E (k ⁻¹ᵁ W'.unop) y) hnat).trans
        (hres _ _ ((Opens.map k.base).map i.unop) _)
    exact h1
  d_app {V'} b := by
    have hcomp : (k.app (f ⁻¹ᵁ V'.unop)).hom ((f.app V'.unop).hom b) =
        ((k ≫ f).app V'.unop).hom b :=
      congrArg (fun g => (CommRingCat.Hom.hom g) b) (Scheme.Hom.comp_app k f V'.unop).symm
    have h1 : E (k ⁻¹ᵁ (f ⁻¹ᵁ V'.unop))
        ((k.app (f ⁻¹ᵁ V'.unop)).hom ((f.app V'.unop).hom b)) = 0 :=
      (congrArg (fun y => E (k ⁻¹ᵁ (f ⁻¹ᵁ V'.unop)) y) hcomp).trans (hzero V'.unop b)
    exact h1

end Pushforward

/-! ### Relative derivations from ring data on an affine open -/

section Affine

variable {X S : Scheme.{u}} (f : X ⟶ S) {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens}

/-- The morphism `Spec Γ(X, U) ⟶ X ⟶ S` has image in `V` if `U ⊆ f⁻¹(V)`. -/
theorem fromSpec_comp_preimage_base (hUV : U ≤ f ⁻¹ᵁ V) :
    (hU.fromSpec ≫ f) ⁻¹ᵁ V = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h1 : x ∈ hU.fromSpec ⁻¹ᵁ U := by rw [hU.fromSpec_preimage_self]; trivial
  exact hUV h1

/-- Let `V` be an affine open of `S`, `U ⊆ f⁻¹(V)` an affine open of `X` and `T` a module on `Spec
Γ(X, U)`. A derivation on the global sections of `Spec Γ(X, U)` with values in `Γ(T, ⊤)` that is
zero on `Γ(S, V)` extends to a compatible family of derivations, and these are given by a morphism
from the sheaf of relative differentials of `f` to the direct image of `T` (compare Stacks 01UO). -/
theorem exists_relativeDifferentials_hom_of_affine (hV : IsAffineOpen V) (hUV : U ≤ f ⁻¹ᵁ V)
    {T : (Spec Γ(X, U)).Modules}
    (D : Γ(Spec Γ(X, U), ⊤) →+ Γ(T, ⊤))
    (hD : ∀ a b : Γ(Spec Γ(X, U), ⊤), D (a * b) = a • D b + b • D a)
    (hDbase : ∀ r : Γ(S, V), D (hU.fromSpec.appLE U ⊤
      (le_of_eq hU.fromSpec_preimage_self.symm) (f.appLE V U hUV r)) = 0) :
    ∃ (E : ∀ W : (Spec Γ(X, U)).Opens, Γ(Spec Γ(X, U), W) →+ Γ(T, W))
      (ψ : Scheme.Hom.relativeDifferentials f ⟶
        (Scheme.Modules.pushforward hU.fromSpec).obj T),
      E ⊤ = D ∧
      (∀ (W W' : (Spec Γ(X, U)).Opens) (i : W' ⟶ W) (a : Γ(Spec Γ(X, U), W)),
        E W' ((Spec Γ(X, U)).presheaf.map i.op a) = T.presheaf.map i.op (E W a)) ∧
      ∀ (W : X.Opens) (a : Γ(X, W)),
        (ψ.val.app (op W)).hom ((Scheme.Hom.universalRelativeDerivation f).d a) =
          E (hU.fromSpec ⁻¹ᵁ W) ((hU.fromSpec.app W).hom a) := by
  obtain ⟨E₀, hd1, hd2, hd3⟩ :=
    DifferentialsAffine.exists_restrictions (isAffineOpen_top (Spec Γ(X, U))) D hD
  have hmul : ∀ (W : (Spec Γ(X, U)).Opens) (a b : Γ(Spec Γ(X, U), W)),
      E₀ W le_top (a * b) = a • E₀ W le_top b + b • E₀ W le_top a :=
    fun W a b => hd1 W le_top a b
  have hres : ∀ (W W' : (Spec Γ(X, U)).Opens) (i : W' ⟶ W) (a : Γ(Spec Γ(X, U), W)),
      E₀ W' le_top ((Spec Γ(X, U)).presheaf.map i.op a) =
        T.presheaf.map i.op (E₀ W le_top a) :=
    fun W W' i a => hd2 W W' le_top i.le a
  have htop : (hU.fromSpec ≫ f) ⁻¹ᵁ V = ⊤ := fromSpec_comp_preimage_base f hU hUV
  have hsplit : f.appLE V U hUV ≫ hU.fromSpec.appLE U ⊤
        (le_of_eq hU.fromSpec_preimage_self.symm) =
      (hU.fromSpec ≫ f).appLE V ⊤ (le_of_eq htop.symm) :=
    Scheme.Hom.appLE_comp_appLE hU.fromSpec f V U ⊤ hUV
      (le_of_eq hU.fromSpec_preimage_self.symm)
  have hbase : ∀ r : Γ(S, V),
      E₀ ⊤ le_top ((hU.fromSpec ≫ f).appLE V ⊤ (le_of_eq htop.symm) r) = 0 := by
    intro r
    rw [show E₀ ⊤ le_top = D from hd3, ← hsplit]
    exact hDbase r
  have hzero := d_comorphism_eq_zero (hU.fromSpec ≫ f) hV htop
    (fun W => E₀ W le_top) hmul hres hbase
  obtain ⟨ψ, hψ, -⟩ := SheafOfModules.universalDerivation_isUniversal
    (inverseImageStructureMap f) ((Scheme.Modules.pushforward hU.fromSpec).obj T)
    (toStructuralDerivation f _
      (pushforwardDerivation hU.fromSpec f (fun W => E₀ W le_top) hmul hres hzero))
  exact ⟨fun W => E₀ W le_top, ψ, hd3, hres,
    fun W a => PresheafOfModulesOfCommRing.Derivation.congr_d hψ a⟩

end Affine

end DCAG.AlgebraicGeometry.AffineDifferentialsIso

end
