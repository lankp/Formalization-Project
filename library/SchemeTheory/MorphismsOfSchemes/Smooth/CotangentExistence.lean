/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Smooth/CotangentExistence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentSheafCorepresentable
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentSquareZero

/-!
# The pullback of the cotangent sheaf represents derivations

Let `f : X ⟶ S` be a morphism of schemes, `V` an affine open of `S`, `W` an affine open of `X` over
`V`, `a : T ⟶ X` a morphism with image in `W`, and `N` a sheaf of modules on `T`. The morphisms `a^*
Ω_{X/S} ⟶ N` correspond to the derivations of `Γ(X, W)` over `Γ(S, V)` with values in `Γ(T, N)`.

## Main definitions

* `DCAG.Smooth.basicOpenD`: the extension of a derivation `δ` of `Γ(X, W)` to a basic open of `W`.
* `DCAG.Smooth.glueD`: the map on the sections over any open of `X` glued from these extensions.
* `DCAG.Smooth.glueDerivation`: the derivation of `𝒪_X` over `f⁻¹ 𝒪_S` with values in `a_* N` that
  it gives.

## Main results

* `DCAG.Smooth.existsUnique_hom_pullbackCotangentSheaf`: every derivation comes from exactly one
  morphism.

## References

* [Stacks Project, Tag 01UM](https://stacks.math.columbia.edu/tag/01UM)
* [Stacks Project, Tag 04BL](https://stacks.math.columbia.edu/tag/04BL)
* [Stacks Project, Tag 02H6](https://stacks.math.columbia.edu/tag/02H6)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open DCAG.Sheaves.RingedSpaceDifferentials

universe u

namespace DCAG.Smooth

open AlgebraicGeometry.QcohLimits (app_naturality)

/-! ### Derivations on a basic open, with values in a smaller open of `T` -/

section Localization

variable {X T : Scheme.{u}} (a : T ⟶ X) (M : T.Modules) {W : X.Opens}

/-- The actions of `Γ(X, W)` and of the sections over a basic open of `W` on the sections of `M`
over an open that maps to the basic open are compatible. -/
theorem isScalarTower_basicOpen (g : Γ(X, W)) {U : T.Opens} (hU : U ≤ a ⁻¹ᵁ X.basicOpen g) :
    letI := moduleAppLE a M (hU.trans ((Opens.map a.base).map (homOfLE (X.basicOpen_le g))).le)
    letI := moduleAppLE a M hU
    IsScalarTower Γ(X, W) Γ(X, X.basicOpen g) Γ(M, U) := by
  let := moduleAppLE a M (hU.trans ((Opens.map a.base).map (homOfLE (X.basicOpen_le g))).le)
  let := moduleAppLE a M hU
  refine IsScalarTower.of_algebraMap_smul fun c n ↦ ?_
  change (a.appLE (X.basicOpen g) U hU).hom
        ((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom c) • n
      = (a.appLE W U
        (hU.trans ((Opens.map a.base).map (homOfLE (X.basicOpen_le g))).le)).hom c • n
  rw [← CommRingCat.comp_apply, a.map_appLE]

/-- A map from the sections over a basic open of an affine open `W` to those of `M` over an open
that maps to the basic open is zero if it satisfies the Leibniz rule and vanishes on the sections
restricted from `W`. -/
theorem eq_zero_of_leibniz_basicOpen' (hW : IsAffineOpen W) (g : Γ(X, W)) {U : T.Opens}
    (hU : U ≤ a ⁻¹ᵁ X.basicOpen g) (e : Γ(X, X.basicOpen g) → Γ(M, U))
    (hmul : ∀ x y : Γ(X, X.basicOpen g),
      e (x * y) = (a.appLE (X.basicOpen g) U hU).hom x • e y
        + (a.appLE (X.basicOpen g) U hU).hom y • e x)
    (hzero : ∀ b : Γ(X, W), e ((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom b) = 0)
    (x : Γ(X, X.basicOpen g)) : e x = 0 := by
  let := moduleAppLE a M (hU.trans ((Opens.map a.base).map (homOfLE (X.basicOpen_le g))).le)
  let := moduleAppLE a M hU
  have := hW.isLocalization_basicOpen g
  have := isScalarTower_basicOpen a M g hU
  exact eq_zero_of_leibniz_of_apply_algebraMap_eq_zero Γ(X, X.basicOpen g)
    (Submonoid.powers g) e hmul hzero x

end Localization

/-! ### Restricting and extending a derivation of the sections over `W` -/

section Extension

variable {X S T : Scheme.{u}} (f : X ⟶ S) (a : T ⟶ X) (N : T.Modules) {V : S.Opens}
  {W : X.Opens}

/-- Restriction of the sections of `N`, as a `Γ(X, W)`-linear map. -/
noncomputable def restrictLinearMap {U U' : T.Opens} (hUW : U ≤ a ⁻¹ᵁ W) (hU'W : U' ≤ a ⁻¹ᵁ W)
    (hU'U : U' ≤ U) :
    letI := moduleAppLE a N hUW
    letI := moduleAppLE a N hU'W
    Γ(N, U) →ₗ[Γ(X, W)] Γ(N, U') :=
  letI := moduleAppLE a N hUW
  letI := moduleAppLE a N hU'W
  { toFun := (N.presheaf.map (homOfLE hU'U).op).hom
    map_add' := map_add _
    map_smul' := fun c n ↦ by
      change (N.presheaf.map (homOfLE hU'U).op).hom ((a.appLE W U hUW).hom c • n)
          = (a.appLE W U' hU'W).hom c • (N.presheaf.map (homOfLE hU'U).op).hom n
      rw [Scheme.Modules.map_smul, ← CommRingCat.comp_apply, a.appLE_map] }

/-- The restriction of a derivation of `Γ(X, W)` with values in the sections of `N` over `U` to a
smaller open `U'`. -/
noncomputable def restrictDerivation (hWV : W ≤ f ⁻¹ᵁ V) {U U' : T.Opens} (hUW : U ≤ a ⁻¹ᵁ W)
    (hU'W : U' ≤ a ⁻¹ᵁ W) (hU'U : U' ≤ U)
    (δ : letI := algebraAppLE f hWV
      letI := moduleAppLE a N hUW
      letI := moduleAppLEBase f a N hWV hUW
      Derivation Γ(S, V) Γ(X, W) Γ(N, U)) :
    letI := algebraAppLE f hWV
    letI := moduleAppLE a N hU'W
    letI := moduleAppLEBase f a N hWV hU'W
    Derivation Γ(S, V) Γ(X, W) Γ(N, U') :=
  letI := algebraAppLE f hWV
  letI := moduleAppLE a N hUW
  letI := moduleAppLE a N hU'W
  letI := moduleAppLEBase f a N hWV hUW
  letI := moduleAppLEBase f a N hWV hU'W
  letI := isScalarTowerAppLEBase f a N hWV hUW
  letI := isScalarTowerAppLEBase f a N hWV hU'W
  (restrictLinearMap a N hUW hU'W hU'U).compDer δ

/-- The rings `Γ(S, V)`, `Γ(X, W)` and that of a basic open of `W` form a tower of algebras. -/
theorem isScalarTower_appLE_basicOpen (hWV : W ≤ f ⁻¹ᵁ V) (g : Γ(X, W)) :
    letI := algebraAppLE f hWV
    letI := algebraAppLE f ((X.basicOpen_le g).trans hWV)
    IsScalarTower Γ(S, V) Γ(X, W) Γ(X, X.basicOpen g) := by
  let := algebraAppLE f hWV
  let := algebraAppLE f ((X.basicOpen_le g).trans hWV)
  refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
  change (f.appLE V (X.basicOpen g) ((X.basicOpen_le g).trans hWV)).hom c
      = (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom ((f.appLE V W hWV).hom c)
  rw [← CommRingCat.comp_apply, f.appLE_map]

variable (hWV : W ≤ f ⁻¹ᵁ V) (hW : IsAffineOpen W) (hUW : (⊤ : T.Opens) ≤ a ⁻¹ᵁ W)
  (δ : letI := algebraAppLE f hWV
    letI := moduleAppLE a N hUW
    letI := moduleAppLEBase f a N hWV hUW
    Derivation Γ(S, V) Γ(X, W) Γ(N, (⊤ : T.Opens)))

/-- The extension of a derivation `δ` of `Γ(X, W)` over `Γ(S, V)` to a derivation of the ring of a
basic open of `W`, with values in the sections of `N` over its preimage. -/
noncomputable def basicOpenD (g : Γ(X, W)) :
    letI := algebraAppLE f ((X.basicOpen_le g).trans hWV)
    letI := moduleAppLE a N (le_refl (a ⁻¹ᵁ X.basicOpen g))
    letI := moduleAppLEBase f a N hWV
      ((Opens.map a.base).map (homOfLE (X.basicOpen_le g))).le
    Derivation Γ(S, V) Γ(X, X.basicOpen g) Γ(N, a ⁻¹ᵁ X.basicOpen g) :=
  letI := algebraAppLE f hWV
  letI := algebraAppLE f ((X.basicOpen_le g).trans hWV)
  letI := isScalarTower_appLE_basicOpen f hWV g
  letI := moduleAppLE a N (le_refl (a ⁻¹ᵁ X.basicOpen g))
  letI := moduleAppLE a N ((Opens.map a.base).map (homOfLE (X.basicOpen_le g))).le
  letI := moduleAppLEBase f a N hWV ((Opens.map a.base).map (homOfLE (X.basicOpen_le g))).le
  letI := isScalarTowerAppLEBase f a N hWV
    ((Opens.map a.base).map (homOfLE (X.basicOpen_le g))).le
  letI := isScalarTower_basicOpen a N g (le_refl (a ⁻¹ᵁ X.basicOpen g))
  haveI := hW.isLocalization_basicOpen g
  derivationLocalizationLift Γ(X, X.basicOpen g) (Submonoid.powers g)
    (restrictDerivation f a N hWV hUW
      ((Opens.map a.base).map (homOfLE (X.basicOpen_le g))).le le_top δ)

/-- On the sections restricted from `W`, the derivation `basicOpenD` is the restriction of `δ`. -/
theorem basicOpenD_map (g b : Γ(X, W)) :
    basicOpenD f a N hWV hW hUW δ g ((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom b)
      = (N.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ X.basicOpen g ≤ ⊤)).op).hom (δ b) := by
  let := algebraAppLE f hWV
  let := algebraAppLE f ((X.basicOpen_le g).trans hWV)
  let := isScalarTower_appLE_basicOpen f hWV g
  let := moduleAppLE a N (le_refl (a ⁻¹ᵁ X.basicOpen g))
  let := moduleAppLE a N ((Opens.map a.base).map (homOfLE (X.basicOpen_le g))).le
  let := moduleAppLEBase f a N hWV ((Opens.map a.base).map (homOfLE (X.basicOpen_le g))).le
  let := isScalarTowerAppLEBase f a N hWV
    ((Opens.map a.base).map (homOfLE (X.basicOpen_le g))).le
  let := isScalarTower_basicOpen a N g (le_refl (a ⁻¹ᵁ X.basicOpen g))
  have := hW.isLocalization_basicOpen g
  exact derivationLocalizationLift_apply Γ(X, X.basicOpen g) (Submonoid.powers g) _ b

/-- The Leibniz rule for `basicOpenD`. -/
theorem basicOpenD_mul (g : Γ(X, W)) (x y : Γ(X, X.basicOpen g)) :
    basicOpenD f a N hWV hW hUW δ g (x * y)
      = (a.appLE (X.basicOpen g) (a ⁻¹ᵁ X.basicOpen g) le_rfl).hom x •
          basicOpenD f a N hWV hW hUW δ g y
        + (a.appLE (X.basicOpen g) (a ⁻¹ᵁ X.basicOpen g) le_rfl).hom y •
          basicOpenD f a N hWV hW hUW δ g x :=
  let := algebraAppLE f ((X.basicOpen_le g).trans hWV)
  let := moduleAppLE a N (le_refl (a ⁻¹ᵁ X.basicOpen g))
  let := moduleAppLEBase f a N hWV ((Opens.map a.base).map (homOfLE (X.basicOpen_le g))).le
  (basicOpenD f a N hWV hW hUW δ g).leibniz x y

/-- For basic opens `D(g') ⊆ D(g)` of `W`, the extensions of `δ` to both agree on every open of `T`
that maps to `D(g')`. -/
theorem map_basicOpenD (g g' : Γ(X, W)) (hle : X.basicOpen g' ≤ X.basicOpen g) {U : T.Opens}
    (hUg : U ≤ a ⁻¹ᵁ X.basicOpen g) (hUg' : U ≤ a ⁻¹ᵁ X.basicOpen g')
    (y : Γ(X, X.basicOpen g)) :
    (N.presheaf.map (homOfLE hUg).op).hom (basicOpenD f a N hWV hW hUW δ g y)
      = (N.presheaf.map (homOfLE hUg').op).hom
          (basicOpenD f a N hWV hW hUW δ g' ((X.presheaf.map (homOfLE hle).op).hom y)) := by
  have key1 : ∀ z : Γ(X, X.basicOpen g),
      (T.presheaf.map (homOfLE hUg).op).hom
          ((a.appLE (X.basicOpen g) (a ⁻¹ᵁ X.basicOpen g) le_rfl).hom z)
        = (a.appLE (X.basicOpen g) U hUg).hom z := fun z ↦ by
    rw [← CommRingCat.comp_apply, a.appLE_map]
  have key2 : ∀ z : Γ(X, X.basicOpen g),
      (T.presheaf.map (homOfLE hUg').op).hom
          ((a.appLE (X.basicOpen g') (a ⁻¹ᵁ X.basicOpen g') le_rfl).hom
            ((X.presheaf.map (homOfLE hle).op).hom z))
        = (a.appLE (X.basicOpen g) U hUg).hom z := fun z ↦ by
    rw [← CommRingCat.comp_apply, a.appLE_map, ← CommRingCat.comp_apply, a.map_appLE]
  refine sub_eq_zero.mp (eq_zero_of_leibniz_basicOpen' a N hW g hUg
    (fun z ↦ (N.presheaf.map (homOfLE hUg).op).hom (basicOpenD f a N hWV hW hUW δ g z)
      - (N.presheaf.map (homOfLE hUg').op).hom
          (basicOpenD f a N hWV hW hUW δ g' ((X.presheaf.map (homOfLE hle).op).hom z)))
    (fun z₁ z₂ ↦ ?_) (fun b ↦ ?_) y)
  · rw [basicOpenD_mul, map_add, Scheme.Modules.map_smul, Scheme.Modules.map_smul, key1, key1,
      map_mul, basicOpenD_mul, map_add, Scheme.Modules.map_smul, Scheme.Modules.map_smul,
      key2, key2, smul_sub, smul_sub]
    abel
  · have hb : (X.presheaf.map (homOfLE hle).op).hom
        ((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom b)
          = (X.presheaf.map (homOfLE (X.basicOpen_le g')).op).hom b :=
      (Functor.map_comp_apply X.presheaf _ _ b).symm
    rw [basicOpenD_map, hb, basicOpenD_map, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
    exact sub_eq_zero.mpr rfl

/-- The statement of `map_basicOpenD` on the preimage of `D(g')`. -/
theorem map_basicOpenD' (g g' : Γ(X, W)) (hle : X.basicOpen g' ≤ X.basicOpen g)
    (y : Γ(X, X.basicOpen g)) :
    (N.presheaf.map (homOfLE ((Opens.map a.base).map (homOfLE hle)).le).op).hom
        (basicOpenD f a N hWV hW hUW δ g y)
      = basicOpenD f a N hWV hW hUW δ g' ((X.presheaf.map (homOfLE hle).op).hom y) := by
  rw [map_basicOpenD f a N hWV hW hUW δ g g' hle (U := a ⁻¹ᵁ X.basicOpen g')
      ((Opens.map a.base).map (homOfLE hle)).le le_rfl,
    show homOfLE (le_refl (a ⁻¹ᵁ X.basicOpen g')) = 𝟙 _ from rfl, op_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- The derivation `basicOpenD` vanishes on the image of `Γ(S, V)`. -/
theorem basicOpenD_appLE_base (g : Γ(X, W)) (r : Γ(S, V)) :
    basicOpenD f a N hWV hW hUW δ g
        ((f.appLE V (X.basicOpen g) ((X.basicOpen_le g).trans hWV)).hom r) = 0 := by
  let := algebraAppLE f hWV
  let := moduleAppLE a N hUW
  let := moduleAppLEBase f a N hWV hUW
  have hδ : δ ((f.appLE V W hWV).hom r) = 0 := δ.map_algebraMap r
  rw [show (f.appLE V (X.basicOpen g) ((X.basicOpen_le g).trans hWV)).hom r
      = (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom ((f.appLE V W hWV).hom r) by
        rw [← CommRingCat.comp_apply, f.appLE_map], basicOpenD_map, hδ, map_zero]

/-- Pullback along `f` of a section restricted to a smaller open is pullback of the section. -/
private theorem appLE_restrict_apply {U U' : S.Opens} {Y : X.Opens} (hU : U ≤ U')
    (h : Y ≤ f ⁻¹ᵁ U) (h' : Y ≤ f ⁻¹ᵁ U') (x : Γ(S, U')) :
    (f.appLE U Y h).hom ((S.presheaf.map (homOfLE hU).op).hom x) = (f.appLE U' Y h').hom x := by
  rw [← CommRingCat.comp_apply, f.map_appLE]

/-- If a basic open of `W` lies over a basic open of `V`, the derivation `basicOpenD` vanishes on
the pullbacks of the sections over the latter. -/
theorem basicOpenD_appLE_basicOpen (hV : IsAffineOpen V) (g : Γ(X, W)) (s : Γ(S, V))
    (hgs : X.basicOpen g ≤ f ⁻¹ᵁ S.basicOpen s) (r : Γ(S, S.basicOpen s)) :
    basicOpenD f a N hWV hW hUW δ g
      ((f.appLE (S.basicOpen s) (X.basicOpen g) hgs).hom r) = 0 := by
  have hgV : X.basicOpen g ≤ f ⁻¹ᵁ V := (X.basicOpen_le g).trans hWV
  have hunit : IsUnit ((f.appLE V (X.basicOpen g) hgV).hom s) := by
    have h1 : IsUnit ((X.presheaf.map (homOfLE (X.basicOpen_le (f.app V s))).op).hom
        (f.app V s)) := X.toRingedSpace.isUnit_res_basicOpen _
    have h2 : X.basicOpen g ≤ X.basicOpen ((f.app V s)) := by
      rw [← Scheme.preimage_basicOpen]
      exact hgs
    have := h1.map (X.presheaf.map (homOfLE h2).op).hom
    rwa [← CommRingCat.comp_apply, ← Functor.map_comp,
      show (homOfLE (X.basicOpen_le (f.app V s))).op ≫ (homOfLE h2).op
        = (homOfLE (hgV.trans (le_refl (f ⁻¹ᵁ V)))).op from rfl] at this
  have := hV.isLocalization_basicOpen s
  obtain ⟨⟨x, c⟩, hc⟩ := IsLocalization.surj (Submonoid.powers s) r
  obtain ⟨n, hn⟩ := c.2
  have hcunit : IsUnit ((f.appLE V (X.basicOpen g) hgV).hom (c : Γ(S, V))) := by
    rw [← hn, map_pow]
    exact hunit.pow n
  have hmul : (f.appLE (S.basicOpen s) (X.basicOpen g) hgs).hom r
        * (f.appLE V (X.basicOpen g) hgV).hom (c : Γ(S, V))
      = (f.appLE V (X.basicOpen g) hgV).hom x := by
    rw [← appLE_restrict_apply f (S.basicOpen_le s) hgs hgV,
      ← appLE_restrict_apply f (S.basicOpen_le s) hgs hgV, ← map_mul]
    exact congrArg _ hc
  have hkey := basicOpenD_mul f a N hWV hW hUW δ g
    ((f.appLE (S.basicOpen s) (X.basicOpen g) hgs).hom r)
    ((f.appLE V (X.basicOpen g) hgV).hom (c : Γ(S, V)))
  rw [hmul, basicOpenD_appLE_base, basicOpenD_appLE_base, smul_zero, zero_add] at hkey
  exact (hcunit.map (a.appLE (X.basicOpen g) (a ⁻¹ᵁ X.basicOpen g) le_rfl).hom).smul_eq_zero.mp
    hkey.symm

/-- If a basic open of `W` lies over an open `V'` of `S`, the derivation `basicOpenD` vanishes on
the pullbacks of the sections over `V'`. -/
theorem basicOpenD_appLE (hV : IsAffineOpen V) (g : Γ(X, W)) {V' : S.Opens}
    (hgV' : X.basicOpen g ≤ f ⁻¹ᵁ V') (r : Γ(S, V')) :
    basicOpenD f a N hWV hW hUW δ g ((f.appLE V' (X.basicOpen g) hgV').hom r) = 0 := by
  have hgV : X.basicOpen g ≤ f ⁻¹ᵁ V := (X.basicOpen_le g).trans hWV
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨N.presheaf, N.isSheaf⟩
    (fun p : {p : Γ(X, W) × Γ(S, V) // X.basicOpen p.1 ≤ X.basicOpen g ∧
        X.basicOpen p.1 ≤ f ⁻¹ᵁ S.basicOpen p.2 ∧ S.basicOpen p.2 ≤ V'} ↦
      a ⁻¹ᵁ X.basicOpen p.1.1)
    (a ⁻¹ᵁ X.basicOpen g) (fun p ↦ homOfLE ((Opens.map a.base).map (homOfLE p.2.1)).le)
    (fun t ht ↦ ?_) _ 0 (fun p ↦ ?_)
  · obtain ⟨s, hsV', hsmem⟩ := hV.exists_basicOpen_le (V := V')
      ⟨f.base (a.base t), hgV' ht⟩ (hgV ht)
    obtain ⟨g'', hg''le, hg''mem⟩ := hW.exists_basicOpen_le
      (V := X.basicOpen g ⊓ f ⁻¹ᵁ S.basicOpen s) ⟨a.base t, ht, hsmem⟩
      (X.basicOpen_le g ht)
    exact Opens.mem_iSup.mpr
      ⟨⟨(g'', s), hg''le.trans inf_le_left, hg''le.trans inf_le_right, hsV'⟩, hg''mem⟩
  · rw [map_zero, map_basicOpenD' f a N hWV hW hUW δ g p.1.1 p.2.1,
      ← CommRingCat.comp_apply, f.appLE_map,
      ← appLE_restrict_apply f p.2.2.2 p.2.2.1 (p.2.1.trans hgV') r,
      basicOpenD_appLE_basicOpen f a N hWV hW hUW δ hV]

/-! ### Gluing the extensions over the basic opens of `W` -/

/-- For a section `x` of `𝒪_X` over an open `V₀`, there is exactly one section of `N` over `a⁻¹(V₀)`
whose restriction to the preimage of every basic open of `W` in `V₀` is the value of `basicOpenD` at
the restriction of `x`. -/
theorem existsUnique_glueD (V₀ : X.Opens) (x : Γ(X, V₀)) :
    ∃! u : Γ(N, a ⁻¹ᵁ V₀), ∀ (g : Γ(X, W)) (hg : X.basicOpen g ≤ V₀),
      (N.presheaf.map (homOfLE ((Opens.map a.base).map (homOfLE hg)).le).op).hom u
        = basicOpenD f a N hWV hW hUW δ g ((X.presheaf.map (homOfLE hg).op).hom x) := by
  have hcompat : TopCat.Presheaf.IsCompatible N.presheaf
      (fun g : {g : Γ(X, W) // X.basicOpen g ≤ V₀} ↦ a ⁻¹ᵁ X.basicOpen g.1)
      (fun g ↦ basicOpenD f a N hWV hW hUW δ g.1
        ((X.presheaf.map (homOfLE g.2).op).hom x)) := by
    intro i j
    have hmul : X.basicOpen (i.1 * j.1) = X.basicOpen i.1 ⊓ X.basicOpen j.1 :=
      X.basicOpen_mul _ _
    have hle₁ : X.basicOpen (i.1 * j.1) ≤ X.basicOpen i.1 := hmul.le.trans inf_le_left
    have hle₂ : X.basicOpen (i.1 * j.1) ≤ X.basicOpen j.1 := hmul.le.trans inf_le_right
    have hinf : a ⁻¹ᵁ X.basicOpen i.1 ⊓ a ⁻¹ᵁ X.basicOpen j.1
        ≤ a ⁻¹ᵁ X.basicOpen (i.1 * j.1) := by
      rw [hmul, Scheme.Hom.preimage_inf]
    have hx : (X.presheaf.map (homOfLE hle₁).op).hom
          ((X.presheaf.map (homOfLE i.2).op).hom x)
        = (X.presheaf.map (homOfLE hle₂).op).hom
          ((X.presheaf.map (homOfLE j.2).op).hom x) :=
      (Functor.map_comp_apply X.presheaf _ _ x).symm.trans
        (Functor.map_comp_apply X.presheaf (homOfLE j.2).op (homOfLE hle₂).op x)
    change (N.presheaf.map (homOfLE (inf_le_left :
          a ⁻¹ᵁ X.basicOpen i.1 ⊓ a ⁻¹ᵁ X.basicOpen j.1 ≤ _)).op).hom _
        = (N.presheaf.map (homOfLE (inf_le_right :
          a ⁻¹ᵁ X.basicOpen i.1 ⊓ a ⁻¹ᵁ X.basicOpen j.1 ≤ _)).op).hom _
    rw [map_basicOpenD f a N hWV hW hUW δ i.1 (i.1 * j.1) hle₁ inf_le_left hinf,
      map_basicOpenD f a N hWV hW hUW δ j.1 (i.1 * j.1) hle₂ inf_le_right hinf, hx]
  obtain ⟨u, hu, huniq⟩ := TopCat.Sheaf.existsUnique_gluing'
    (F := (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf _ T))
    (fun g : {g : Γ(X, W) // X.basicOpen g ≤ V₀} ↦ a ⁻¹ᵁ X.basicOpen g.1)
    (a ⁻¹ᵁ V₀) (fun g ↦ homOfLE ((Opens.map a.base).map (homOfLE g.2)).le)
    (preimage_le_iSup_preimage_basicOpen a hW hUW V₀) _ hcompat
  exact ⟨u, fun g hg ↦ hu ⟨g, hg⟩, fun v hv ↦ huniq v fun g ↦ hv g.1 g.2⟩

/-- The map from the sections of `𝒪_X` over an open `V₀` to those of `N` over `a⁻¹(V₀)` glued from
the extensions of `δ` to the basic opens of `W`. -/
noncomputable def glueD (V₀ : X.Opens) (x : Γ(X, V₀)) : Γ(N, a ⁻¹ᵁ V₀) :=
  (existsUnique_glueD f a N hWV hW hUW δ V₀ x).choose

/-- The restriction of `glueD` to the preimage of a basic open of `W` is `basicOpenD`. -/
theorem glueD_restrict (V₀ : X.Opens) (x : Γ(X, V₀)) (g : Γ(X, W))
    (hg : X.basicOpen g ≤ V₀) :
    (N.presheaf.map (homOfLE ((Opens.map a.base).map (homOfLE hg)).le).op).hom
        (glueD f a N hWV hW hUW δ V₀ x)
      = basicOpenD f a N hWV hW hUW δ g ((X.presheaf.map (homOfLE hg).op).hom x) :=
  (existsUnique_glueD f a N hWV hW hUW δ V₀ x).choose_spec.1 g hg

/-- The value of `glueD` is the only section with the restrictions of `glueD_restrict`. -/
theorem glueD_unique (V₀ : X.Opens) (x : Γ(X, V₀)) (u : Γ(N, a ⁻¹ᵁ V₀))
    (hu : ∀ (g : Γ(X, W)) (hg : X.basicOpen g ≤ V₀),
      (N.presheaf.map (homOfLE ((Opens.map a.base).map (homOfLE hg)).le).op).hom u
        = basicOpenD f a N hWV hW hUW δ g ((X.presheaf.map (homOfLE hg).op).hom x)) :
    u = glueD f a N hWV hW hUW δ V₀ x :=
  (existsUnique_glueD f a N hWV hW hUW δ V₀ x).choose_spec.2 u hu

/-- The map `glueD` is additive. -/
theorem glueD_add (V₀ : X.Opens) (x y : Γ(X, V₀)) :
    glueD f a N hWV hW hUW δ V₀ (x + y)
      = glueD f a N hWV hW hUW δ V₀ x + glueD f a N hWV hW hUW δ V₀ y := by
  refine (glueD_unique f a N hWV hW hUW δ V₀ (x + y) _ fun g hg ↦ ?_).symm
  rw [map_add, glueD_restrict, glueD_restrict, map_add, map_add]

/-- Pullback of sections of `𝒪_X` to `T` commutes with restriction to a basic open of `W`. -/
theorem appLE_restrict (V₀ : X.Opens) (x : Γ(X, V₀)) (g : Γ(X, W))
    (hg : X.basicOpen g ≤ V₀) :
    (T.presheaf.map (homOfLE ((Opens.map a.base).map (homOfLE hg)).le).op).hom
        ((a.appLE V₀ (a ⁻¹ᵁ V₀) le_rfl).hom x)
      = (a.appLE (X.basicOpen g) (a ⁻¹ᵁ X.basicOpen g) le_rfl).hom
        ((X.presheaf.map (homOfLE hg).op).hom x) := by
  rw [← CommRingCat.comp_apply, a.appLE_map, ← CommRingCat.comp_apply, a.map_appLE]

/-- The Leibniz rule for `glueD`. -/
theorem glueD_mul (V₀ : X.Opens) (x y : Γ(X, V₀)) :
    glueD f a N hWV hW hUW δ V₀ (x * y)
      = (a.appLE V₀ (a ⁻¹ᵁ V₀) le_rfl).hom x • glueD f a N hWV hW hUW δ V₀ y
        + (a.appLE V₀ (a ⁻¹ᵁ V₀) le_rfl).hom y • glueD f a N hWV hW hUW δ V₀ x := by
  refine (glueD_unique f a N hWV hW hUW δ V₀ (x * y) _ fun g hg ↦ ?_).symm
  rw [map_add, Scheme.Modules.map_smul, Scheme.Modules.map_smul, glueD_restrict, glueD_restrict,
    appLE_restrict, appLE_restrict, map_mul, basicOpenD_mul]

/-- The map `glueD` commutes with restriction of sections. -/
theorem glueD_map {V₀ V₁ : X.Opens} (hV : V₁ ≤ V₀) (x : Γ(X, V₀)) :
    (N.presheaf.map (homOfLE ((Opens.map a.base).map (homOfLE hV)).le).op).hom
        (glueD f a N hWV hW hUW δ V₀ x)
      = glueD f a N hWV hW hUW δ V₁ ((X.presheaf.map (homOfLE hV).op).hom x) := by
  refine glueD_unique f a N hWV hW hUW δ V₁ _ _ fun g hg ↦ ?_
  rw [← Functor.map_comp_apply,
    show (homOfLE ((Opens.map a.base).map (homOfLE hV)).le).op
        ≫ (homOfLE ((Opens.map a.base).map (homOfLE hg)).le).op
      = (homOfLE ((Opens.map a.base).map (homOfLE (hg.trans hV))).le).op from rfl,
    glueD_restrict, ← Functor.map_comp_apply]
  rfl

/-- The map `glueD` vanishes on the pullbacks of the sections of `𝒪_S`. -/
theorem glueD_app (hV : IsAffineOpen V) (V' : S.Opens) (r : Γ(S, V')) :
    glueD f a N hWV hW hUW δ (f ⁻¹ᵁ V') ((f.app V').hom r) = 0 := by
  refine (glueD_unique f a N hWV hW hUW δ (f ⁻¹ᵁ V') _ 0 fun g hg ↦ ?_).symm
  rw [map_zero, show (X.presheaf.map (homOfLE hg).op).hom ((f.app V').hom r)
      = (f.appLE V' (X.basicOpen g) hg).hom r by rw [← CommRingCat.comp_apply]; rfl,
    basicOpenD_appLE f a N hWV hW hUW δ hV]

/-! ### The sheaf derivation attached to `δ` -/

/-- The map `glueD` as an additive map to the sections of `a_* N`. -/
noncomputable def glueDHom (V₀ : X.Opens) :
    Γ(X, V₀) →+ Γ((Scheme.Modules.pushforward a).obj N, V₀) :=
  AddMonoidHom.mk' (glueD f a N hWV hW hUW δ V₀) (glueD_add f a N hWV hW hUW δ V₀)

/-- The Leibniz rule for `glueDHom`. -/
theorem glueDHom_mul (V₀ : X.Opens) (x y : Γ(X, V₀)) :
    glueDHom f a N hWV hW hUW δ V₀ (x * y)
      = x • glueDHom f a N hWV hW hUW δ V₀ y + y • glueDHom f a N hWV hW hUW δ V₀ x := by
  change glueD f a N hWV hW hUW δ V₀ (x * y)
      = (a.app V₀).hom x • glueD f a N hWV hW hUW δ V₀ y
        + (a.app V₀).hom y • glueD f a N hWV hW hUW δ V₀ x
  rw [glueD_mul, a.app_eq_appLE]

/-- The map `glueDHom` commutes with restriction of sections. -/
theorem glueDHom_map {V₀ V₁ : (X.Opens)ᵒᵖ} (h : V₀ ⟶ V₁) (x : Γ(X, V₀.unop)) :
    (((Scheme.Modules.pushforward a).obj N).presheaf.map h).hom
        (glueDHom f a N hWV hW hUW δ V₀.unop x)
      = glueDHom f a N hWV hW hUW δ V₁.unop ((X.presheaf.map h).hom x) :=
  glueD_map f a N hWV hW hUW δ h.unop.le x

/-- The map `glueDHom` vanishes on the pullbacks of the sections of `𝒪_S`. -/
theorem glueDHom_app (hV : IsAffineOpen V) (V' : S.Opens) (r : Γ(S, V')) :
    glueDHom f a N hWV hW hUW δ (f ⁻¹ᵁ V') ((f.app V').hom r) = 0 :=
  glueD_app f a N hWV hW hUW δ hV V' r

/-- The map `glueDHom` vanishes on the image of `f⁻¹ 𝒪_S`. -/
theorem glueDHom_inverseImageStructureApp (hV : IsAffineOpen V) (V₀ : (X.Opens)ᵒᵖ)
    (t : (inverseImageSheaf (ringedSpaceHom f)).obj.obj V₀) :
    glueDHom f a N hWV hW hUW δ V₀.unop ((inverseImageStructureApp f V₀).hom t) = 0 :=
  apply_inverseImageStructureApp_eq_zero f ((Scheme.Modules.pushforward a).obj N)
    (glueDHom f a N hWV hW hUW δ) (glueDHom_mul f a N hWV hW hUW δ)
    (fun h x ↦ glueDHom_map f a N hWV hW hUW δ h x)
    (glueDHom_app f a N hWV hW hUW δ hV) V₀ t

/-- The derivation of `𝒪_X` over `f⁻¹ 𝒪_S` with values in `a_* N` given by `δ`. -/
noncomputable def glueDerivation (hV : IsAffineOpen V) :
    PresheafOfModulesOfCommRing.Derivation' ((Scheme.Modules.pushforward a).obj N).val
      (inverseImageStructureMap (ringedSpaceHom f)).hom where
  d {V₀} := glueDHom f a N hWV hW hUW δ V₀.unop
  d_mul {V₀} x y := glueDHom_mul f a N hWV hW hUW δ V₀.unop x y
  d_map {_ _} h x := (glueDHom_map f a N hWV hW hUW δ h x).symm
  d_app {V₀} t := glueDHom_inverseImageStructureApp f a N hWV hW hUW δ hV V₀ t

/-! ### Existence of the morphism attached to a derivation -/

/-- On the sections over `W`, the map `glueD` is `δ`. -/
theorem map_glueD_top (b : Γ(X, W)) :
    (N.presheaf.map (homOfLE hUW).op).hom (glueD f a N hWV hW hUW δ W b) = δ b := by
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨N.presheaf, N.isSheaf⟩
    (fun g : {g : Γ(X, W) // X.basicOpen g ≤ W} ↦ a ⁻¹ᵁ X.basicOpen g.1) ⊤
    (fun _ ↦ homOfLE le_top)
    (hUW.trans (preimage_le_iSup_preimage_basicOpen a hW hUW W)) _ _ fun g ↦ ?_
  rw [← basicOpenD_map f a N hWV hW hUW δ g.1 b,
    ← glueD_restrict f a N hWV hW hUW δ W b g.1 (X.basicOpen_le g.1),
    ← Functor.map_comp_apply]
  rfl

include hWV hW in
/-- Every derivation of `Γ(X, W)` over `Γ(S, V)` with values in `Γ(T, N)` comes from a morphism `a^*
Ω_{X/S} ⟶ N`. -/
theorem exists_hom_pullbackCotangentSheaf (hV : IsAffineOpen V) :
    ∃ φ : pullbackCotangentSheaf f a ⟶ N,
      ∀ b : Γ(X, W), φ.app ⊤ (pullbackD f a W hUW b) = δ b := by
  obtain ⟨ψ, hψ, -⟩ := DCAG.Sheaves.Differentials.universalDerivation_isUniversal
    (inverseImageSheaf (ringedSpaceHom f)) _ (inverseImageStructureMap (ringedSpaceHom f))
    ((Scheme.Modules.pushforward a).obj N) (glueDerivation f a N hWV hW hUW δ hV)
  refine ⟨(pullbackCotangentSheafHomEquiv f a N).symm ψ, fun b ↦ ?_⟩
  have hψφ : pullbackCotangentSheafHomEquiv f a N
      ((pullbackCotangentSheafHomEquiv f a N).symm ψ) = ψ := Equiv.apply_symm_apply _ _
  have hkey : ((pullbackCotangentSheafHomEquiv f a N).symm ψ).app (a ⁻¹ᵁ W)
        (pullbackD f a W (le_refl (a ⁻¹ᵁ W)) b)
      = glueD f a N hWV hW hUW δ W b := by
    rw [pullbackD_self, ← pullbackCotangentSheafHomEquiv_app, hψφ]
    exact PresheafOfModulesOfCommRing.Derivation.congr_d hψ b
  rw [← map_pullbackD f a W (le_refl (a ⁻¹ᵁ W)) hUW hUW b,
    app_naturality ((pullbackCotangentSheafHomEquiv f a N).symm ψ) hUW, hkey, map_glueD_top]

include hWV hW in
/-- Let `W` be an affine open of `X` over an affine open `V` of `S` that contains the image of `a :
T ⟶ X`. Every derivation of `Γ(X, W)` over `Γ(S, V)` with values in `Γ(T, N)` comes from exactly one
morphism `a^* Ω_{X/S} ⟶ N`. -/
theorem existsUnique_hom_pullbackCotangentSheaf (hV : IsAffineOpen V) :
    ∃! φ : pullbackCotangentSheaf f a ⟶ N,
      ∀ b : Γ(X, W), φ.app ⊤ (pullbackD f a W hUW b) = δ b := by
  obtain ⟨φ, hφ⟩ := exists_hom_pullbackCotangentSheaf f a N hWV hW hUW δ hV
  exact ⟨φ, hφ, fun ψ hψ ↦ pullbackCotangentSheaf_hom_ext f a N hW hUW
    fun b ↦ (hψ b).trans (hφ b).symm⟩

end Extension

end DCAG.Smooth

end
