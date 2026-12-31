/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Coherent/HomColimit/Surjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.CohomologyOfSchemes.Coherent.HomColimit.IdealPowerBridge

/-!
# Extending sections from the complement of `V(I)` to powers of `I`

Let `X` be a quasi-compact scheme, `I` an ideal sheaf of finite type with complement `U = X \ V(I)`,
and `F` a quasi-coherent module without `I`-power torsion.

## Main definitions

* `DCAG.AlgebraicGeometry.IdealPowerColimit.IsValue`: for a section `s` of `F` over `U` and a
  function `a`, a section `y` that agrees with `a • s` where both are defined
* `DCAG.AlgebraicGeometry.IdealPowerColimit.NoIdealTorsion`: no nonzero section over an affine open
  is annihilated by a power of `I`
* `DCAG.AlgebraicGeometry.IdealPowerColimit.homOfSections`: a morphism of modules from linear maps
  of sections

## Main results

* `DCAG.AlgebraicGeometry.IdealPowerColimit.exists_hom_idealPow_app_oneSection_eq`: every section of
  `F` over `U` is the image of `1` under a morphism `I ^ n ⟶ F`; the second assertion of [Stacks,
  Tag 01PQ] for such `F`.

## References

* [Stacks Project, Tag 01PQ](https://stacks.math.columbia.edu/tag/01PQ)
* [Stacks Project, Tag 01PM](https://stacks.math.columbia.edu/tag/01PM)
* [Stacks Project, Tag 01YB](https://stacks.math.columbia.edu/tag/01YB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.IdealPower
open DCAG.AlgebraicGeometry.GabberColimit (res_res res_self)
open DCAG.AlgebraicGeometry.QcqsLocalization

universe u

namespace DCAG.AlgebraicGeometry.IdealPowerColimit

variable {X : Scheme.{u}} {I : X.IdealSheafData} {F : X.Modules}

/-- Let `s` be a section of `F` over `X \ V(I)` and `a` a function on `V`. A section `y` over `W` is
a value of `a • s` if it restricts to `a • s` on every open in `W`, `V` and `X \ V(I)`. -/
def IsValue (s : Γ(F, (I.support.compl : X.Opens))) {V : X.Opens} (a : Γ(X, V)) {W : X.Opens}
    (y : Γ(F, W)) : Prop :=
  ∀ (W' : X.Opens) (h1 : W' ≤ W) (h2 : W' ≤ (I.support.compl : X.Opens)) (h3 : W' ≤ V),
    F.presheaf.map (homOfLE h1).op y
      = X.presheaf.map (homOfLE h3).op a • F.presheaf.map (homOfLE h2).op s

variable {s : Γ(F, (I.support.compl : X.Opens))}

/-- The section `oneSection I n` is `1`. -/
theorem val_oneSection (I : X.IdealSheafData) (n : ℕ) :
    ((oneSection I n).1 : Γ(X, (I.support.compl : X.Opens)))
      = (1 : Γ(X, (I.support.compl : X.Opens))) := rfl

/-- The restriction of a value is a value. -/
theorem IsValue.res {V : X.Opens} {a : Γ(X, V)} {W : X.Opens} {y : Γ(F, W)}
    (h : IsValue s a y) {W₀ : X.Opens} (hW₀ : W₀ ≤ W) :
    IsValue s a (F.presheaf.map (homOfLE hW₀).op y) := by
  intro W' h1 h2 h3
  rw [res_res F hW₀ h1, h W' (h1.trans hW₀) h2 h3]

/-- A value of `a • s` is a value for the restriction of `a`. -/
theorem IsValue.restrictScalar {V V₀ : X.Opens} {a : Γ(X, V)} {W : X.Opens} {y : Γ(F, W)}
    (h : IsValue s a y) (hV : V₀ ≤ V) :
    IsValue s (X.presheaf.map (homOfLE hV).op a) y := by
  intro W' h1 h2 h3
  rw [h W' h1 h2 (h3.trans hV), presheaf_map_map h3 hV (h3.trans hV) a]

/-- A section over `W` that is a value for the restriction of `a` to `W` is a value for `a`. -/
theorem IsValue.ofRestrictScalar {V W : X.Opens} {a : Γ(X, V)} (hWV : W ≤ V) {y : Γ(F, W)}
    (h : IsValue s (X.presheaf.map (homOfLE hWV).op a) y) : IsValue s a y := by
  intro W' h1 h2 h3
  rw [h W' h1 h2 h1, presheaf_map_map h1 hWV h3 a]

/-- Zero is a value of `0 • s`. -/
theorem isValue_zero (s : Γ(F, (I.support.compl : X.Opens))) (V W : X.Opens) :
    IsValue s (0 : Γ(X, V)) (0 : Γ(F, W)) := by
  intro W' h1 h2 h3
  rw [map_zero, map_zero, zero_smul]

/-- The sum of values is a value for the sum. -/
theorem IsValue.add {V W : X.Opens} {a₁ a₂ : Γ(X, V)} {y₁ y₂ : Γ(F, W)}
    (h₁ : IsValue s a₁ y₁) (h₂ : IsValue s a₂ y₂) : IsValue s (a₁ + a₂) (y₁ + y₂) := by
  intro W' h1 h2 h3
  rw [map_add, h₁ W' h1 h2 h3, h₂ W' h1 h2 h3, map_add, add_smul]

/-- A multiple of a value is a value for the multiple. -/
theorem IsValue.smul {V : X.Opens} {a : Γ(X, V)} {y : Γ(F, V)} (h : IsValue s a y)
    (r : Γ(X, V)) : IsValue s (r * a) (r • y) := by
  intro W' h1 h2 h3
  rw [F.map_smul (homOfLE h1), h W' h1 h2 h3, smul_smul, map_mul]

/-- A module has no `I`-power torsion if no nonzero section over an affine open is annihilated by a
power of `I`. -/
def NoIdealTorsion (I : X.IdealSheafData) (F : X.Modules) : Prop :=
  ∀ (N : ℕ) (V : X.affineOpens) (y : Γ(F, V.1)),
    (∀ a ∈ (I.ideal V ^ N : Ideal Γ(X, V.1)), a • y = 0) → y = 0

/-- Let `F` have no `I`-power torsion. A section that is zero on every open in `X \ V(I)` is
zero. -/
theorem eq_zero_of_res_compl_eq_zero [F.IsQuasicoherent]
    (hFT : ∀ V : X.affineOpens, (I.ideal V).FG) (hTF : NoIdealTorsion I F)
    {V : X.Opens} (y : Γ(F, V))
    (h : ∀ (W : X.Opens) (hWV : W ≤ V), W ≤ (I.support.compl : X.Opens) →
      F.presheaf.map (homOfLE hWV).op y = 0) :
    y = 0 := by
  refine eq_zero_of_restrict_affineOpens_eq_zero y fun V' hV' ↦ ?_
  set y' := F.presheaf.map (homOfLE hV').op y with hy'
  have key : ∀ f ∈ I.ideal V', ∃ k : ℕ, f ^ k • y' = 0 := by
    intro f hf
    have hDU : X.basicOpen f ≤ (I.support.compl : X.Opens) :=
      basicOpen_le_compl_support I V' hf
    have hres : F.presheaf.map (homOfLE (X.basicOpen_le f)).op y' = 0 := by
      rw [hy', res_res F hV' (X.basicOpen_le f)]
      exact h _ _ hDU
    exact exists_pow_smul_eq_zero_of_res_eq_zero_of_isCompact F V'.2.isCompact f rfl
      (X.basicOpen_le f) y' hres
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (J := (Submodule.span Γ(X, V'.1) {y'}).annihilator)
    (fun f hf ↦ by
      obtain ⟨k, hk⟩ := key f hf
      exact ⟨k, (Submodule.mem_annihilator_span_singleton _ _).mpr hk⟩) (hFT V')
  exact hTF N V' y' fun a ha ↦ (Submodule.mem_annihilator_span_singleton _ _).mp (hN ha)

/-- Let `F` have no `I`-power torsion. Two values of `a • s` over the same open `W ≤ V` are
equal. -/
theorem IsValue.unique [F.IsQuasicoherent] (hFT : ∀ V : X.affineOpens, (I.ideal V).FG)
    (hTF : NoIdealTorsion I F) {V W : X.Opens} {a : Γ(X, V)} (hWV : W ≤ V) {y₁ y₂ : Γ(F, W)}
    (h₁ : IsValue s a y₁) (h₂ : IsValue s a y₂) : y₁ = y₂ := by
  refine sub_eq_zero.mp (eq_zero_of_res_compl_eq_zero hFT hTF (y₁ - y₂) fun W' hW' hW'U ↦ ?_)
  rw [map_sub, h₁ W' hW' hW'U (hW'.trans hWV), h₂ W' hW' hW'U (hW'.trans hWV), sub_self]

/-- The restriction from `P` to `W` of the product of the restrictions of `a` and `s` to `P`. -/
private theorem map_smul_map_map {V U P W : X.Opens} (hWP : W ≤ P) (hPV : P ≤ V) (hPU : P ≤ U)
    (hWV : W ≤ V) (hWU : W ≤ U) (a : Γ(X, V)) (s : Γ(F, U)) :
    F.presheaf.map (homOfLE hWP).op
        (X.presheaf.map (homOfLE hPV).op a • F.presheaf.map (homOfLE hPU).op s)
      = X.presheaf.map (homOfLE hWV).op a • F.presheaf.map (homOfLE hWU).op s := by
  rw [F.map_smul, presheaf_map_map hWP hPV hWV, res_res F hPU hWP s]

/-- A section over `V` is a value of `a • s` if it restricts to `a • s` on `V ⊓ (X \ V(I))`. -/
theorem isValue_of_res_inf {V : X.Opens} {a : Γ(X, V)} {y : Γ(F, V)}
    (h : F.presheaf.map
          (homOfLE (inf_le_left : V ⊓ (I.support.compl : X.Opens) ≤ V)).op y
        = X.presheaf.map
            (homOfLE (inf_le_left : V ⊓ (I.support.compl : X.Opens) ≤ V)).op a •
          F.presheaf.map (homOfLE (inf_le_right : V ⊓ (I.support.compl : X.Opens)
            ≤ (I.support.compl : X.Opens))).op s) :
    IsValue s a y := by
  intro W' h1 h2 h3
  have hWP : W' ≤ V ⊓ (I.support.compl : X.Opens) := le_inf h1 h2
  rw [← res_res F inf_le_left hWP y, h]
  exact map_smul_map_map hWP inf_le_left inf_le_right h3 h2 a s

/-- In an affine open `V`, the complement of `V(I)` is the union of the basic opens of generators of
`I(V)`. -/
theorem inf_compl_eq_iSup_basicOpen (I : X.IdealSheafData) (V : X.affineOpens)
    (G : Finset Γ(X, V.1)) (hG : Ideal.span (G : Set Γ(X, V.1)) = I.ideal V) :
    (V.1 ⊓ (I.support.compl : X.Opens) : X.Opens)
      = ⨆ f : G, X.basicOpen (f : Γ(X, V.1)) := by
  refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun f ↦ le_inf (X.basicOpen_le _)
    (basicOpen_le_compl_support I V (hG ▸ Ideal.subset_span f.2)))
  obtain ⟨hxV, hxU⟩ := hx
  have hz : x ∉ X.zeroLocus (U := V.1) (I.ideal V : Set Γ(X, V.1)) := fun h ↦
    hxU ((Scheme.IdealSheafData.mem_support_iff_of_mem hxV).mpr h)
  rw [← hG, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff] at hz
  push Not at hz
  obtain ⟨f, hfG, hxf⟩ := hz
  exact Opens.mem_iSup.mpr ⟨⟨f, hfG⟩, hxf⟩

/-- In an affine open on which `I` is finitely generated, the complement of `V(I)` is
quasi-compact. -/
theorem isCompact_inf_compl (I : X.IdealSheafData) (V : X.affineOpens)
    (hFG : (I.ideal V).FG) :
    IsCompact ((V.1 ⊓ (I.support.compl : X.Opens) : X.Opens) : Set X) := by
  obtain ⟨G, hG⟩ := hFG
  rw [inf_compl_eq_iSup_basicOpen I V G hG, Opens.coe_iSup]
  exact isCompact_iUnion fun f ↦ (V.2.basicOpen (f : Γ(X, V.1))).isCompact

/-- Let `V` be an affine open on which `I` is finitely generated. For every `f ∈ I(V)` some
`f ^ n • s` has a value over `V`. -/
theorem exists_isValue_pow [F.IsQuasicoherent] (s : Γ(F, (I.support.compl : X.Opens)))
    (V : X.affineOpens) (hFG : (I.ideal V).FG) {f : Γ(X, V.1)} (hf : f ∈ I.ideal V) :
    ∃ (n : ℕ) (y : Γ(F, V.1)), IsValue s (f ^ n) y := by
  have hPV : (V.1 ⊓ (I.support.compl : X.Opens) : X.Opens) ≤ V.1 := inf_le_left
  have hPU : (V.1 ⊓ (I.support.compl : X.Opens) : X.Opens)
      ≤ (I.support.compl : X.Opens) := inf_le_right
  have hDfV : X.basicOpen f ≤ V.1 := X.basicOpen_le f
  have hDfU : X.basicOpen f ≤ (I.support.compl : X.Opens) :=
    basicOpen_le_compl_support I V hf
  have hDfP : X.basicOpen f ≤ (V.1 ⊓ (I.support.compl : X.Opens) : X.Opens) :=
    le_inf hDfV hDfU
  obtain ⟨k, y₀, hy₀⟩ := exists_eq_pow_smul_of_isAffineOpen F V.2 f rfl hDfV
    (F.presheaf.map (homOfLE hDfU).op s)
  set fP := X.presheaf.map (homOfLE hPV).op f with hfP
  set sP := F.presheaf.map (homOfLE hPU).op s with hsP
  set d := F.presheaf.map (homOfLE hPV).op y₀ - fP ^ k • sP with hdef
  have hd : F.presheaf.map (homOfLE hDfP).op d = 0 := by
    rw [hdef, map_sub, res_res F hPV hDfP y₀, hfP, ← map_pow,
      map_smul_map_map hDfP hPV hPU hDfV hDfU, hy₀, map_pow, sub_self]
  have hbo : X.basicOpen f = X.basicOpen fP := by
    rw [hfP, Scheme.basicOpen_res]
    exact (inf_eq_right.mpr hDfP).symm
  obtain ⟨m, hm⟩ := exists_pow_smul_eq_zero_of_res_eq_zero_of_isCompact F
    (isCompact_inf_compl I V hFG) fP hbo hDfP d hd
  refine ⟨m + k, f ^ m • y₀, isValue_of_res_inf ?_⟩
  rw [hdef, smul_sub, sub_eq_zero] at hm
  rw [F.map_smul (homOfLE hPV), map_pow, ← hfP, hm, smul_smul, ← pow_add, map_pow, ← hfP]

/-- The ideal of functions `a` on `V` such that `a • s` has a value over `V`. -/
def valueIdeal (s : Γ(F, (I.support.compl : X.Opens))) (V : X.Opens) :
    Ideal Γ(X, V) where
  carrier := {a | ∃ y : Γ(F, V), IsValue s a y}
  add_mem' := fun ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ ↦ ⟨y₁ + y₂, h₁.add h₂⟩
  zero_mem' := ⟨0, isValue_zero s V V⟩
  smul_mem' := fun r _ h ↦ by
    obtain ⟨y, hy⟩ := h
    exact ⟨r • y, by rw [smul_eq_mul]; exact hy.smul r⟩

/-- For an affine open `V` on which `I` is finitely generated, a power of `I(V)` lies in
`valueIdeal s V`. -/
theorem exists_pow_le_valueIdeal [F.IsQuasicoherent] (s : Γ(F, (I.support.compl : X.Opens)))
    (V : X.affineOpens) (hFG : (I.ideal V).FG) :
    ∃ N : ℕ, (I.ideal V ^ N : Ideal Γ(X, V.1)) ≤ valueIdeal s V.1 :=
  Ideal.exists_pow_le_of_le_radical_of_fg
    (fun f hf ↦ by
      obtain ⟨n, y, hy⟩ := exists_isValue_pow s V hFG hf
      exact ⟨n, y, hy⟩) hFG

/-- If `I(W) ^ N` lies in `valueIdeal s W`, then `I(V) ^ N` lies in `valueIdeal s V` for every
affine open `V ≤ W`. -/
theorem pow_le_valueIdeal_of_le (s : Γ(F, (I.support.compl : X.Opens))) {V W : X.affineOpens}
    (hVW : V.1 ≤ W.1) {N : ℕ} (h : (I.ideal W ^ N : Ideal Γ(X, W.1)) ≤ valueIdeal s W.1) :
    (I.ideal V ^ N : Ideal Γ(X, V.1)) ≤ valueIdeal s V.1 := by
  rw [← map_idealPow I N hVW, Ideal.map_le_iff_le_comap]
  intro b hb
  rw [Ideal.mem_comap]
  obtain ⟨y, hy⟩ := h hb
  exact ⟨F.presheaf.map (homOfLE hVW).op y, (hy.res hVW).restrictScalar hVW⟩

/-- On a quasi-compact scheme there are `N` and an affine open cover such that `I(W) ^ N` lies in
`valueIdeal s W` for every member `W`. -/
theorem exists_forall_pow_le_valueIdeal [CompactSpace X] [F.IsQuasicoherent]
    (hFT : ∀ V : X.affineOpens, (I.ideal V).FG)
    (s : Γ(F, (I.support.compl : X.Opens))) :
    ∃ (N : ℕ) (c : Set X.affineOpens),
      (Set.univ : Set X) = ⋃ i ∈ c, ((i : X.affineOpens) : Set X) ∧
        ∀ W ∈ c, (I.ideal W ^ N : Ideal Γ(X, W.1)) ≤ valueIdeal s W.1 := by
  classical
  obtain ⟨c, hcfin, hcov⟩ :=
    isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.mp
      (⟨isCompact_univ, isOpen_univ⟩ :
        IsCompact (Set.univ : Set X) ∧ IsOpen (Set.univ : Set X))
  choose Nf hNf using fun V : X.affineOpens ↦ exists_pow_le_valueIdeal s V (hFT V)
  refine ⟨hcfin.toFinset.sup Nf, c, hcov, fun W hW ↦ ?_⟩
  exact le_trans (Ideal.pow_le_pow_right (Finset.le_sup (hcfin.mem_toFinset.mpr hW))) (hNf W)

/-- Let `F` have no `I`-power torsion. If `a • s` has values over the members of an open cover of
`V`, then it has one over `V`. -/
theorem exists_isValue_of_iSup [F.IsQuasicoherent] (hFT : ∀ V : X.affineOpens, (I.ideal V).FG)
    (hTF : NoIdealTorsion I F) (s : Γ(F, (I.support.compl : X.Opens))) {V : X.Opens}
    (a : Γ(X, V)) {ι : Type u} (W : ι → X.Opens) (hWV : ∀ i, W i ≤ V) (hcov : V ≤ ⨆ i, W i)
    (hy : ∀ i, ∃ y : Γ(F, W i), IsValue s a y) :
    ∃ y : Γ(F, V), IsValue s a y := by
  classical
  choose y hy using hy
  have hcompat : TopCat.Presheaf.IsCompatible F.presheaf W y := by
    intro i j
    change F.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (y i) =
      F.presheaf.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op (y j)
    exact IsValue.unique hFT hTF (le_trans (inf_le_left : W i ⊓ W j ≤ W i) (hWV i))
      ((hy i).res inf_le_left) ((hy j).res inf_le_right)
  obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing' (F := ⟨F.presheaf, F.isSheaf⟩) W V
    (fun i ↦ homOfLE (hWV i)) hcov y hcompat
  refine ⟨g, fun W' h1 h2 h3 ↦ sub_eq_zero.mp (eq_zero_of_locally_zero _ fun x hx ↦ ?_)⟩
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (hcov (h1 hx))
  refine ⟨W' ⊓ W i, inf_le_left, ⟨hx, hxi⟩, ?_⟩
  have eg : F.presheaf.map (homOfLE (inf_le_left : W' ⊓ W i ≤ W')).op
        (F.presheaf.map (homOfLE h1).op g)
      = F.presheaf.map (homOfLE (inf_le_right : W' ⊓ W i ≤ W i)).op (y i) := by
    rw [res_res F h1 inf_le_left g, ← hg i]
    exact (res_res F (hWV i) inf_le_right g).symm
  have ea := map_smul_map_map (F := F) (inf_le_left : W' ⊓ W i ≤ W') h3 h2
    (inf_le_left.trans h3) (inf_le_left.trans h2) a s
  rw [map_sub, sub_eq_zero, eg, ea]
  exact hy i (W' ⊓ W i) inf_le_right (le_trans inf_le_left h2) (le_trans inf_le_left h3)

/-- Let `F` have no `I`-power torsion and `I(W) ^ N ≤ valueIdeal s W` for the members of an affine
open cover. Then `t • s` has a value for every section `t` of `I ^ N`. -/
theorem exists_isValue_of_mem_idealPow [F.IsQuasicoherent]
    (hFT : ∀ V : X.affineOpens, (I.ideal V).FG) (hTF : NoIdealTorsion I F)
    (s : Γ(F, (I.support.compl : X.Opens))) {N : ℕ} {c : Set X.affineOpens}
    (hcov : (Set.univ : Set X) = ⋃ i ∈ c, ((i : X.affineOpens) : Set X))
    (hmem : ∀ W ∈ c, (I.ideal W ^ N : Ideal Γ(X, W.1)) ≤ valueIdeal s W.1)
    (V : X.Opens) (t : Γ(idealPow I N, V)) :
    ∃ y : Γ(F, V), IsValue s (t.1 : Γ(X, V)) y := by
  classical
  have hWV : ∀ i : {W : X.Opens // W ≤ V ∧ IsAffineOpen W ∧
      ∃ W' ∈ c, W ≤ (W' : X.affineOpens).1}, (i : X.Opens) ≤ V := fun i ↦ i.2.1
  have hcovι : V ≤ ⨆ i : {W : X.Opens // W ≤ V ∧ IsAffineOpen W ∧
      ∃ W' ∈ c, W ≤ (W' : X.affineOpens).1}, (i : X.Opens) := by
    intro x hx
    obtain ⟨W, hWc, hxW⟩ : ∃ W ∈ c, x ∈ (W : X.affineOpens).1 := by
      have hmem' : x ∈ ⋃ i ∈ c, ((i : X.affineOpens) : Set X) := hcov ▸ Set.mem_univ x
      simpa using hmem'
    obtain ⟨-, ⟨V', hV'aff, rfl⟩, hxV', hV'sub⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open
        (show x ∈ ((V ⊓ (W : X.affineOpens).1 : X.Opens) : Set X) from ⟨hx, hxW⟩)
        (V ⊓ (W : X.affineOpens).1).isOpen
    exact Opens.mem_iSup.mpr
      ⟨⟨V', fun z hz ↦ (hV'sub hz).1, hV'aff, W, hWc, fun z hz ↦ (hV'sub hz).2⟩, hxV'⟩
  refine exists_isValue_of_iSup hFT hTF s _ _ hWV hcovι fun i ↦ ?_
  obtain ⟨hiV, hiaff, W, hWc, hiW⟩ := i.2
  have hmemi : ((((idealPow I N).presheaf.map (homOfLE hiV).op t) : _).1 : Γ(X, (i : X.Opens)))
      ∈ (I.ideal ⟨(i : X.Opens), hiaff⟩ ^ N : Ideal Γ(X, (i : X.Opens))) :=
    le_of_eq (obj_idealPow_affineOpen I N ⟨(i : X.Opens), hiaff⟩)
      ((idealPow I N).presheaf.map (homOfLE hiV).op t).2
  obtain ⟨y, hy⟩ := pow_le_valueIdeal_of_le s (V := ⟨(i : X.Opens), hiaff⟩) (W := W) hiW
    (hmem W hWc) hmemi
  exact ⟨y, hy.ofRestrictScalar hiV⟩

/-- The morphism of modules given by linear maps of sections that commute with restriction. -/
def homOfSections (M N : X.Modules)
    (f : ∀ V : X.Opens, Γ(M, V) →ₗ[Γ(X, V)] Γ(N, V))
    (hnat : ∀ (V W : X.Opens) (h : W ≤ V) (x : Γ(M, V)),
      N.presheaf.map (homOfLE h).op (f V x) = f W (M.presheaf.map (homOfLE h).op x)) :
    M ⟶ N :=
  ⟨{  app := fun V ↦ ModuleCat.ofHom (f V.unop)
      naturality := fun {V W} g ↦ by
        ext x
        exact (hnat V.unop W.unop g.unop.le x).symm }⟩

/-- The morphism `homOfSections M N f hnat` is `f V` on the sections over `V`. -/
@[simp] theorem homOfSections_app (M N : X.Modules)
    (f : ∀ V : X.Opens, Γ(M, V) →ₗ[Γ(X, V)] Γ(N, V))
    (hnat : ∀ (V W : X.Opens) (h : W ≤ V) (x : Γ(M, V)),
      N.presheaf.map (homOfLE h).op (f V x) = f W (M.presheaf.map (homOfLE h).op x))
    (V : X.Opens) (x : Γ(M, V)) :
    (homOfSections M N f hnat).app V x = f V x := rfl

/-- The morphism `I ^ N ⟶ F` that maps `t` to the value of `t • s`, if these exist. -/
def valueHom [F.IsQuasicoherent] (hFT : ∀ V : X.affineOpens, (I.ideal V).FG)
    (hTF : NoIdealTorsion I F) (s : Γ(F, (I.support.compl : X.Opens))) (N : ℕ)
    (hex : ∀ (V : X.Opens) (t : Γ(idealPow I N, V)),
      ∃ y : Γ(F, V), IsValue s (t.1 : Γ(X, V)) y) :
    idealPow I N ⟶ F :=
  homOfSections _ _
    (fun V ↦
      { toFun := fun t ↦ (hex V t).choose
        map_add' := fun t₁ t₂ ↦ IsValue.unique hFT hTF le_rfl (hex V (t₁ + t₂)).choose_spec
          ((hex V t₁).choose_spec.add (hex V t₂).choose_spec)
        map_smul' := fun r t ↦ by
          refine IsValue.unique hFT hTF le_rfl (hex V (r • t)).choose_spec ?_
          exact (hex V t).choose_spec.smul r })
    (fun V W h t ↦ IsValue.unique hFT hTF (le_refl W)
      (((hex V t).choose_spec.res h).restrictScalar h)
      ((hex W ((idealPow I N).presheaf.map (homOfLE h).op t)).choose_spec))

/-- The image of `t` under `valueHom` is a value of `t • s`. -/
theorem isValue_valueHom_app [F.IsQuasicoherent] (hFT : ∀ V : X.affineOpens, (I.ideal V).FG)
    (hTF : NoIdealTorsion I F) (s : Γ(F, (I.support.compl : X.Opens))) (N : ℕ)
    (hex : ∀ (V : X.Opens) (t : Γ(idealPow I N, V)),
      ∃ y : Γ(F, V), IsValue s (t.1 : Γ(X, V)) y)
    (V : X.Opens) (t : Γ(idealPow I N, V)) :
    IsValue s (t.1 : Γ(X, V)) ((valueHom hFT hTF s N hex).app V t) :=
  (hex V t).choose_spec

/-- The morphism `valueHom` maps `1` to `s`. -/
theorem valueHom_app_oneSection [F.IsQuasicoherent]
    (hFT : ∀ V : X.affineOpens, (I.ideal V).FG) (hTF : NoIdealTorsion I F)
    (s : Γ(F, (I.support.compl : X.Opens))) (N : ℕ)
    (hex : ∀ (V : X.Opens) (t : Γ(idealPow I N, V)),
      ∃ y : Γ(F, V), IsValue s (t.1 : Γ(X, V)) y) :
    (valueHom hFT hTF s N hex).app (I.support.compl : X.Opens) (oneSection I N) = s := by
  have h := isValue_valueHom_app hFT hTF s N hex (I.support.compl : X.Opens) (oneSection I N)
    (I.support.compl : X.Opens) (le_refl _) (le_refl _) (le_refl _)
  rw [res_self, res_self, val_oneSection, map_one, one_smul] at h
  exact h

/-- Let `X` be quasi-compact, `I` of finite type and `F` a quasi-coherent module without `I`-power
torsion. Every section of `F` over `X \ V(I)` is the image of `1` under a morphism `I ^ n ⟶ F`. -/
theorem exists_hom_idealPow_app_oneSection_eq [CompactSpace X] (I : X.IdealSheafData)
    (hFT : ∀ V : X.affineOpens, (I.ideal V).FG) (F : X.Modules) [F.IsQuasicoherent]
    (hTF : NoIdealTorsion I F) (s : Γ(F, (I.support.compl : X.Opens))) :
    ∃ (n : ℕ) (φ : idealPow I n ⟶ F),
      φ.app (I.support.compl : X.Opens) (oneSection I n) = s := by
  obtain ⟨N, c, hcov, hmem⟩ := exists_forall_pow_le_valueIdeal hFT s
  exact ⟨N, valueHom hFT hTF s N (exists_isValue_of_mem_idealPow hFT hTF s hcov hmem),
    valueHom_app_oneSection hFT hTF s N _⟩

end DCAG.AlgebraicGeometry.IdealPowerColimit
