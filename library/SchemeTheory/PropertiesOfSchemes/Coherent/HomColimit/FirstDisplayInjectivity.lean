/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Coherent/HomColimit/FirstDisplayInjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.CohomologyOfSchemes.Coherent.HomColimit.FirstDisplay
public import SchemeTheory.PropertiesOfSchemes.IdealPowerSections.Basic

/-!
# Morphisms from `I ^ n G` that vanish away from `V(I)`

Let `X` be a Noetherian scheme, `I` an ideal sheaf with complement `U = X \ V(I)`, `G` a coherent
and `F` a quasi-coherent module.

## Main definitions

* `DCAG.AlgebraicGeometry.IdealPowerColimit.smulKill`: over an affine open, the sections of
  `I ^ n G` that a morphism `I ^ n G ⟶ F` annihilates, as a submodule of the sections of `G`

## Main results

* `DCAG.AlgebraicGeometry.IdealPowerColimit.exists_comp_eq_zero_of_homRestrict_eq_zero`: a morphism
  `I ^ n G ⟶ F` that is zero on `U` is zero on `I ^ (n + N) G` for some `N`.
* `DCAG.AlgebraicGeometry.IdealPowerColimit.canonicalMapToHomRestrict_injective`: the map
  `colim Hom(I ^ n G, F) ⟶ Hom(G|_U, F|_U)` is injective.

## References

* [Stacks Project, Tag 01YB](https://stacks.math.columbia.edu/tag/01YB)
* [Stacks Project, Tag 01PM](https://stacks.math.columbia.edu/tag/01PM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open DCAG.AlgebraicGeometry.IdealPower

universe u

namespace DCAG.AlgebraicGeometry.IdealPowerColimit

variable {X : Scheme.{u}} {I : X.IdealSheafData} {n : ℕ} {G F : X.Modules}

/-- A morphism `I ^ n G ⟶ F` that is zero on `U` annihilates the sections over every open in `U`. -/
theorem app_eq_zero_of_homRestrict_eq_zero (I : X.IdealSheafData) {n : ℕ}
    {G F : X.Modules} {U : X.Opens} (hU : Disjoint (U : Set X) (I.support : Set X))
    {φ : idealPowSmul I n G ⟶ F} (hφ : homRestrict I hU φ = 0)
    {W : X.Opens} (hW : W ≤ U) (z : Γ(idealPowSmul I n G, W)) :
    φ.app W z = 0 := by
  have h := val_homRestrict_app I hU φ (op (Over.mk (homOfLE hW))) (z.1 : Γ(G, W))
  rw [hφ] at h
  exact h.symm

/-- A morphism `I ^ n G ⟶ F` on the sections over an open, as a linear map. -/
def smulHomSections (φ : idealPowSmul I n G ⟶ F) (V : X.Opens) :
    Γ(idealPowSmul I n G, V) →ₗ[Γ(X, V)] Γ(F, V) where
  toFun z := φ.app V z
  map_add' z w := map_add (ConcreteCategory.hom (φ.app V)) z w
  map_smul' r z := Scheme.Modules.Hom.app_smul φ r z

/-- The linear map `smulHomSections φ V` is `φ` on sections. -/
@[simp] theorem smulHomSections_apply (φ : idealPowSmul I n G ⟶ F) (V : X.Opens)
    (z : Γ(idealPowSmul I n G, V)) : smulHomSections φ V z = φ.app V z := rfl

/-- The inclusion `I ^ n G ⟶ G` on the sections over an open, as a linear map. -/
def subValSections (I : X.IdealSheafData) (n : ℕ) (G : X.Modules)
    (V : X.Opens) : Γ(idealPowSmul I n G, V) →ₗ[Γ(X, V)] Γ(G, V) :=
  smulHomSections (idealPowerMultiple I n G).ι V

/-- The linear map `subValSections I n G V` maps a section of `I ^ n G` to its underlying section of
`G`. -/
@[simp] theorem subValSections_apply (I : X.IdealSheafData) (n : ℕ) (G : X.Modules)
    (V : X.Opens) (z : Γ(idealPowSmul I n G, V)) :
    subValSections I n G V z = (z.1 : Γ(G, V)) := rfl

/-- The submodule of the sections of `G` over an affine open that lie in `I ^ n G` and are
annihilated by `φ`. -/
def smulKill (φ : idealPowSmul I n G ⟶ F) (V : X.affineOpens) :
    Submodule Γ(X, V.1) Γ(G, V.1) :=
  Submodule.map (subValSections I n G V.1) (LinearMap.ker (smulHomSections φ V.1))

/-- A section of `G` lies in `smulKill φ V` if and only if it lies in `I ^ n G` and `φ` annihilates
it. -/
theorem mem_smulKill_iff {φ : idealPowSmul I n G ⟶ F} {V : X.affineOpens}
    {t : Γ(G, V.1)} :
    t ∈ smulKill φ V ↔
      ∃ ht : t ∈ (idealPowerMultiple I n G).toSubmodule.obj (op V.1),
        φ.app V.1 ⟨t, ht⟩ = 0 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.2, hz⟩
  · rintro ⟨ht, h⟩
    exact ⟨⟨t, ht⟩, h, rfl⟩

/-- A section of `I ^ n G` whose underlying section lies in `smulKill φ V` is annihilated by `φ`. -/
theorem app_eq_zero_of_val_mem_smulKill {φ : idealPowSmul I n G ⟶ F}
    (V : X.affineOpens) (z : Γ(idealPowSmul I n G, V.1))
    (hz : (z.1 : Γ(G, V.1)) ∈ smulKill φ V) :
    φ.app V.1 z = 0 := by
  obtain ⟨ht, h⟩ := mem_smulKill_iff.mp hz
  exact h

/-- For a section `g` of `G` over an affine open `V`, the linear map `a ↦ a • g` from `I(V) ^ n` to
the sections of `I ^ n G`. -/
def toSmulSection (I : X.IdealSheafData) (n : ℕ) (G : X.Modules)
    (V : X.affineOpens) (g : Γ(G, V.1)) :
    ↥(I.ideal V ^ n : Ideal Γ(X, V.1)) →ₗ[Γ(X, V.1)] Γ(idealPowSmul I n G, V.1) where
  toFun a := ⟨(a : Γ(X, V.1)) • g,
    le_idealPowerMultiple_obj I n G V (Submodule.smul_mem_smul a.2 Submodule.mem_top)⟩
  map_add' a b := Subtype.ext (by
    change ((a + b : ↥(I.ideal V ^ n : Ideal Γ(X, V.1))) : Γ(X, V.1)) • g
      = (a : Γ(X, V.1)) • g + (b : Γ(X, V.1)) • g
    rw [Submodule.coe_add, add_smul])
  map_smul' r a := Subtype.ext (by
    change ((r • a : ↥(I.ideal V ^ n : Ideal Γ(X, V.1))) : Γ(X, V.1)) • g
      = r • ((a : Γ(X, V.1)) • g)
    rw [SetLike.val_smul, smul_eq_mul, mul_smul])

/-- For a section `g` of `G` over an affine open `V`, the linear map `a ↦ φ (a • g)` from `I(V) ^ n`
to the sections of `F`. -/
def smulGenHom (φ : idealPowSmul I n G ⟶ F) (V : X.affineOpens)
    (g : Γ(G, V.1)) :
    ↥(I.ideal V ^ n : Ideal Γ(X, V.1)) →ₗ[Γ(X, V.1)] Γ(F, V.1) :=
  (smulHomSections φ V.1).comp (toSmulSection I n G V g)

/-- If `φ` is zero on `U` and `f ∈ I(V)`, then `φ (f ^ n • g)` is zero on the basic open of `f`. -/
theorem res_basicOpen_smulGenHom_eq_zero {φ : idealPowSmul I n G ⟶ F}
    (hφ : homRestrict I (disjoint_supportCompl_support I) φ = 0) (V : X.affineOpens)
    {f : Γ(X, V.1)} (hf : f ∈ I.ideal V) (g : Γ(G, V.1)) :
    F.presheaf.map (homOfLE (X.basicOpen_le f)).op
        (smulGenHom φ V g ⟨f ^ n, Ideal.pow_mem_pow hf n⟩) = 0 := by
  exact (app_naturality φ (X.basicOpen_le f) (toSmulSection I n G V g _)).trans
    (app_eq_zero_of_homRestrict_eq_zero I _ hφ (basicOpen_le_compl_support I V hf) _)

/-- If `φ` is zero on `U` and `f ∈ I(V)`, then a power of `f` annihilates `φ (f ^ n • g)`. -/
theorem exists_pow_smul_smulGenHom_eq_zero [F.IsQuasicoherent]
    {φ : idealPowSmul I n G ⟶ F}
    (hφ : homRestrict I (disjoint_supportCompl_support I) φ = 0) (V : X.affineOpens)
    {f : Γ(X, V.1)} (hf : f ∈ I.ideal V) (g : Γ(G, V.1)) :
    ∃ k : ℕ, f ^ k • smulGenHom φ V g ⟨f ^ n, Ideal.pow_mem_pow hf n⟩ = 0 :=
  DCAG.AlgebraicGeometry.QcqsLocalization.exists_pow_smul_eq_zero_of_res_eq_zero_of_isCompact
    F V.2.isCompact f rfl (X.basicOpen_le f) _
    (res_basicOpen_smulGenHom_eq_zero hφ V hf g)

/-- If `φ` is zero on `U` and `I(V)` is finitely generated, then `φ` annihilates `I(V) ^ (n + N) g`
for some `N`. -/
theorem exists_pow_smul_mem_smulKill [F.IsQuasicoherent]
    {φ : idealPowSmul I n G ⟶ F}
    (hφ : homRestrict I (disjoint_supportCompl_support I) φ = 0) (V : X.affineOpens)
    (hFG : (I.ideal V).FG) (g : Γ(G, V.1)) :
    ∃ N : ℕ, ∀ a ∈ (I.ideal V ^ (n + N) : Ideal Γ(X, V.1)), a • g ∈ smulKill φ V := by
  obtain ⟨N, hN⟩ :=
    DCAG.AlgebraicGeometry.IdealPowerSections.exists_comp_inclusion_eq_zero
      Γ(X, V.1) (I.ideal V) Γ(F, V.1) hFG n (smulGenHom φ V g)
      (fun f hf ↦ exists_pow_smul_smulGenHom_eq_zero hφ V hf g)
  exact ⟨N, fun a ha ↦ mem_smulKill_iff.mpr
    ⟨(toSmulSection I n G V g ⟨a, Ideal.pow_le_pow_right (Nat.le_add_right n N) ha⟩).2,
      LinearMap.congr_fun hN ⟨a, ha⟩⟩⟩

/-- If `φ` is zero on `U` and `G` is coherent, then over an affine open `φ` annihilates the sections
of `I ^ (n + N) G` for some `N`. -/
theorem exists_idealPowSections_le_smulKill [AlgebraicGeometry.IsLocallyNoetherian X]
    [G.IsCoherent] [F.IsQuasicoherent] {φ : idealPowSmul I n G ⟶ F}
    (hφ : homRestrict I (disjoint_supportCompl_support I) φ = 0) (V : X.affineOpens) :
    ∃ N : ℕ, idealPowSections I (n + N) G V ≤ smulKill φ V := by
  classical
  obtain ⟨sgen, hsgen⟩ := (moduleFinite_sections G V).fg_top
  choose Nf hNf using fun g : Γ(G, V.1) ↦
    exists_pow_smul_mem_smulKill hφ V (idealSheafData_ideal_fg I V) g
  refine ⟨sgen.sup Nf, Submodule.smul_le.mpr fun a ha m hmtop ↦ ?_⟩
  clear hmtop
  have hm : m ∈ Submodule.span Γ(X, V.1) (sgen : Set Γ(G, V.1)) := hsgen ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem g hg =>
      exact hNf g a (Ideal.pow_le_pow_right (Nat.add_le_add_left (Finset.le_sup hg) n) ha)
  | zero => simp
  | add p q _ _ hp hq => rw [smul_add]; exact Submodule.add_mem _ hp hq
  | smul r p _ hp => rw [smul_comm]; exact Submodule.smul_mem _ _ hp

/-- If `φ` annihilates the sections of `I ^ m G` over an affine open `W`, then it annihilates them
over every affine open in `W`. -/
theorem idealPowSections_le_smulKill_of_le [G.IsQuasicoherent]
    {φ : idealPowSmul I n G ⟶ F} {V W : X.affineOpens} (hVW : V.1 ≤ W.1) {m : ℕ}
    (h : idealPowSections I m G W ≤ smulKill φ W) :
    idealPowSections I m G V ≤ smulKill φ V := by
  rw [isCompatible_idealPowSections I m G W V hVW, Submodule.span_le]
  rintro y ⟨t, ht, rfl⟩
  obtain ⟨ht', hzero⟩ := mem_smulKill_iff.mp (h ht)
  refine mem_smulKill_iff.mpr
    ⟨(idealPowerMultiple I n G).toSubmodule.map (homOfLE hVW).op ht', ?_⟩
  have hres : (⟨G.presheaf.map (homOfLE hVW).op t,
        (idealPowerMultiple I n G).toSubmodule.map (homOfLE hVW).op ht'⟩ :
      Γ(idealPowSmul I n G, V.1))
      = (idealPowSmul I n G).presheaf.map (homOfLE hVW).op ⟨t, ht'⟩ := Subtype.ext rfl
  rw [hres, ← app_naturality φ hVW (⟨t, ht'⟩ : Γ(idealPowSmul I n G, W.1)), hzero, map_zero]

/-- The inclusion `I ^ m G ⟶ I ^ n G` preserves the underlying section of `G`. -/
theorem val_idealPowSmulMap_app (I : X.IdealSheafData) (G : X.Modules) {n m : ℕ}
    (h : n ≤ m) (V : X.Opens) (t : Γ(idealPowSmul I m G, V)) :
    (((idealPowSmulMap I G h).app V t).1 : Γ(G, V)) = (t.1 : Γ(G, V)) :=
  val_subInclusion_app (idealPowerMultiple_antitone I G h) V t

/-- If `φ` annihilates the sections of `I ^ (n + N) G` over the members of an affine open cover,
then it annihilates them over every open. -/
theorem app_idealPowSmulMap_eq_zero [G.IsQuasicoherent]
    (φ : idealPowSmul I n G ⟶ F) {N : ℕ} {s : Set X.affineOpens}
    (hcov : (Set.univ : Set X) = ⋃ i ∈ s, ((i : X.affineOpens) : Set X))
    (hmem : ∀ W ∈ s, idealPowSections I (n + N) G W ≤ smulKill φ W)
    (V₀ : X.Opens) (t : Γ(idealPowSmul I (n + N) G, V₀)) :
    φ.app V₀ ((idealPowSmulMap I G (Nat.le_add_right n N)).app V₀ t) = 0 := by
  refine eq_zero_of_locally_zero _ fun x hx ↦ ?_
  obtain ⟨W, hWs, hxW⟩ : ∃ W ∈ s, x ∈ (W : X.affineOpens).1 := by
    simpa using (hcov ▸ Set.mem_univ x : x ∈ ⋃ i ∈ s, ((i : X.affineOpens) : Set X))
  obtain ⟨-, ⟨V', hV'aff, rfl⟩, hxV', hV'sub⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ ((V₀ ⊓ (W : X.affineOpens).1 : X.Opens) : Set X) from ⟨hx, hxW⟩)
      (V₀ ⊓ (W : X.affineOpens).1).isOpen
  have hV'V₀ : V' ≤ V₀ := fun y hy ↦ (hV'sub hy).1
  refine ⟨V', hV'V₀, hxV', (app_naturality φ hV'V₀
    ((idealPowSmulMap I G (Nat.le_add_right n N)).app V₀ t)).trans
    (app_eq_zero_of_val_mem_smulKill ⟨V', hV'aff⟩ _
      (idealPowSections_le_smulKill_of_le (V := ⟨V', hV'aff⟩) (W := W)
        (fun y hy ↦ (hV'sub hy).2) (hmem W hWs) ?_))⟩
  rw [app_naturality (idealPowSmulMap I G (Nat.le_add_right n N)) hV'V₀ t,
    val_idealPowSmulMap_app, idealPowSections_def,
    ← idealPowerMultiple_obj_affineOpen I (n + N) G ⟨V', hV'aff⟩]
  exact ((idealPowSmul I (n + N) G).presheaf.map (homOfLE hV'V₀).op t).2

/-- On a Noetherian scheme, let `G` be coherent and `F` quasi-coherent. A morphism `I ^ n G ⟶ F`
that is zero on `U` is zero on `I ^ (n + N) G` for some `N`. -/
theorem exists_comp_eq_zero_of_homRestrict_eq_zero [AlgebraicGeometry.IsNoetherian X]
    [G.IsCoherent] [F.IsQuasicoherent] {φ : idealPowSmul I n G ⟶ F}
    (hφ : homRestrict I (disjoint_supportCompl_support I) φ = 0) :
    ∃ N : ℕ, (idealPowSmulMap I G (Nat.le_add_right n N) ≫ φ :
      idealPowSmul I (n + N) G ⟶ F) = 0 := by
  classical
  have hGqc : G.IsQuasicoherent := _root_.SheafOfModules.isQuasicoherent_of_isCoherent G
  obtain ⟨s, hsfin, hcov⟩ :=
    isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.mp
      (⟨isCompact_univ, isOpen_univ⟩ :
        IsCompact (Set.univ : Set X) ∧ IsOpen (Set.univ : Set X))
  choose Nf hNf using fun V : X.affineOpens ↦ exists_idealPowSections_le_smulKill hφ V
  refine ⟨hsfin.toFinset.sup Nf, ?_⟩
  ext V₀ t
  refine app_idealPowSmulMap_eq_zero φ hcov (fun W hW ↦ ?_) V₀ t
  exact le_trans (Submodule.smul_mono_left (Ideal.pow_le_pow_right
    (Nat.add_le_add_left (Finset.le_sup (hsfin.mem_toFinset.mpr hW)) n))) (hNf W)

/-- On a Noetherian scheme, for `G` coherent and `F` quasi-coherent, the map
`colim Hom(I ^ n G, F) ⟶ Hom(G|_U, F|_U)` is injective. -/
theorem canonicalMapToHomRestrict_injective [AlgebraicGeometry.IsNoetherian X]
    (I : X.IdealSheafData) (G F : X.Modules) [G.IsCoherent] [F.IsQuasicoherent] :
    Function.Injective (canonicalMapToHomRestrict I G F) := by
  have hforget : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  refine (injective_iff_map_eq_zero
    (AddCommGrpCat.Hom.hom (canonicalMapToHomRestrict I G F))).mpr fun z hz ↦ ?_
  obtain ⟨m, φ, rfl⟩ := Limits.Concrete.colimit_exists_rep (idealPowSmulHomSystem I G F) z
  obtain ⟨N, hN⟩ := exists_comp_eq_zero_of_homRestrict_eq_zero
    (φ := φ) ((canonicalMapToHomRestrict_ι I G F m φ).symm.trans hz)
  calc Limits.colimit.ι (idealPowSmulHomSystem I G F) m φ
      = Limits.colimit.ι (idealPowSmulHomSystem I G F) (m + N)
          ((idealPowSmulHomSystem I G F).map (homOfLE (Nat.le_add_right m N)) φ) := by
        rw [← ConcreteCategory.comp_apply, Limits.colimit.w]
    _ = Limits.colimit.ι (idealPowSmulHomSystem I G F) (m + N) 0 :=
        congrArg (ConcreteCategory.hom
          (Limits.colimit.ι (idealPowSmulHomSystem I G F) (m + N)))
          (show (idealPowSmulHomSystem I G F).map (homOfLE (Nat.le_add_right m N)) φ = 0
            from hN)
    _ = 0 := map_zero _

end DCAG.AlgebraicGeometry.IdealPowerColimit
