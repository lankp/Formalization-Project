/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/AmpleAndExtension/Separated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import SchemeTheory.PropertiesOfSchemes.AffineNonvanishing.Separated

/-!
# Separatedness from affine nonvanishing opens

Let `L` be an invertible module on a scheme `X`.

## Main results

* `AlgebraicGeometry.isSeparated_of_exists_affine_nonvanishingOpen`: if every point lies in the
  nonvanishing open of a section of a positive power of `L`, and this open is affine, then `X` is
  separated.
* `AlgebraicGeometry.Scheme.Modules.IsAmple.isSeparated`: a scheme with an ample invertible module
  is separated.

## References

* [Stacks Project, Tag 01PY](https://stacks.math.columbia.edu/tag/01PY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.SheafOfModules
open DCAG.SheafOfModules.TensorStalkRingedSpace
  (ringStalk ringGerm grpGerm grpStalk stalkModule stalkModule_germ_smul)

universe v₁ u₁ w₁ u

namespace AlgebraicGeometry

/-- Presheaves of abelian groups on the opens of a scheme admit sheafification. -/
noncomputable local instance (X : Scheme.{u}) :
    HasSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite _ _

/-- For presheaves of abelian groups on the opens of a scheme, the morphisms inverted by
sheafification are exactly the locally bijective ones. -/
noncomputable local instance (X : Scheme.{u}) :
    (Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _

attribute [local instance 2000] CategoryTheory.instHasWeakSheafifyOfHasSheafify

/-- The stalk of a module on a scheme, as a module over the stalk of the structure sheaf. -/
noncomputable local instance stalkModuleOfSchemeModules' {X : Scheme.{u}} (F : X.Modules)
    (x : X) : Module (ringStalk X.toRingedSpace x) (grpStalk X.toRingedSpace F.val x) :=
  stalkModule X.toRingedSpace F.val x

section Ratios

variable {X : Scheme.{u}} (L : X.Modules)
  [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

omit [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
  (structureSheafRing X.toRingedSpace).property L] in
/-- The germ of a global section at a point can be computed on any neighbourhood. -/
private theorem grpGerm_eval_eq (s : L.sections) (U : X.Opens) (x : X) (hx : x ∈ U) :
    grpGerm X.toRingedSpace L.val x U hx (s.eval (op U)) =
      grpGerm X.toRingedSpace L.val x ⊤ (Opens.mem_top x) (s.eval (op ⊤)) := by
  have h : L.val.map (homOfLE (le_top : U ≤ ⊤)).op (s.eval (op ⊤)) = s.eval (op U) :=
    PresheafOfModules.sections_property s (homOfLE (le_top : U ≤ ⊤)).op
  calc grpGerm X.toRingedSpace L.val x U hx (s.eval (op U))
      = grpGerm X.toRingedSpace L.val x U hx
          (L.val.map (homOfLE (le_top : U ≤ ⊤)).op (s.eval (op ⊤))) := congrArg _ h.symm
    _ = grpGerm X.toRingedSpace L.val x ⊤ (Opens.mem_top x) (s.eval (op ⊤)) :=
        TopCat.Presheaf.germ_res_apply L.val.presheaf (homOfLE (le_top : U ≤ ⊤)) x hx _

/-- On the nonvanishing open of `s`, every global section is a function times `s`. -/
private theorem exists_section_ratio (s t : L.sections) :
    ∃ r : Γ(X, nonvanishingOpen (X := X.toRingedSpace) L s),
      ∀ (W : X.Opens) (hW : W ≤ nonvanishingOpen (X := X.toRingedSpace) L s),
        X.presheaf.map (homOfLE hW).op r • (show Γ(L, W) from s.eval (op W)) =
          (show Γ(L, W) from t.eval (op W)) := by
  set U := nonvanishingOpen (X := X.toRingedSpace) L s with hUdef
  obtain ⟨r, hr⟩ := (bijective_smul_eval_of_le_nonvanishingOpen (X := X.toRingedSpace) L s
    U le_rfl).surjective (t.eval (op U))
  refine ⟨r, fun W hW ↦ ?_⟩
  have hrU : r • (show Γ(L, U) from s.eval (op U)) = (show Γ(L, U) from t.eval (op U)) := hr
  have hsec (u : L.sections) : L.presheaf.map (homOfLE hW).op (show Γ(L, U) from u.eval (op U)) =
      (show Γ(L, W) from u.eval (op W)) := PresheafOfModules.sections_property u (homOfLE hW).op
  rw [← hsec s, ← hsec t, ← hrU]
  exact (Scheme.Modules.map_smul (M := L) (homOfLE hW) r _).symm

/-- If `t = r • s` on an open inside the nonvanishing open of `s`, then `t` does not vanish on the
basic open of `r`. -/
private theorem basicOpen_le_nonvanishingOpen_of_smul_eq (s t : L.sections) (U : X.Opens)
    (hU : U ≤ nonvanishingOpen (X := X.toRingedSpace) L s) (r : Γ(X, U))
    (hr : r • (show Γ(L, U) from s.eval (op U)) = (show Γ(L, U) from t.eval (op U))) :
    X.basicOpen r ≤ nonvanishingOpen (X := X.toRingedSpace) L t := by
  intro x hx
  have hxU := X.basicOpen_le r hx
  have hs := hU hxU
  obtain ⟨u, hu⟩ := (X.toLocallyRingedSpace.toRingedSpace.mem_basicOpen r x hxU).mp hx
  have key : grpGerm X.toRingedSpace L.val x ⊤ (Opens.mem_top x) (t.eval (op ⊤)) =
      X.toRingedSpace.presheaf.germ U x hxU r •
        grpGerm X.toRingedSpace L.val x ⊤ (Opens.mem_top x) (s.eval (op ⊤)) := by
    rw [← grpGerm_eval_eq L t U x hxU, ← grpGerm_eval_eq L s U x hxU]
    exact (congrArg (grpGerm X.toRingedSpace L.val x U hxU) hr).symm.trans
      (stalkModule_germ_smul X.toRingedSpace L.val x U hxU r _)
  change grpGerm X.toRingedSpace L.val x ⊤ (Opens.mem_top x) (t.eval (op ⊤)) ∉ _
  change grpGerm X.toRingedSpace L.val x ⊤ (Opens.mem_top x) (s.eval (op ⊤)) ∉ _ at hs
  intro hm
  refine hs ?_
  rw [key, ← hu] at hm
  have hm' := (IsLocalRing.maximalIdeal (ringStalk X.toRingedSpace x) •
    (⊤ : Submodule (ringStalk X.toRingedSpace x)
      (grpStalk X.toRingedSpace L.val x))).smul_mem (↑u⁻¹ : ringStalk X.toRingedSpace x) hm
  simpa only [smul_smul, Units.inv_mul, one_smul] using hm'

/-- A morphism from the spectrum of a local ring has its image in every open that contains the image
of the closed point. -/
private theorem forall_mem_of_closedPoint_mem (A : Type u) [CommRing A] [IsLocalRing A]
    (f : Spec (.of A) ⟶ X) (U : X.Opens) (hx : f (IsLocalRing.closedPoint A) ∈ U) :
    ∀ x : Spec (.of A), f x ∈ U := fun x ↦
  show x ∈ f ⁻¹ᵁ U by rw [Scheme.preimage_eq_top_of_closedPoint_mem f hx]; trivial

/-- On the intersection of the nonvanishing opens of `s` and `t`, the function `a` with `t = a • s`
is inverse to the function `b` with `s = b • t`. -/
private theorem exists_section_ratio_mul_eq_one (s t : L.sections) :
    ∃ (a : Γ(X, nonvanishingOpen (X := X.toRingedSpace) L s))
      (b : Γ(X, nonvanishingOpen (X := X.toRingedSpace) L t)),
      X.basicOpen b ≤ nonvanishingOpen (X := X.toRingedSpace) L s ∧
      X.presheaf.map (homOfLE inf_le_right : nonvanishingOpen (X := X.toRingedSpace) L s ⊓
          nonvanishingOpen (X := X.toRingedSpace) L t ⟶ _).op b *
        X.presheaf.map (homOfLE inf_le_left).op a = 1 := by
  obtain ⟨a, ha⟩ := exists_section_ratio L s t
  obtain ⟨b, hb⟩ := exists_section_ratio L t s
  refine ⟨a, b, basicOpen_le_nonvanishingOpen_of_smul_eq L t s _ le_rfl b ?_, ?_⟩
  · have h := hb _ le_rfl
    rwa [show (homOfLE (le_refl (nonvanishingOpen (X := X.toRingedSpace) L t))).op =
      𝟙 (op _) from Subsingleton.elim _ _, X.presheaf.map_id] at h
  · refine (bijective_smul_eval_of_le_nonvanishingOpen (X := X.toRingedSpace) L s _
      inf_le_left).injective ?_
    exact (mul_smul _ _ _).trans ((congrArg (_ • ·) (ha _ inf_le_left)).trans
      ((hb _ inf_le_right).trans (one_smul _ _).symm))

omit [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
  (structureSheafRing X.toRingedSpace).property L] in
/-- Pullback of functions along `h : Y ⟶ X` and then along `k : Z ⟶ Y` is pullback along the
composite, for functions on an open `W` that contains the image of `h`. -/
private theorem appTop_appLE_apply {Y Z : Scheme.{u}} (k : Z ⟶ Y) (h : Y ⟶ X) {e : Z ⟶ X}
    (he : k ≫ h = e) {W W' : X.Opens} (hW : ⊤ ≤ h ⁻¹ᵁ W) (hle : W' ≤ W) (hW' : ⊤ ≤ e ⁻¹ᵁ W')
    (c : Γ(X, W)) :
    k.appTop (h.appLE W ⊤ hW c) = e.appLE W' ⊤ hW' (X.presheaf.map (homOfLE hle).op c) := by
  subst he
  have hk : k.appLE ⊤ ⊤ (by simp) = k.appTop :=
    (congrArg (k.appTop ≫ ·) (Z.presheaf.map_id (op ⊤))).trans (Category.comp_id _)
  have H := Scheme.Hom.appLE_comp_appLE k h W ⊤ ⊤ hW (by simp)
  rw [hk] at H
  exact (congrArg (fun e ↦ e c) H).trans
    (congrArg (fun e ↦ e c) ((k ≫ h).map_appLE hW' (homOfLE hle).op)).symm

/-- Let `f` and `g` agree after composition with a morphism that is injective on global sections. If
the image of `f` lies in the nonvanishing open of `s` and that of `g` in that of `t`, then the image
of `g` lies in the nonvanishing open of `s`. -/
private theorem forall_mem_nonvanishingOpen_of_appTop_injective {Y Z : Scheme.{u}} (k : Z ⟶ Y)
    (hk : Function.Injective k.appTop) (f g : Y ⟶ X) (hfg : k ≫ f = k ≫ g) (s t : L.sections)
    (hf : ∀ y, f y ∈ nonvanishingOpen (X := X.toRingedSpace) L s)
    (hg : ∀ y, g y ∈ nonvanishingOpen (X := X.toRingedSpace) L t) :
    ∀ y, g y ∈ nonvanishingOpen (X := X.toRingedSpace) L s := by
  obtain ⟨a, b, hbs, hab⟩ := exists_section_ratio_mul_eq_one L s t
  have hfU : ⊤ ≤ f ⁻¹ᵁ nonvanishingOpen (X := X.toRingedSpace) L s := fun y _ ↦ hf y
  have hgV : ⊤ ≤ g ⁻¹ᵁ nonvanishingOpen (X := X.toRingedSpace) L t := fun y _ ↦ hg y
  have hkW : ⊤ ≤ (k ≫ f) ⁻¹ᵁ (nonvanishingOpen (X := X.toRingedSpace) L s ⊓
      nonvanishingOpen (X := X.toRingedSpace) L t) := fun z _ ↦
    ⟨hf (k z), show (k ≫ f) z ∈ _ by rw [hfg]; exact hg (k z)⟩
  have hba : g.appLE _ ⊤ hgV b * f.appLE _ ⊤ hfU a = 1 := by
    refine hk ?_
    rw [map_mul, map_one, appTop_appLE_apply k g hfg.symm hgV inf_le_right hkW,
      appTop_appLE_apply k f rfl hfU inf_le_left hkW, ← map_mul, hab, map_one]
  have hbasic : g ⁻¹ᵁ X.basicOpen b = ⊤ := by
    have H := Scheme.basicOpen_appLE g ⊤ _ hgV b
    rw [Y.basicOpen_of_isUnit (isUnit_iff_exists_inv.mpr ⟨_, hba⟩), top_inf_eq] at H
    exact H.symm
  exact fun y ↦ hbs (show y ∈ g ⁻¹ᵁ X.basicOpen b by rw [hbasic]; trivial)

/-- Two morphisms from the spectrum of a domain to an affine open are equal if they agree on the
spectrum of the fraction field. -/
private theorem eq_of_specMap_algebraMap_comp_eq (A K : Type u) [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] (U : X.Opens) (hU : IsAffineOpen U)
    (f g : Spec (.of A) ⟶ X) (hf : ∀ x : Spec (.of A), f x ∈ U) (hg : ∀ x : Spec (.of A), g x ∈ U)
    (hfg : Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ g) : f = g := by
  have hr : ∀ h : Spec (.of A) ⟶ X, (∀ x, h x ∈ U) → Set.range h.base ⊆ Set.range U.ι.base :=
    fun h hh ↦ by simpa [Set.range_subset_iff, Scheme.Opens.range_ι] using hh
  have hfr := hr f hf
  have hgr := hr g hg
  have : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap A K))) :=
    AlgebraicGeometry.Scheme.Modules.specMap_fraction_isDominant A K
  have : IsAffine U.toScheme := hU
  have hlift : IsOpenImmersion.lift U.ι f hfr = IsOpenImmersion.lift U.ι g hgr := by
    refine ext_of_isDominant_of_isSeparated (terminal.from U.toScheme) (by simp)
      (Spec.map (CommRingCat.ofHom (algebraMap A K))) ?_
    refine (cancel_mono U.ι).mp ?_
    simpa [Category.assoc, IsOpenImmersion.lift_fac] using hfg
  calc f = IsOpenImmersion.lift U.ι f hfr ≫ U.ι := (IsOpenImmersion.lift_fac U.ι f hfr).symm
    _ = IsOpenImmersion.lift U.ι g hgr ≫ U.ι := by rw [hlift]
    _ = g := IsOpenImmersion.lift_fac U.ι g hgr

end Ratios

section Criterion

variable {X : Scheme.{u}} (L : X.Modules)
  [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

/-- A scheme is quasi-separated if every point lies in an affine nonvanishing open of a section of a
positive power of an invertible module. -/
theorem quasiSeparatedSpace_of_exists_affine_nonvanishingOpen
    (h : ∀ x : X, ∃ n : ℕ, 1 ≤ n ∧
      ∃ s : (TensorPower.tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L (n : ℤ)).sections,
        x ∈ nonvanishingOpen (X := X.toRingedSpace)
            (TensorPower.tensorPower X.toRingedSpace.presheaf
              (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s ∧
          IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace)
            (TensorPower.tensorPower X.toRingedSpace.presheaf
              (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s)) :
    QuasiSeparatedSpace X := by
  let I := {p : Σ n : ℕ, (TensorPower.tensorPower X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L (n : ℤ)).sections //
      1 ≤ p.1 ∧ IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace)
        (TensorPower.tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L (p.1 : ℤ)) p.2)}
  let U : I → X.Opens := fun j ↦ nonvanishingOpen (X := X.toRingedSpace)
    (TensorPower.tensorPower X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L (j.1.1 : ℤ)) j.1.2
  have hcov : IsOpenCover U := by
    refine IsOpenCover.mk ?_
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨n, hn, s, hxs, haff⟩ := h x
    exact Opens.mem_iSup.mpr ⟨⟨⟨n, s⟩, hn, haff⟩, hxs⟩
  refine Scheme.quasiSeparatedSpace_of_isOpenCover U hcov (fun j ↦ j.2.2) fun j j' ↦ ?_
  have hjj' : IsAffineOpen (U j ⊓ U j') := by
    rw [inf_comm]
    exact Scheme.Modules.isAffineOpen_inf_nonvanishingOpen _ j.1.2 (U j') j'.2.2
  exact hjj'.isCompact

/-- For sections `s` and `t` of positive powers of an invertible module there are sections of one
positive power with the same nonvanishing opens. -/
private theorem exists_sections_same_degree (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (s : (TensorPower.tensorPower X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L (n : ℤ)).sections)
    (t : (TensorPower.tensorPower X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L (m : ℤ)).sections) :
    ∃ s' t' : (TensorPower.tensorPower X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L ((n * m : ℕ) : ℤ)).sections,
      nonvanishingOpen (X := X.toRingedSpace) _ s' = nonvanishingOpen (X := X.toRingedSpace) _ s ∧
      nonvanishingOpen (X := X.toRingedSpace) _ t' =
        nonvanishingOpen (X := X.toRingedSpace) _ t := by
  obtain ⟨s', hs'⟩ := exists_section_power_nonvanishingOpen_eq L n s m hm
  obtain ⟨t', ht'⟩ := exists_section_power_nonvanishingOpen_eq L m t n hn
  let e := TensorPower.tensorPowerReindex X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L
    (show ((m * n : ℕ) : ℤ) = ((n * m : ℕ) : ℤ) by rw [Nat.mul_comm])
  exact ⟨s', _root_.SheafOfModules.sectionsMap e.hom t', hs',
    (Opens.ext (nonvanishingLocus_sectionsMap X.toRingedSpace e t')).trans ht'⟩

/-- A scheme is separated if every point lies in an affine nonvanishing open of a section of a
positive power of an invertible module. -/
@[stacks 01PY]
theorem isSeparated_of_exists_affine_nonvanishingOpen
    (h : ∀ x : X, ∃ n : ℕ, 1 ≤ n ∧
      ∃ s : (TensorPower.tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L (n : ℤ)).sections,
        x ∈ nonvanishingOpen (X := X.toRingedSpace)
            (TensorPower.tensorPower X.toRingedSpace.presheaf
              (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s ∧
          IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace)
            (TensorPower.tensorPower X.toRingedSpace.presheaf
              (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s)) :
    Scheme.IsSeparated X := by
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_exists_affine_nonvanishingOpen L h
  refine Scheme.IsSeparated.mk ?_
  refine IsSeparated.of_valuativeCriterion _ fun S ↦ ?_
  constructor
  rintro ⟨f, hf₁, _⟩ ⟨g, hg₁, _⟩
  ext : 1
  have hfg : Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ g := hf₁.trans hg₁.symm
  obtain ⟨n, hn, s, hfs, hUs⟩ := h (f (IsLocalRing.closedPoint S.R))
  obtain ⟨m, hm, t, hgt, _⟩ := h (g (IsLocalRing.closedPoint S.R))
  obtain ⟨s', t', hs', ht'⟩ := exists_sections_same_degree L n m hn hm s t
  have hf : ∀ y, f y ∈ nonvanishingOpen (X := X.toRingedSpace) _ s' := by
    rw [hs']
    exact forall_mem_of_closedPoint_mem S.R f _ hfs
  have hg : ∀ y, g y ∈ nonvanishingOpen (X := X.toRingedSpace) _ t' := by
    rw [ht']
    exact forall_mem_of_closedPoint_mem S.R g _ hgt
  have hg' := forall_mem_nonvanishingOpen_of_appTop_injective _
    (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)))
    (AlgebraicGeometry.Scheme.Modules.fraction_appTop_injective S.R S.K) f g hfg s' t' hf hg
  exact eq_of_specMap_algebraMap_comp_eq S.R S.K _ (hs' ▸ hUs) f g hf hg' hfg

/-- A scheme with an ample invertible module is separated. -/
@[stacks 09MP]
theorem Scheme.Modules.IsAmple.isSeparated (hL : Scheme.Modules.IsAmple X L) :
    Scheme.IsSeparated X :=
  isSeparated_of_exists_affine_nonvanishingOpen L hL.2

end Criterion

end AlgebraicGeometry
