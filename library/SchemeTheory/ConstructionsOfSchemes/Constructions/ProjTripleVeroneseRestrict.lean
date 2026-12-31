/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleVeroneseRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.Categories.Monoidal.TensorPow
public import SchemeTheory.ConstructionsOfSchemes.Constructions.MorphismToProjUniversal
public import SchemeTheory.PropertiesOfSchemes.GradedSectionRing.NatPowerSystem

/-!
# The Veronese restriction of a graded map `ψ : A^{(d)} ⟶ Γ_*(Y, L)`

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring, `Y` a scheme, `L` an invertible `𝒪_Y`-module and `ψ :
A^{(d)} ⟶ Γ_*(Y, L)` a graded ring map. For `k ≥ 1` its restriction to the Veronese subring
`A^{(kd)}` is a graded map to `Γ_*(Y, L^{⊗ k})`, through the multiplicative comparison `(L^{⊗ k}) ^⊗
m ≅ L ^⊗ (km)`; it generates `L^{⊗ k}` if `ψ` generates `L`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjVeroneseRestrict.powVeroneseIso`: The comparison `(L^{⊗ k}) ^⊗ m ≅ L
  ^⊗ (km)`.
* `DCAG.AlgebraicGeometry.ProjVeroneseRestrict.veroneseRestrict`: The Veronese restriction of `ψ` at
  `k`: the graded map `A^{(kd)} ⟶ Γ_*(Y, L^{⊗ k})` whose component of degree `m` is that of degree
  `km` of `ψ`, under `(L^{⊗ k}) ^⊗ m ≅ L ^⊗ (km)`.

## Main results

* `DCAG.AlgebraicGeometry.ProjVeroneseRestrict.mulSections_powVeroneseIso`: The comparison `(L^{⊗
  k}) ^⊗ m ≅ L ^⊗ (km)` is multiplicative on global sections, up to the identity `kp + kq = k(p +
  q)`.
* `DCAG.AlgebraicGeometry.ProjVeroneseRestrict.iSup_nonvanishingOpen_veroneseRestrict`: If the
  nonvanishing opens of the values of `ψ` in degree `d` cover `Y`, then so do those of the values in
  degree `kd` of the Veronese restriction.

## References

* [Stacks Project, Tag 01NB](https://stacks.math.columbia.edu/tag/01NB)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.MonoidalCategory (tensorPow)
open AlgebraicGeometry
open TopologicalSpace
open DCAG.AlgebraicGeometry.MorphismToProjUniversal (psiSection unitorPow)
open DCAG.AlgebraicGeometry.ProjChartFromRatios
open DCAG.GradedSections (natPowerSystem powCongr)
open DCAG.Monoidal (PowerSystem)
open DCAG.NonvanishingOpen (nonvanishingOpen)

universe u w

namespace DCAG.AlgebraicGeometry.ProjVeroneseRestrict

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {Y : Scheme.{u}}

/-! ### The comparison of the two presentations of the tensor powers of `L^{⊗ k}` -/

/-- The comparison `(L^{⊗ k}) ^⊗ m ≅ L ^⊗ (km)`. -/
def powVeroneseIso (L : Y.Modules) (k m : ℕ) :
    tensorPow (tensorPow L k) m ≅ tensorPow L (k * m) :=
  PowerSystem.compare (natPowerSystem (tensorPow L k))
    ((natPowerSystem L).veronese k) (Iso.refl _) m

/-- The product of two global sections of a Veronese system is their product in the underlying
system, transported along `k p + k q = k (p + q)`. -/
theorem veronese_sectionMul (L : Y.Modules) (k p q : ℕ)
    (u : 𝟙_ Y.Modules ⟶ tensorPow L (k * p)) (v : 𝟙_ Y.Modules ⟶ tensorPow L (k * q)) :
    ((natPowerSystem L).veronese k).sectionMul (a := p) (b := q) u v
      = (natPowerSystem L).sectionMul (a := k * p) (b := k * q) u v ≫
          powCongr L (Nat.mul_add k p q).symm := by
  rw [PowerSystem.sectionMul, PowerSystem.sectionMul,
    PowerSystem.veronese_mulIso (natPowerSystem L) k p q]
  simp [powCongr]

/-- The product of two global sections of tensor powers as a morphism out of the monoidal unit. -/
theorem mulSections_eq_globalSection (M : Y.Modules) {n m : ℕ} (x : Γ(tensorPow M n, ⊤))
    (y : Γ(tensorPow M m, ⊤)) :
    mulSections M x y
      = DCAG.SectionProduct.globalSection Y _
          (DCAG.GradedSections.mul (secOf M x) (secOf M y)) := by
  rw [← mulSections_globalSection M (secOf M x) (secOf M y), globalSection_secOf,
    globalSection_secOf]

/-- Reading the image of a global section under a morphism as a morphism out of the monoidal
unit postcomposes with that morphism. -/
theorem secOf_app (M N : Y.Modules) {n m : ℕ} (g : tensorPow M n ⟶ tensorPow N m)
    (x : Γ(tensorPow M n, ⊤)) :
    secOf N (g.app ⊤ x) = secOf M x ≫ g := by
  have h : g.app ⊤ x = DCAG.SectionProduct.globalSection Y _ (secOf M x ≫ g) := by
    rw [DCAG.SectionProduct.globalSection_comp, globalSection_secOf]
  rw [h, secOf_globalSection]

/-- The comparison `(L^{⊗ k}) ^⊗ m ≅ L ^⊗ (km)` is multiplicative on global sections, up to the
identity `kp + kq = k(p + q)`. -/
theorem mulSections_powVeroneseIso (L : Y.Modules) (k p q : ℕ)
    (s : Γ(tensorPow (tensorPow L k) p, ⊤))
    (t : Γ(tensorPow (tensorPow L k) q, ⊤)) :
    (powVeroneseIso L k (p + q)).hom.app ⊤ (mulSections (tensorPow L k) s t)
      = (powCongr L (Nat.mul_add k p q).symm).app ⊤
          (mulSections L ((powVeroneseIso L k p).hom.app ⊤ s)
            ((powVeroneseIso L k q).hom.app ⊤ t)) := by
  have key := PowerSystem.compare_sectionMul (natPowerSystem (tensorPow L k))
    ((natPowerSystem L).veronese k) (Iso.refl _) (secOf (tensorPow L k) s)
    (secOf (tensorPow L k) t)
  rw [veronese_sectionMul L k p q, ← DCAG.GradedSections.mul_eq_sectionMul,
    ← DCAG.GradedSections.mul_eq_sectionMul] at key
  rw [mulSections_eq_globalSection, mulSections_eq_globalSection L, secOf_app, secOf_app]
  exact congrArg (DCAG.SectionProduct.globalSection Y (tensorPow L (k * (p + q))))
    key.symm

/-! ### The restricted graded map -/

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

omit [CommRing A] [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- Membership in a homogeneous component transports along an equality of degrees. -/
theorem mem_graded_of_eq {n n' : ℕ} (e : n = n') {x : A} (h : x ∈ 𝒜 n) : x ∈ 𝒜 n' := e ▸ h

variable {d : ℕ} {L : Y.Modules}

/-- A morphism of `𝒪_Y`-modules, as an additive map on global sections. -/
def appTopHom {M N : Y.Modules} (g : M ⟶ N) : Γ(M, ⊤) →+ Γ(N, ⊤) :=
  AddMonoidHom.mk' (fun x ↦ g.app ⊤ x) fun x y ↦ map_add _ x y

/-- The additive map `appTopHom g` sends a global section `x` to `g.app ⊤ x`. -/
@[simp] theorem appTopHom_apply {M N : Y.Modules} (g : M ⟶ N) (x : Γ(M, ⊤)) :
    appTopHom g x = g.app ⊤ x := rfl

/-- For an isomorphism `e` of `𝒪_Y`-modules, `e.inv` undoes `e.hom` on global sections. -/
theorem inv_app_hom_app {M N : Y.Modules} (e : M ≅ N) (z : Γ(M, ⊤)) :
    e.inv.app ⊤ (e.hom.app ⊤ z) = z := by
  have h := congrArg (fun φ : M ⟶ M ↦ φ.app ⊤ z) e.hom_inv_id
  simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply,
    Scheme.Modules.Hom.id_app] at h
  simpa using h

/-- For an isomorphism `e` of `𝒪_Y`-modules, `e.hom` undoes `e.inv` on global sections. -/
theorem hom_app_inv_app {M N : Y.Modules} (e : M ≅ N) (z : Γ(N, ⊤)) :
    e.hom.app ⊤ (e.inv.app ⊤ z) = z := by
  simpa using inv_app_hom_app e.symm z

/-- The values of `ψ` are compatible with transport along an equality of degrees. -/
theorem powCongr_app_toFun (ψ : VeroneseSections 𝒜 d L) {n₁ n₂ : ℕ} (e : n₁ = n₂) (x : A)
    (h₁ : x ∈ 𝒜 (n₁ * d)) (h₂ : x ∈ 𝒜 (n₂ * d)) :
    (powCongr L e).app ⊤ (ψ.toFun n₁ ⟨x, h₁⟩) = ψ.toFun n₂ ⟨x, h₂⟩ := by
  subst e
  simp

/-- The degree-`m` component of the Veronese restriction of `ψ` at a weight `k`: the degree-`km`
component of `ψ`, read backwards through the comparison `(L^{⊗ k}) ^⊗ m ≅ L ^⊗ (km)`. -/
def veroneseComp (ψ : VeroneseSections 𝒜 d L) (k m : ℕ) :
    𝒜 (m * (k * d)) →+ Γ(tensorPow (tensorPow L k) m, ⊤) :=
  (appTopHom (powVeroneseIso L k m).inv).comp
    ((ψ.toFun (k * m)).comp (ProjChartCocycle.degreeCast 𝒜 (by ring)))

/-- The value of the component of degree `m` of the restriction, for a homogeneous element of degree
`kmd`. -/
theorem veroneseComp_apply (ψ : VeroneseSections 𝒜 d L) (k m : ℕ) (x : 𝒜 (m * (k * d)))
    (y : 𝒜 (k * m * d)) (hxy : (y : A) = (x : A)) :
    veroneseComp 𝒜 ψ k m x
      = (powVeroneseIso L k m).inv.app ⊤ (ψ.toFun (k * m) y) :=
  congrArg _ (congrArg (ψ.toFun (k * m)) (Subtype.ext hxy.symm))

/-- The Veronese restriction of `ψ` at `k`: the graded map `A^{(kd)} ⟶ Γ_*(Y, L^{⊗ k})` whose
component of degree `m` is that of degree `km` of `ψ`, under `(L^{⊗ k}) ^⊗ m ≅ L ^⊗ (km)`. -/
def veroneseRestrict (ψ : VeroneseSections 𝒜 d L) (k : ℕ) :
    VeroneseSections 𝒜 (k * d) (tensorPow L k) where
  toFun m := veroneseComp 𝒜 ψ k m
  map_mul n m a b ab hab := by
    have ha' : ((a : A)) ∈ 𝒜 (k * n * d) := mem_graded_of_eq 𝒜 (by ring) a.2
    have hb' : ((b : A)) ∈ 𝒜 (k * m * d) := mem_graded_of_eq 𝒜 (by ring) b.2
    have hab1 : ((ab : A)) ∈ 𝒜 ((k * n + k * m) * d) := mem_graded_of_eq 𝒜 (by ring) ab.2
    have hab2 : ((ab : A)) ∈ 𝒜 (k * (n + m) * d) := mem_graded_of_eq 𝒜 (by ring) ab.2
    rw [veroneseComp_apply 𝒜 ψ k (n + m) ab ⟨(ab : A), hab2⟩ rfl,
      veroneseComp_apply 𝒜 ψ k n a ⟨(a : A), ha'⟩ rfl,
      veroneseComp_apply 𝒜 ψ k m b ⟨(b : A), hb'⟩ rfl]
    refine Eq.trans (congrArg ((powVeroneseIso L k (n + m)).inv.app ⊤) ?_)
      (inv_app_hom_app (powVeroneseIso L k (n + m)) _)
    rw [mulSections_powVeroneseIso, hom_app_inv_app, hom_app_inv_app,
      ← ψ.map_mul (k * n) (k * m) ⟨(a : A), ha'⟩ ⟨(b : A), hb'⟩ ⟨(ab : A), hab1⟩ hab]
    exact (powCongr_app_toFun 𝒜 ψ (Nat.mul_add k n m).symm (ab : A) hab1 hab2).symm

/-- The degree-`m` component of `veroneseRestrict 𝒜 ψ k` is `veroneseComp 𝒜 ψ k m`. -/
@[simp] theorem veroneseRestrict_toFun (ψ : VeroneseSections 𝒜 d L) (k m : ℕ) :
    (veroneseRestrict 𝒜 ψ k).toFun m = veroneseComp 𝒜 ψ k m := rfl

/-! ### The generation condition for the restriction -/

variable [DCAG.Ample.IsInvertibleModule Y L]

omit [DCAG.Ample.IsInvertibleModule Y L] in
/-- The value of the Veronese restriction at `f ^ k`, for `f` homogeneous of degree `d`, corresponds
to the `k`-th power `ψ(f)^k`. -/
theorem veroneseRestrict_pow_pow (ψ : VeroneseSections 𝒜 d L) (k : ℕ) {f : A}
    (hf : f ∈ 𝒜 d) (hfk : f ^ k ∈ 𝒜 (k * d)) :
    (veroneseRestrict 𝒜 ψ k).pow hfk 1
      = (powVeroneseIso L k 1).inv.app ⊤
          ((powCongr L (Nat.mul_one k).symm).app ⊤ (ψ.pow hf k)) := by
  have hk1 : f ^ k ∈ 𝒜 (k * 1 * d) := mem_graded_of_eq 𝒜 (by ring) hfk
  rw [VeroneseSections.pow, veroneseRestrict_toFun,
    veroneseComp_apply 𝒜 ψ k 1 _ ⟨f ^ k, hk1⟩ (by simp)]
  exact congrArg _ (powCongr_app_toFun 𝒜 ψ (Nat.mul_one k).symm (f ^ k) hfk hk1).symm

/-- If the nonvanishing opens of the values of `ψ` in degree `d` cover `Y`, then so do those of the
values in degree `kd` of the Veronese restriction. -/
theorem iSup_nonvanishingOpen_veroneseRestrict (ψ : VeroneseSections 𝒜 d L) (k : ℕ)
    (hgen : ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 ψ f) = ⊤) :
    ⨆ g : 𝒜 (k * d), nonvanishingOpen Y (tensorPow L k)
        (psiSection 𝒜 (veroneseRestrict 𝒜 ψ k) g) = ⊤ := by
  refine top_le_iff.mp (le_trans (le_of_eq hgen.symm) (iSup_le fun f ↦ ?_))
  have hfk : (f : A) ^ k ∈ 𝒜 (k * d) :=
    DCAG.MorphismToProj.HomogeneousRatios.pow_mem f.2 k
  refine le_trans ?_ (le_iSup _ (⟨(f : A) ^ k, hfk⟩ : 𝒜 (k * d)))
  have e1 : nonvanishingOpen Y (tensorPow L k)
        (psiSection 𝒜 (veroneseRestrict 𝒜 ψ k) ⟨(f : A) ^ k, hfk⟩)
      = nonvanishingOpen Y (tensorPow L k) (ψ.pow f.2 k) := by
    rw [psiSection, veroneseRestrict_pow_pow 𝒜 ψ k f.2 hfk]
    refine Opens.ext ?_
    refine (DCAG.Ample.nonvanishingLocus_congr (unitorPow (tensorPow L k)) _).trans ?_
    refine (DCAG.Ample.nonvanishingLocus_congr (powVeroneseIso L k 1).symm _).trans ?_
    exact DCAG.Ample.nonvanishingLocus_congr
      (eqToIso (congrArg (tensorPow L) (Nat.mul_one k).symm)) _
  rw [e1, DCAG.AlgebraicGeometry.MorphismToProjUniversal.nonvanishingOpen_psiSection]
  exact ψ.le_nonvanishingOpen_pow f.2 k

end DCAG.AlgebraicGeometry.ProjVeroneseRestrict
