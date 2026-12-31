/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleMorphismConverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjDegreeOpenRepresents
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleUnitSection
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleVeroneseMorphism
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackRatio.Basic

/-!
# Triples with the same classifying morphism are strictly equivalent

Let `A = ⨁ 𝒜 n` be a graded ring and let `(d, L, ψ)` and `(d, L', ψ')` be two triples of one
weight on a scheme `Y`.  If they have the same classifying morphism `φ : Y ⟶ Proj A`, with
isomorphisms `α : φ⁎𝒪(d) ≅ L` and `α' : φ⁎𝒪(d) ≅ L'`, then `β = α⁻¹ ≫ α' : L ≅ L'` carries `ψ` to
`ψ'`.  This is the step (4) ⇒ (1) of [Stacks, Tag 01NB] for triples of one weight.

## Main results

* `DCAG.AlgebraicGeometry.ProjTripleMorphismConverse.sectionsEquiv_of_isCompatible`: the strict
  equivalence, for one morphism `φ`.
* `DCAG.AlgebraicGeometry.ProjTripleMorphismConverse.sectionsEquiv_of_fst_eq`: the same, for two
  equal morphisms.

## Implementation notes

The intermediate results are stated for a family of isomorphisms `c n : L ^⊗ n ≅ L' ^⊗ n`.
The tensor powers of `β` are one such family.

## References

* [Stacks Project, Tag 01NB](https://stacks.math.columbia.edu/tag/01NB)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite MonoidalCategory
open CategoryTheory.MonoidalCategory (tensorPow)
open AlgebraicGeometry
open AlgebraicGeometry.Proj (degreeOpen)
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.MorphismToProjUniversal
open DCAG.AlgebraicGeometry.ProjChartFromRatios
open DCAG.AlgebraicGeometry.ProjSectionsUnique (Pair)
open DCAG.AlgebraicGeometry.ProjTripleClassifying
open DCAG.AlgebraicGeometry.ProjTripleStructureMorphism (unitGlobal pow_zero_eq_unitGlobal)
open DCAG.AlgebraicGeometry.ProjTripleUnitSection (toFun_zero_eq_unitGlobal)
open DCAG.AlgebraicGeometry.ProjTripleVeroneseMorphism (classifyingMorphism_veroneseRestrict)
open DCAG.AmplePullbackPart1 (natTensorPowCongr)
open DCAG.NonvanishingOpen (nonvanishingOpen)
open DCAG.TensorPowerTrivialize (resTop resTop_app)

universe u w

namespace DCAG.AlgebraicGeometry.ProjTripleMorphismConverse

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

/-! ### Two global sections agreeing over a cover -/

/-- Two global sections of a sheaf of modules are equal if they agree on every member of an open
cover. -/
private theorem eq_of_resTop_eq_of_cover {Y : Scheme.{u}} (M : Y.Modules) {s t : Γ(M, ⊤)}
    {J : Type*} (U : J → Y.Opens) (hU : iSup U = ⊤) (h : ∀ j, resTop M s (U j) = resTop M t (U j)) :
    s = t := by
  refine sub_eq_zero.mp (DCAG.Algebraization.eq_zero_of_affine_cover _ U hU fun B j hBV hBU ↦ ?_)
  have e := fun x ↦ DCAG.TensorPowerTrivialize.res_resTop M x (homOfLE hBU)
  have e3 : ∀ x : Γ(M, ⊤), M.val.map (homOfLE hBV).op x = resTop M x (B : Y.Opens) := fun _ ↦ rfl
  rw [e3, ← resTopHom_apply, map_sub]
  refine sub_eq_zero_of_eq ?_
  rw [resTopHom_apply, resTopHom_apply, ← e, ← e, h j]

/-! ### The degreewise squares for the composite of the two trivializations -/

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {Y : Scheme.{u}} {d : ℕ} {L L' : Y.Modules}
  [DCAG.Ample.IsInvertibleModule Y L] [DCAG.Ample.IsInvertibleModule Y L']

/-- If `c 0` preserves the unit section, it carries `ψ(g)⁰` to `ψ'(g)⁰`. -/
private theorem zero_pow_of_isoFamily {ψ : VeroneseSections 𝒜 d L} {ψ' : VeroneseSections 𝒜 d L'}
    (hgen : ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 ψ f) = ⊤)
    (hgen' : ⨆ f : 𝒜 d, nonvanishingOpen Y L' (psiSection 𝒜 ψ' f) = ⊤)
    (c : ∀ n : ℕ, tensorPow L n ≅ tensorPow L' n)
    (c0 : (c 0).hom.app ⊤ (unitGlobal L) = unitGlobal L') {g : A} (hg : g ∈ 𝒜 d) :
    (c 0).hom.app ⊤ (ψ.pow hg 0) = ψ'.pow hg 0 := by
  rw [pow_zero_eq_unitGlobal 𝒜 ψ (toFun_zero_eq_unitGlobal 𝒜 ψ hgen) hg,
    pow_zero_eq_unitGlobal 𝒜 ψ' (toFun_zero_eq_unitGlobal 𝒜 ψ' hgen') hg]
  exact c0

omit [DCAG.Ample.IsInvertibleModule Y L] [DCAG.Ample.IsInvertibleModule Y L'] in
/-- If `c 1` is `α⁻¹ ≫ α'` under the unitors, it carries `ψ` to `ψ'` in degree one. -/
private theorem one_of_isoFamily {ψ : VeroneseSections 𝒜 d L} {ψ' : VeroneseSections 𝒜 d L'}
    {φ : Y ⟶ (degreeOpen 𝒜 d).toScheme} {α : pullbackTwist 𝒜 φ (d : ℤ) ≅ L}
    {α' : pullbackTwist 𝒜 φ (d : ℤ) ≅ L'}
    (c : ∀ n : ℕ, tensorPow L n ≅ tensorPow L' n)
    (hc₁ : ∀ y : Γ(tensorPow L 1, ⊤),
      (unitorPow L').hom.app ⊤ ((c 1).hom.app ⊤ y)
        = (α.symm ≪≫ α').hom.app ⊤ ((unitorPow L).hom.app ⊤ y))
    (hp : IsCompatible 𝒜 ψ ⟨φ, α⟩) (hp' : IsCompatible 𝒜 ψ' ⟨φ, α'⟩) (x : 𝒜 (1 * d)) :
    (c 1).hom.app ⊤ (ψ.toFun 1 x) = ψ'.toFun 1 x := by
  have hcancel : ∀ z : Γ(pullbackTwist 𝒜 φ (d : ℤ), ⊤),
      (α.symm ≪≫ α').hom.app ⊤ (α.hom.app ⊤ z) = α'.hom.app ⊤ z := fun z ↦ by
    have hcomp : α.hom ≫ (α.symm ≪≫ α').hom = α'.hom := by
      rw [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
    have h := congrArg (fun u : pullbackTwist 𝒜 φ (d : ℤ) ⟶ L' ↦ u.app ⊤ z) hcomp
    simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply] at h
    exact h
  have hkey : (α.symm ≪≫ α').hom.app ⊤ ((unitorPow L).hom.app ⊤ (ψ.toFun 1 x))
      = (unitorPow L').hom.app ⊤ (ψ'.toFun 1 x) := by
    rw [← hp.1 x, ← hp'.1 x]
    exact hcancel _
  have hinj : Function.Injective
      fun z : Γ(tensorPow L' 1, ⊤) ↦ (unitorPow L').hom.app ⊤ z := by
    intro z z' hzz'
    have h := congrArg (fun w ↦ (unitorPow L').inv.app ⊤ w) hzz'
    simpa [← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      -MonoidalCategory.tensorPow_succ] using h
  exact hinj ((hc₁ (ψ.toFun 1 x)).trans hkey)

/-- A multiplicative family `c` that preserves the unit section and is `α⁻¹ ≫ α'` in degree one
carries `ψ(g)ⁿ` to `ψ'(g)ⁿ`. -/
theorem pow_of_isCompatible_of_isoFamily {ψ : VeroneseSections 𝒜 d L}
    {ψ' : VeroneseSections 𝒜 d L'}
    (hgen : ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 ψ f) = ⊤)
    (hgen' : ⨆ f : 𝒜 d, nonvanishingOpen Y L' (psiSection 𝒜 ψ' f) = ⊤)
    {φ : Y ⟶ (degreeOpen 𝒜 d).toScheme} {α : pullbackTwist 𝒜 φ (d : ℤ) ≅ L}
    {α' : pullbackTwist 𝒜 φ (d : ℤ) ≅ L'}
    (c : ∀ n : ℕ, tensorPow L n ≅ tensorPow L' n)
    (hmul : ∀ (p q : ℕ) (s : Γ(tensorPow L p, ⊤)) (t : Γ(tensorPow L q, ⊤)),
      (c (p + q)).hom.app ⊤ (mulSections L s t)
        = mulSections L' ((c p).hom.app ⊤ s) ((c q).hom.app ⊤ t))
    (c0 : (c 0).hom.app ⊤ (unitGlobal L) = unitGlobal L')
    (hc₁ : ∀ y : Γ(tensorPow L 1, ⊤),
      (unitorPow L').hom.app ⊤ ((c 1).hom.app ⊤ y)
        = (α.symm ≪≫ α').hom.app ⊤ ((unitorPow L).hom.app ⊤ y))
    (hp : IsCompatible 𝒜 ψ ⟨φ, α⟩) (hp' : IsCompatible 𝒜 ψ' ⟨φ, α'⟩) (n : ℕ) {g : A}
    (hg : g ∈ 𝒜 d) :
    (c n).hom.app ⊤ (ψ.pow hg n) = ψ'.pow hg n := by
  refine pow_of_isoFamily 𝒜 c hmul hg (zero_pow_of_isoFamily 𝒜 hgen hgen' c c0 hg) ?_ n
  have hg1 : g ∈ 𝒜 (1 * d) := by simpa using hg
  have h := one_of_isoFamily 𝒜 c hc₁ hp hp' ⟨g, hg1⟩
  rwa [ψ.toFun_eq_pow hg 1 ⟨g, hg1⟩ (pow_one g).symm,
    ψ'.toFun_eq_pow hg 1 ⟨g, hg1⟩ (pow_one g).symm] at h

/-- The `n`-th tensor power of `α⁻¹ ≫ α'` carries `ψ(g)ⁿ` to `ψ'(g)ⁿ`. -/
theorem natTensorPowCongr_pow_of_isCompatible {ψ : VeroneseSections 𝒜 d L}
    {ψ' : VeroneseSections 𝒜 d L'}
    (hgen : ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 ψ f) = ⊤)
    (hgen' : ⨆ f : 𝒜 d, nonvanishingOpen Y L' (psiSection 𝒜 ψ' f) = ⊤)
    {φ : Y ⟶ (degreeOpen 𝒜 d).toScheme} {α : pullbackTwist 𝒜 φ (d : ℤ) ≅ L}
    {α' : pullbackTwist 𝒜 φ (d : ℤ) ≅ L'}
    (hp : IsCompatible 𝒜 ψ ⟨φ, α⟩) (hp' : IsCompatible 𝒜 ψ' ⟨φ, α'⟩) (n : ℕ) {g : A}
    (hg : g ∈ 𝒜 d) :
    (natTensorPowCongr (α.symm ≪≫ α') n).hom.app ⊤ (ψ.pow hg n) = ψ'.pow hg n :=
  pow_of_isCompatible_of_isoFamily 𝒜 hgen hgen' (natTensorPowCongr (α.symm ≪≫ α'))
    (mulSections_natTensorPowCongr (α.symm ≪≫ α')) rfl
    (unitorPow_hom_app_natTensorPowCongr (α.symm ≪≫ α')) hp hp' n hg

omit [DCAG.Ample.IsInvertibleModule Y L'] in
/-- If `c n` carries `ψ(g)ⁿ` to `ψ'(g)ⁿ` for all `g` of degree `d`, then it carries `ψ` to `ψ'` in
degree `n`. -/
theorem toFun_of_pow_of_isoFamily {ψ : VeroneseSections 𝒜 d L}
    {ψ' : VeroneseSections 𝒜 d L'}
    (hgen : ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 ψ f) = ⊤)
    {φ : Y ⟶ (degreeOpen 𝒜 d).toScheme} {α : pullbackTwist 𝒜 φ (d : ℤ) ≅ L}
    {α' : pullbackTwist 𝒜 φ (d : ℤ) ≅ L'}
    (hp : IsCompatible 𝒜 ψ ⟨φ, α⟩) (hp' : IsCompatible 𝒜 ψ' ⟨φ, α'⟩)
    (c : ∀ n : ℕ, tensorPow L n ≅ tensorPow L' n) (n : ℕ)
    (hpow : ∀ g : 𝒜 d, (c n).hom.app ⊤ (ψ.pow g.2 n) = ψ'.pow g.2 n)
    (a : 𝒜 (n * d)) :
    (c n).hom.app ⊤ (ψ.toFun n a) = ψ'.toFun n a := by
  refine eq_of_resTop_eq_of_cover (tensorPow L' n)
    (fun f : 𝒜 d ↦ nonvanishingOpen Y L (psiSection 𝒜 ψ f)) hgen fun f ↦ ?_
  have hV : nonvanishingOpen Y L (psiSection 𝒜 ψ f)
      ≤ toProj 𝒜 φ ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A) :=
    (preimage_basicOpen_eq 𝒜 hp f).ge
  have hmem : (a : A) ∈ 𝒜 (n • d) := by simp [smul_eq_mul]
  have h := hp.2 f _ hV n (a : A) hmem a rfl
  have h' := hp'.2 f _ hV n (a : A) hmem a rfl
  rw [resTop_app, h, Scheme.Modules.Hom.app_smul, ← resTop_app, hpow f, ← h']

/-! ### Strict equivalence from equality of the classified morphisms -/

/-- Two graded maps `ψ` and `ψ'` compatible with pairs `(φ, α)` and `(φ, α')` are strictly
equivalent. -/
theorem sectionsEquiv_of_isCompatible {ψ : VeroneseSections 𝒜 d L}
    {ψ' : VeroneseSections 𝒜 d L'}
    (hgen : ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 ψ f) = ⊤)
    (hgen' : ⨆ f : 𝒜 d, nonvanishingOpen Y L' (psiSection 𝒜 ψ' f) = ⊤)
    {φ : Y ⟶ (degreeOpen 𝒜 d).toScheme} {α : pullbackTwist 𝒜 φ (d : ℤ) ≅ L}
    {α' : pullbackTwist 𝒜 φ (d : ℤ) ≅ L'}
    (hp : IsCompatible 𝒜 ψ ⟨φ, α⟩) (hp' : IsCompatible 𝒜 ψ' ⟨φ, α'⟩) :
    SectionsEquiv 𝒜 ψ ψ' :=
  ⟨α.symm ≪≫ α', fun n x ↦ toFun_of_pow_of_isoFamily 𝒜 hgen hp hp' _ n
    (fun g ↦ natTensorPowCongr_pow_of_isCompatible 𝒜 hgen hgen' hp hp' n g.2) x⟩

/-- Two graded maps compatible with pairs whose morphisms are equal are strictly equivalent. -/
theorem sectionsEquiv_of_fst_eq {ψ : VeroneseSections 𝒜 d L} {ψ' : VeroneseSections 𝒜 d L'}
    (hgen : ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 ψ f) = ⊤)
    (hgen' : ⨆ f : 𝒜 d, nonvanishingOpen Y L' (psiSection 𝒜 ψ' f) = ⊤)
    {p : Pair 𝒜 L d} {p' : Pair 𝒜 L' d} (hp : IsCompatible 𝒜 ψ p)
    (hp' : IsCompatible 𝒜 ψ' p') (hfst : p.1 = p'.1) :
    SectionsEquiv 𝒜 ψ ψ' := by
  obtain ⟨φ, α⟩ := p
  obtain ⟨φ', α'⟩ := p'
  obtain rfl : φ = φ' := hfst
  exact sectionsEquiv_of_isCompatible 𝒜 hgen hgen' hp hp'

end DCAG.AlgebraicGeometry.ProjTripleMorphismConverse
