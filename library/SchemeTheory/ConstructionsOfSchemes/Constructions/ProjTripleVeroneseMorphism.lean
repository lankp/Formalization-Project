/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleVeroneseMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleClassifyingMorphism
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# A Veronese restriction classifies the same morphism

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring and `X = Proj(A)`. A triple `(d, L, ψ)` over a scheme `Y`
and its Veronese restriction `(kd, L^{⊗ k}, ψ|_{A^{(kd)}})`, for `k ≥ 1`, classify the same morphism
`Y ⟶ X`. Two triples classify the same morphism if an isomorphism `L^{⊗ a} ≅ (L')^{⊗ a'}` with `ad =
a'd'` carries one Veronese restriction to the other ([Stacks, Tag 01NB], (3) ⇒ (4)).

## Main results

* `DCAG.AlgebraicGeometry.ProjTripleVeroneseMorphism.classifyingMorphism_veroneseRestrict`: The
  Veronese restriction of a triple at a weight `k ≥ 1` classifies the same morphism `Y ⟶ Proj(A)`.

## References

* [Stacks Project, Tag 01NB](https://stacks.math.columbia.edu/tag/01NB)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Section 01N4](https://stacks.math.columbia.edu/tag/01N4)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite MonoidalCategory
open CategoryTheory.MonoidalCategory (tensorPow)
open AlgebraicGeometry
open HomogeneousLocalization
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.MorphismToProjUniversal
open DCAG.AlgebraicGeometry.ProjChartFromRatios
open DCAG.AlgebraicGeometry.ProjSectionsUnique (Pair eq_of_smul_restrict_eq)
open DCAG.AlgebraicGeometry.ProjTripleClassifying
open DCAG.AmplePullbackPart1 (natTensorPowCongr)
open DCAG.MorphismToProj.HomogeneousRatios (pow_mem)
open DCAG.NonvanishingOpen (nonvanishingOpen)
open DCAG.TensorPowerTrivialize (resTop)

universe u w

namespace DCAG.AlgebraicGeometry.ProjTripleVeroneseMorphism

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {Y : Scheme.{u}} {d : ℕ}

/-! ### Two morphisms into `Proj A` that agree on a cover by standard opens -/

/-- Two morphisms `Y ⟶ Proj A` are equal if there are opens `W f`, for `f` homogeneous of one
positive degree `d`, that cover `Y`, such that both morphisms map `W f` into `D₊(f)` and induce the
same ring map there. -/
theorem eq_of_appLE_eq_of_cover {ξ ξ' : Y ⟶ AlgebraicGeometry.Proj 𝒜} (hd : 0 < d)
    {W : 𝒜 d → Y.Opens} (hcover : ⨆ f : 𝒜 d, W f = ⊤)
    (hW : ∀ f : 𝒜 d, W f ≤ ξ ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A))
    (hW' : ∀ f : 𝒜 d, W f ≤ ξ' ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A))
    (happ : ∀ f : 𝒜 d,
      ξ.appLE (AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)) (W f) (hW f)
        = ξ'.appLE (AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)) (W f) (hW' f)) :
    ξ = ξ' := by
  refine Scheme.hom_ext_of_forall _ _ fun p ↦ ?_
  obtain ⟨f, hf⟩ := Opens.mem_iSup.mp (hcover ▸ (Opens.mem_top p : p ∈ (⊤ : Y.Opens)))
  refine ⟨W f, hf, ?_⟩
  have haff : IsAffine (AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)).toScheme :=
    AlgebraicGeometry.Proj.isAffineOpen_basicOpen 𝒜 (f : A) f.2 hd
  rw [← Scheme.Hom.resLE_comp_ι ξ (hW f), ← Scheme.Hom.resLE_comp_ι ξ' (hW' f)]
  refine congrArg (· ≫ _) (AlgebraicGeometry.ext_of_isAffine ?_)
  simp only [Scheme.Hom.resLE_app_top, happ f]

/-- `eq_of_appLE_eq_of_cover` with the ring maps compared on the fractions `a/f^n`. -/
theorem eq_of_appLE_eq_on_away_of_cover {ξ ξ' : Y ⟶ AlgebraicGeometry.Proj 𝒜} (hd : 0 < d)
    {W : 𝒜 d → Y.Opens} (hcover : ⨆ f : 𝒜 d, W f = ⊤)
    (hW : ∀ f : 𝒜 d, W f ≤ ξ ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A))
    (hW' : ∀ f : 𝒜 d, W f ≤ ξ' ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A))
    (happ : ∀ (f : 𝒜 d) (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d)),
      ξ.appLE (AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)) (W f) (hW f)
          (AlgebraicGeometry.Proj.awayToSection 𝒜 (f : A) (Away.mk 𝒜 f.2 n a ha))
        = ξ'.appLE (AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)) (W f) (hW' f)
          (AlgebraicGeometry.Proj.awayToSection 𝒜 (f : A) (Away.mk 𝒜 f.2 n a ha))) :
    ξ = ξ' := by
  refine eq_of_appLE_eq_of_cover 𝒜 hd hcover hW hW' fun f ↦ ?_
  ext z
  obtain ⟨n, a, ha, hmk⟩ := Away.mk_surjective 𝒜 f.2
    ((AlgebraicGeometry.Proj.basicOpenIsoAway 𝒜 (f : A) f.2 hd).inv z)
  have hz : AlgebraicGeometry.Proj.awayToSection 𝒜 (f : A) (Away.mk 𝒜 f.2 n a ha) = z := by
    rw [← AlgebraicGeometry.Proj.basicOpenIsoAway_hom 𝒜 (f : A) f.2 hd, hmk]
    exact ConcreteCategory.congr_hom
      (AlgebraicGeometry.Proj.basicOpenIsoAway 𝒜 (f : A) f.2 hd).inv_hom_id z
  rw [← hz]
  exact happ f n a ha

/-! ### The fraction `a/f^n` read in `A_{(f^k)}` -/

/-- A fraction of `A_{(f)}` does not depend on the degree that is given to `f`. -/
theorem away_mk_congr {f : A} {d₁ d₂ : ℕ} (h₁ : f ∈ 𝒜 d₁) (h₂ : f ∈ 𝒜 d₂) (n : ℕ)
    {b₁ b₂ : A} (hb₁ : b₁ ∈ 𝒜 (n • d₁)) (hb₂ : b₂ ∈ 𝒜 (n • d₂)) (hb : b₁ = b₂) :
    Away.mk 𝒜 h₁ n b₁ hb₁ = Away.mk 𝒜 h₂ n b₂ hb₂ :=
  HomogeneousLocalization.val_injective _ (by rw [Away.val_mk, Away.val_mk, hb])

/-- The value of `φ^♯` on the fraction `a f^{(k-1)n} / (f^k)^n` of `A_{(f^k)}` is its value on the
fraction `a/f^n` of `A_{(f)}`. -/
theorem appLE_awayToSection_pow {ξ : Y ⟶ AlgebraicGeometry.Proj 𝒜} {f : A} {k' : ℕ}
    (hf : f ∈ 𝒜 d) (hfk : f ^ (k' + 1) ∈ 𝒜 ((k' + 1) * d)) {V : Y.Opens}
    (hV : V ≤ ξ ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (f ^ (k' + 1)))
    (hV' : V ≤ ξ ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 f)
    (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d))
    (hxmem : a * f ^ (k' * n) ∈ 𝒜 (n • ((k' + 1) * d))) :
    ξ.appLE (AlgebraicGeometry.Proj.basicOpen 𝒜 (f ^ (k' + 1))) V hV
        (AlgebraicGeometry.Proj.awayToSection 𝒜 (f ^ (k' + 1))
          (Away.mk 𝒜 hfk n (a * f ^ (k' * n)) hxmem))
      = ξ.appLE (AlgebraicGeometry.Proj.basicOpen 𝒜 f) V hV'
        (AlgebraicGeometry.Proj.awayToSection 𝒜 f (Away.mk 𝒜 hf n a ha)) := by
  have hg : f ^ k' ∈ 𝒜 (k' * d) := pow_mem hf k'
  have hx : f ^ (k' + 1) = f * f ^ k' := by rw [pow_succ, mul_comm]
  have hmap : awayMap 𝒜 hg hx (Away.mk 𝒜 hf n a ha)
      = Away.mk 𝒜 hfk n (a * f ^ (k' * n)) hxmem := by
    rw [awayMap_mk]
    exact away_mk_congr 𝒜 _ hfk n _ hxmem (by rw [pow_mul])
  have key := ConcreteCategory.congr_hom
    (AlgebraicGeometry.Proj.awayMap_awayToSection 𝒜 hg hx) (Away.mk 𝒜 hf n a ha)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at key
  rw [hmap] at key
  rw [key]
  exact ConcreteCategory.congr_hom
    (ξ.map_appLE hV (homOfLE (AlgebraicGeometry.Proj.basicOpen_mono 𝒜 f _ ⟨_, hx⟩)).op) _

/-! ### The values of a Veronese restriction, read in the tensor powers of `L` -/

variable {L : Y.Modules}

/-- The comparison `(L^{⊗ k})^{⊗ m} ≅ L^{⊗ km}` sends the value in degree `m` of the Veronese
restriction of `ψ` to the value in degree `km` of `ψ`. -/
theorem powVeroneseIso_hom_app_veroneseRestrict (ψ : VeroneseSections 𝒜 d L) (k m : ℕ)
    (b : 𝒜 (m * (k * d))) (b' : 𝒜 (k * m * d)) (hbb : (b' : A) = (b : A)) :
    (ProjVeroneseRestrict.powVeroneseIso L k m).hom.app ⊤
        ((ProjVeroneseRestrict.veroneseRestrict 𝒜 ψ k).toFun m b)
      = ψ.toFun (k * m) b' := by
  rw [ProjVeroneseRestrict.veroneseRestrict_toFun,
    ProjVeroneseRestrict.veroneseComp_apply 𝒜 ψ k m b b' hbb,
    ProjVeroneseRestrict.hom_app_inv_app]

/-- `powVeroneseIso_hom_app_veroneseRestrict` over an open `V`, on the restriction of the global
section: the comparison is a morphism of `𝒪_Y`-modules, so it commutes with restriction. -/
theorem resTop_veroneseRestrict (ψ : VeroneseSections 𝒜 d L) (k m : ℕ) (V : Y.Opens)
    (b : 𝒜 (m * (k * d))) (b' : 𝒜 (k * m * d)) (hbb : (b' : A) = (b : A)) :
    (ProjVeroneseRestrict.powVeroneseIso L k m).hom.app V
        (resTop (tensorPow (tensorPow L k) m)
          ((ProjVeroneseRestrict.veroneseRestrict 𝒜 ψ k).toFun m b) V)
      = resTop (tensorPow L (k * m)) (ψ.toFun (k * m) b') V := by
  rw [← DCAG.TensorPowerTrivialize.resTop_app,
    powVeroneseIso_hom_app_veroneseRestrict 𝒜 ψ k m b b' hbb]

variable [DCAG.Ample.IsInvertibleModule Y L]

/-- If `ψ(a)|_V = c · ψ(f)^n|_V`, then `ψ(a f^j)|_V = c · ψ(f)^{n+j}|_V`. -/
theorem resTop_toFun_mul_pow (ψ : VeroneseSections 𝒜 d L) {f : A} (hf : f ∈ 𝒜 d) (n j : ℕ)
    {V : Y.Opens} {c : Γ(Y, V)} {a : A} (han : a ∈ 𝒜 (n * d))
    (h : resTop (tensorPow L n) (ψ.toFun n ⟨a, han⟩) V
        = c • resTop (tensorPow L n) (ψ.pow hf n) V)
    {m : ℕ} (hm : n + j = m) (b : 𝒜 (m * d)) (hb : (b : A) = a * f ^ j) :
    resTop (tensorPow L m) (ψ.toFun m b) V
      = c • resTop (tensorPow L m) (ψ.pow hf m) V := by
  subst hm
  have hprod : ψ.toFun (n + j) b = mulSections L (ψ.toFun n ⟨a, han⟩) (ψ.pow hf j) :=
    ψ.map_mul n j ⟨a, han⟩ ⟨f ^ j, pow_mem hf j⟩ b hb
  rw [hprod, ← ψ.mulSections_pow hf n j]
  exact resTop_mulSections_smul_left L (ψ.pow hf j) h

/-- The value of the Veronese restriction at `f ^ k` does not vanish exactly where `ψ(f)^k` does
not. -/
theorem nonvanishingOpen_psiSection_veroneseRestrict (ψ : VeroneseSections 𝒜 d L) (k : ℕ)
    {f : A} (hf : f ∈ 𝒜 d) (hfk : f ^ k ∈ 𝒜 (k * d)) :
    nonvanishingOpen Y (tensorPow L k)
        (psiSection 𝒜 (ProjVeroneseRestrict.veroneseRestrict 𝒜 ψ k) ⟨f ^ k, hfk⟩)
      = nonvanishingOpen Y (tensorPow L k) (ψ.pow hf k) := by
  rw [psiSection, ProjVeroneseRestrict.veroneseRestrict_pow_pow 𝒜 ψ k hf hfk]
  refine Opens.ext ?_
  refine (DCAG.Ample.nonvanishingLocus_congr (unitorPow (tensorPow L k)) _).trans ?_
  refine (DCAG.Ample.nonvanishingLocus_congr
    (ProjVeroneseRestrict.powVeroneseIso L k 1).symm _).trans ?_
  exact DCAG.Ample.nonvanishingLocus_congr
    (eqToIso (congrArg (tensorPow L) (Nat.mul_one k).symm)) _

omit [DCAG.Ample.IsInvertibleModule Y L] in
/-- The identity `ψ(a)|_V = φ^♯(a/(f^k)^n) · ψ(f)^{kn}|_V` in `L^{⊗ kn}`, for a pair compatible with
the Veronese restriction of `ψ`. -/
theorem resTop_of_isCompatible_veroneseRestrict {ψ : VeroneseSections 𝒜 d L} (k : ℕ)
    {q : Pair 𝒜 (tensorPow L k) (k * d)}
    (hq : IsCompatible 𝒜 (ProjVeroneseRestrict.veroneseRestrict 𝒜 ψ k) q)
    {f : A} (hf : f ∈ 𝒜 d) (hfk : f ^ k ∈ 𝒜 (k * d)) {V : Y.Opens}
    (hV : V ≤ toProj 𝒜 q.1 ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (f ^ k))
    (n : ℕ) (x : A) (hx : x ∈ 𝒜 (n • (k * d))) (b : 𝒜 (n * (k * d))) (hbx : (b : A) = x)
    (b' : 𝒜 (k * n * d)) (hb' : (b' : A) = x) :
    resTop (tensorPow L (k * n)) (ψ.toFun (k * n) b') V
      = (toProj 𝒜 q.1).appLE (AlgebraicGeometry.Proj.basicOpen 𝒜 (f ^ k)) V hV
          (AlgebraicGeometry.Proj.awayToSection 𝒜 (f ^ k) (Away.mk 𝒜 hfk n x hx))
        • resTop (tensorPow L (k * n)) (ψ.pow hf (k * n)) V := by
  have e := resTop_veroneseRestrict 𝒜 ψ k n V b b' (hb'.trans hbx.symm)
  have e' := resTop_veroneseRestrict 𝒜 ψ k n V ⟨(f ^ k) ^ n, pow_mem hfk n⟩
    ⟨f ^ (k * n), pow_mem hf (k * n)⟩ (pow_mul f k n)
  have h2 := congrArg (fun z ↦ (ProjVeroneseRestrict.powVeroneseIso L k n).hom.app V z)
    (hq.2 ⟨f ^ k, hfk⟩ V hV n x hx b hbx)
  simp only [Scheme.Modules.Hom.app_smul] at h2
  rw [e] at h2
  rw [h2]
  exact congrArg _ e'

/-- A pair compatible with `ψ` and a pair compatible with the Veronese restriction of `ψ` induce the
same ring map on the fractions `a/f^n`, `f ∈ A_d`. -/
theorem appLE_eq_veroneseRestrict {ψ : VeroneseSections 𝒜 d L} {k' : ℕ}
    {p : Pair 𝒜 L d} (hp : IsCompatible 𝒜 ψ p)
    {q : Pair 𝒜 (tensorPow L (k' + 1)) ((k' + 1) * d)}
    (hq : IsCompatible 𝒜 (ProjVeroneseRestrict.veroneseRestrict 𝒜 ψ (k' + 1)) q)
    (f : 𝒜 d) {V : Y.Opens}
    (hVp : V ≤ toProj 𝒜 p.1 ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A))
    (hVq : V ≤ toProj 𝒜 q.1 ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A))
    (hVnv : V ≤ nonvanishingOpen Y (tensorPow L 1) (ψ.pow f.2 1))
    (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d)) :
    (toProj 𝒜 p.1).appLE (AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)) V hVp
        (AlgebraicGeometry.Proj.awayToSection 𝒜 (f : A) (Away.mk 𝒜 f.2 n a ha))
      = (toProj 𝒜 q.1).appLE (AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)) V hVq
        (AlgebraicGeometry.Proj.awayToSection 𝒜 (f : A) (Away.mk 𝒜 f.2 n a ha)) := by
  have hfk : (f : A) ^ (k' + 1) ∈ 𝒜 ((k' + 1) * d) := pow_mem f.2 (k' + 1)
  have hVq' : V ≤ toProj 𝒜 q.1 ⁻¹ᵁ
      AlgebraicGeometry.Proj.basicOpen 𝒜 ((f : A) ^ (k' + 1)) := by
    rw [AlgebraicGeometry.Proj.basicOpen_pow 𝒜 _ (k' + 1) (Nat.succ_pos k')]
    exact hVq
  have han : a ∈ 𝒜 (n * d) := by simpa [smul_eq_mul] using ha
  have hmul := SetLike.mul_mem_graded han (pow_mem f.2 (k' * n))
  have hmem : ∀ N, n * d + k' * n * d = N → a * (f : A) ^ (k' * n) ∈ 𝒜 N := fun N h ↦
    ProjVeroneseRestrict.mem_graded_of_eq 𝒜 h hmul
  have hbmem := hmem ((k' + 1) * n * d) (by ring)
  have hxmem := hmem (n • ((k' + 1) * d)) (by simp only [smul_eq_mul]; ring)
  have hbmem' := hmem (n * ((k' + 1) * d)) (by ring)
  have h0 := resTop_toFun_mul_pow 𝒜 ψ f.2 n (k' * n) han
    (hp.2 f V hVp n a ha ⟨a, han⟩ rfl) (by ring) ⟨_, hbmem⟩ rfl
  have h1 := resTop_of_isCompatible_veroneseRestrict 𝒜 (k' + 1) hq f.2 hfk hVq' n
    (a * (f : A) ^ (k' * n)) hxmem ⟨_, hbmem'⟩ rfl ⟨_, hbmem⟩ rfl
  rw [appLE_awayToSection_pow 𝒜 f.2 hfk hVq' hVq n a ha hxmem] at h1
  exact eq_of_smul_restrict_eq (tensorPow L ((k' + 1) * n)) (ψ.pow f.2 ((k' + 1) * n))
    (hVnv.trans (ψ.le_nonvanishingOpen_pow f.2 ((k' + 1) * n))) h0 h1

/-! ### The Veronese restriction classifies the same morphism -/

/-- The Veronese restriction of a triple at a weight `k ≥ 1` classifies the same morphism `Y ⟶
Proj(A)`. -/
theorem classifyingMorphism_veroneseRestrict (t : Triple 𝒜 Y) (k : ℕ) (hk : 0 < k) :
    (t.veroneseRestrict k hk).classifyingMorphism = t.classifyingMorphism := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have := t.isInvertible
  have hp := isCompatible_classifyingPair 𝒜 t.deg_pos t.psi t.generated
  have hq := isCompatible_classifyingPair 𝒜 (Nat.mul_pos hk t.deg_pos)
    (ProjVeroneseRestrict.veroneseRestrict 𝒜 t.psi (k' + 1))
    (ProjVeroneseRestrict.iSup_nonvanishingOpen_veroneseRestrict 𝒜 t.psi (k' + 1) t.generated)
  have hW : ∀ f : 𝒜 t.deg,
      nonvanishingOpen Y t.module (psiSection 𝒜 t.psi f)
        ≤ toProj 𝒜 (classifyingPair 𝒜 (Nat.mul_pos hk t.deg_pos)
            (ProjVeroneseRestrict.veroneseRestrict 𝒜 t.psi (k' + 1))
            (ProjVeroneseRestrict.iSup_nonvanishingOpen_veroneseRestrict 𝒜 t.psi (k' + 1)
              t.generated)).1 ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A) := fun f ↦ by
    have hfk : (f : A) ^ (k' + 1) ∈ 𝒜 ((k' + 1) * t.deg) := pow_mem f.2 (k' + 1)
    rw [← AlgebraicGeometry.Proj.basicOpen_pow 𝒜 (f : A) (k' + 1) (Nat.succ_pos k'),
      preimage_basicOpen_eq 𝒜 hq ⟨(f : A) ^ (k' + 1), hfk⟩,
      nonvanishingOpen_psiSection_veroneseRestrict 𝒜 t.psi (k' + 1) f.2 hfk,
      nonvanishingOpen_psiSection 𝒜 t.psi f]
    exact t.psi.le_nonvanishingOpen_pow f.2 (k' + 1)
  exact eq_of_appLE_eq_on_away_of_cover 𝒜 t.deg_pos t.generated hW
    (fun f ↦ (preimage_basicOpen_eq 𝒜 hp f).ge)
    fun f n a ha ↦ (appLE_eq_veroneseRestrict 𝒜 hp hq f
      (preimage_basicOpen_eq 𝒜 hp f).ge (hW f)
      (nonvanishingOpen_psiSection 𝒜 t.psi f).le n a ha).symm

end DCAG.AlgebraicGeometry.ProjTripleVeroneseMorphism
