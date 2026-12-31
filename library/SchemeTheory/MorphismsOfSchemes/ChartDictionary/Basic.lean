/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChartDictionary/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.AffineOpenHom
public import SchemeTheory.MorphismsOfSchemes.AmpleImmersionReduction.Charts
public import SchemeTheory.MorphismsOfSchemes.ChartImmersionAssembly.Basic

/-!
# The morphism of sections in the coordinates of a chart

Let `p : X ⟶ ℙⁿ_S` be the morphism of generating sections `s₀, …, sₙ` of an invertible module. On
`X_{sᵢ}` it sends the coordinate `Tₖ / Tᵢ` to the ratio `sₖ / sᵢ`. So it is a closed immersion of
`X_{sᵢ}` into the part of `D₊(Tᵢ)` over an affine open `V` of `S` if the ratios generate `Γ(X,
X_{sᵢ})` over `Γ(S, V)`.

## Main definitions

* `DCAG.ChartDictionary.awayCoord`, `DCAG.ChartDictionary.chartCoord`,
  `DCAG.ChartDictionary.chartCoordOver`, `DCAG.ChartDictionary.chartCoordChart`: the coordinate `Tₖ
  / Tᵢ` in the localization, on `ℙⁿ_ℤ`, on `ℙⁿ_S` and over an open of `S`.

## Main results

* `DCAG.ChartDictionary.appLE_chartCoordOver`: the image of `Tₖ / Tᵢ` is `sₖ / sᵢ`.
* `DCAG.ChartDictionary.isAffineOpen_chartOpenOver`: the part of `D₊(Tᵢ)` over an affine open is
  affine.
* `DCAG.ChartDictionary.isClosedImmersion_resLE_chartOpenOver`: the closed immersion.

## References

* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open HomogeneousLocalization
open DCAG.ProjectiveFromSections DCAG.ProjGlobalSectionsAppTop
open DCAG.SectionsToProjectiveSpace

universe u

namespace DCAG.ChartDictionary

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

/-! ### The chart coordinate -/

/-- The coordinate `Tₖ / Tᵢ` as an element of the degree-zero part of `ℤ[T₀, …, Tₙ]` localized at
`Tᵢ`. -/
def awayCoord (n : ℕ) (i k : Fin (n + 1)) :
    Away (coordGrading.{u} n) (MvPolynomial.X i) :=
  Away.mk (coordGrading.{u} n) (X_mem_coordGrading_one i) 1 (MvPolynomial.X k)
    (by simpa using X_mem_coordGrading_one k)

/-- The coordinate `Tₖ / Tᵢ` as a section over `D₊(Tᵢ)` of `ℙⁿ_ℤ`. -/
def chartCoord (n : ℕ) (i k : Fin (n + 1)) :
    Γ(projectiveSpaceAtUniverse.{u} n,
      Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i)) :=
  (Proj.basicOpenIsoAway (coordGrading.{u} n) (MvPolynomial.X i)
    (X_mem_coordGrading_one i) Nat.one_pos).hom (awayCoord.{u} n i k)

/-! ### The dictionary at the integral model -/

variable {Y : Scheme.{u}}

/-- The nonvanishing open of the `i`-th section lies in the preimage of `D₊(Tᵢ)`. -/
theorem preimage_le (s : Fin (n + 1) → Γ(Y, ⊤)) (hs : Ideal.span (Set.range s) = ⊤)
    (i : Fin (n + 1)) :
    Y.basicOpen (sectionsHom s (MvPolynomial.X i)) ≤
      toProjectiveSpaceAtUniverse s hs ⁻¹ᵁ
        Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i) :=
  (Proj.fromOfGlobalSections_preimage_basicOpen (coordGrading.{u} n) (sectionsHom s)
    (map_irrelevant_eq_top s hs) Nat.one_pos (X_mem_coordGrading_one i)).ge

/-- On sections over `D₊(Tᵢ)`, the morphism to `ℙⁿ_ℤ` of a family of functions is the map from the
degree-zero part of the localization. -/
theorem basicOpenIsoAway_hom_appLE (s : Fin (n + 1) → Γ(Y, ⊤))
    (hs : Ideal.span (Set.range s) = ⊤) (i : Fin (n + 1)) :
    (Proj.basicOpenIsoAway (coordGrading.{u} n) (MvPolynomial.X i)
        (X_mem_coordGrading_one i) Nat.one_pos).hom ≫
      (toProjectiveSpaceAtUniverse s hs).appLE
        (Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i))
        (Y.basicOpen (sectionsHom s (MvPolynomial.X i))) (preimage_le s hs i) =
      CommRingCat.ofHom (projAwayHom (coordGrading.{u} n) (sectionsHom s)) := by
  have h1 : (Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i)).topIso.inv ≫
      (Proj.toBasicOpenOfGlobalSections (coordGrading.{u} n) (sectionsHom s) rfl Nat.one_pos
        (X_mem_coordGrading_one i)).appTop =
      (toProjectiveSpaceAtUniverse s hs).appLE
        (Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i))
        (Y.basicOpen (sectionsHom s (MvPolynomial.X i))) (preimage_le s hs i) ≫
      (Y.basicOpen (sectionsHom s (MvPolynomial.X i))).topIso.inv :=
    (congrArg (fun q : (Y.basicOpen (sectionsHom s (MvPolynomial.X i))).toScheme ⟶
        (Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i)).toScheme ↦
      (Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i)).topIso.inv ≫ q.appTop)
      (resLE_toProjectiveSpaceAtUniverse s hs i)).symm.trans
        (topIso_inv_resLE_appTop (toProjectiveSpaceAtUniverse s hs) (preimage_le s hs i))
  have h2 := toBasicOpenOfGlobalSections_appTop (coordGrading.{u} n) (sectionsHom s)
    Nat.one_pos (X_mem_coordGrading_one i)
  refine (cancel_mono (Y.basicOpen (sectionsHom s (MvPolynomial.X i))).topIso.inv).mp ?_
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun z ↦ (Proj.basicOpenIsoAway (coordGrading.{u} n) (MvPolynomial.X i)
      (X_mem_coordGrading_one i) Nat.one_pos).hom ≫ z) h1.symm).trans h2)

/-- The morphism to `ℙⁿ_ℤ` of functions `s₀, …, sₙ` that generate the unit ideal sends `Tₖ / Tᵢ` to
`sₖ / sᵢ` on the nonvanishing open of `sᵢ`. -/
theorem appLE_chartCoord (s : Fin (n + 1) → Γ(Y, ⊤)) (hs : Ideal.span (Set.range s) = ⊤)
    (i k : Fin (n + 1)) :
    ((toProjectiveSpaceAtUniverse s hs).appLE
        (Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i))
        (Y.basicOpen (sectionsHom s (MvPolynomial.X i))) (preimage_le s hs i)).hom
      (chartCoord.{u} n i k) =
      resTop (Y.basicOpen (sectionsHom s (MvPolynomial.X i))) (s k) *
        resTopBasicOpenInv (sectionsHom s (MvPolynomial.X i)) := by
  have h := CategoryTheory.ConcreteCategory.congr_hom
    (basicOpenIsoAway_hom_appLE s hs i) (awayCoord.{u} n i k)
  simp only [CommRingCat.hom_ofHom] at h
  refine h.trans (Eq.trans (projAwayHom_apply_mk (coordGrading.{u} n) (sectionsHom s)
    (X_mem_coordGrading_one i) 1 (MvPolynomial.X k)
    (by simpa using X_mem_coordGrading_one k)) ?_)
  rw [sectionsHom_X s k, pow_one]

/-- The restriction of a global section to `⊤` is the section. -/
theorem resTop_top (a : Γ(Y, ⊤)) : resTop (⊤ : Y.Opens) a = a := by
  simp [resTop]

/-- If `sᵢ = 1`, the morphism to `ℙⁿ_ℤ` of functions `s₀, …, sₙ` sends `Tₖ / Tᵢ` to `sₖ`. -/
theorem appLE_chartCoord_top (s : Fin (n + 1) → Γ(Y, ⊤)) (hs : Ideal.span (Set.range s) = ⊤)
    {i : Fin (n + 1)} (hi : s i = 1) (k : Fin (n + 1))
    (e : (⊤ : Y.Opens) ≤ toProjectiveSpaceAtUniverse s hs ⁻¹ᵁ
      Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i)) :
    ((toProjectiveSpaceAtUniverse s hs).appLE
      (Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i)) ⊤ e).hom
      (chartCoord.{u} n i k) = s k := by
  have hB : Y.basicOpen (sectionsHom s (MvPolynomial.X i)) = ⊤ := by
    rw [sectionsHom_X, hi, Scheme.basicOpen_one]
  have hstep := Scheme.Hom.appLE_map (toProjectiveSpaceAtUniverse s hs)
    (U := Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i)) (preimage_le s hs i)
    (homOfLE hB.ge).op
  have happ := CategoryTheory.ConcreteCategory.congr_hom hstep (chartCoord.{u} n i k)
  simp only [CommRingCat.hom_comp] at happ
  have hres : ∀ a : Γ(Y, ⊤), (Y.presheaf.map (homOfLE hB.ge).op).hom
      (resTop (Y.basicOpen (sectionsHom s (MvPolynomial.X i))) a) = a := fun a ↦ by
    rw [resTop_resTop hB.ge a, resTop_top]
  have hden : (Y.presheaf.map (homOfLE hB.ge).op).hom
      (resTopBasicOpenInv (sectionsHom s (MvPolynomial.X i))) = 1 := by
    have hv : resTop (Y.basicOpen (sectionsHom s (MvPolynomial.X i)))
          (sectionsHom s (MvPolynomial.X i)) *
        resTopBasicOpenInv (sectionsHom s (MvPolynomial.X i)) = 1 :=
      (isUnit_resTop_basicOpen _).unit.mul_inv
    have h1 := congrArg (Y.presheaf.map (homOfLE hB.ge).op).hom hv
    rw [map_mul, map_one, hres] at h1
    exact (one_mul _).symm.trans (congrArg (· * _) ((sectionsHom_X s i).trans hi).symm |>.trans h1)
  have hfinal : (Y.presheaf.map (homOfLE hB.ge).op).hom
      (resTop (Y.basicOpen (sectionsHom s (MvPolynomial.X i))) (s k) *
        resTopBasicOpenInv (sectionsHom s (MvPolynomial.X i))) = s k := by
    rw [map_mul, hres, hden, mul_one]
  exact happ.symm.trans ((congrArg (fun z ↦ (Y.presheaf.map (homOfLE hB.ge).op).hom z)
    (appLE_chartCoord s hs i k)).trans hfinal)

/-! ### The dictionary over a base scheme -/

variable {X : Scheme.{u}} {L : X.Modules} [DCAG.Ample.IsInvertibleModule X L]

/-- The coordinate `Tₖ / Tᵢ` as a section over `D₊(Tᵢ)` of `ℙⁿ_S`. -/
def chartCoordOver (n : ℕ) (S : Scheme.{u}) (i k : Fin (n + 1)) :
    Γ(projectiveSpaceOver n S, ProjectiveSpace.standardOpen n S i) :=
  ((projectiveSpaceOver.toIntegralAtUniverse n S).appLE
    (Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i))
    (ProjectiveSpace.standardOpen n S i) le_rfl).hom (chartCoord.{u} n i k)

/-- On sections over an open `U`, the inclusion of `U` is the isomorphism `Γ(X, U) ≅ Γ(U, ⊤)`. -/
theorem ι_appLE_top (U : X.Opens) (e : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) :
    U.ι.appLE U ⊤ e = U.topIso.inv := by
  simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
  exact congrArg X.presheaf.map (Subsingleton.elim _ _)

/-- On functions, the restriction of a morphism to an open `U` is the morphism itself, up to the
isomorphism `Γ(X, U) ≅ Γ(U, ⊤)`. -/
private theorem topIso_inv_appLE {Z : Scheme.{u}} (g : X ⟶ Z) {W : Z.Opens} {U : X.Opens}
    (e : U ≤ g ⁻¹ᵁ W) (e' : (⊤ : U.toScheme.Opens) ≤ (U.ι ≫ g) ⁻¹ᵁ W) (a : Γ(Z, W)) :
    (U.topIso.inv).hom ((g.appLE W U e).hom a) = ((U.ι ≫ g).appLE W ⊤ e').hom a := by
  have etop : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := fun x _ ↦ x.2
  rw [← ι_appLE_top U etop]
  exact CategoryTheory.ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE U.ι g W U ⊤ e etop) a

/-- If `p : X ⟶ ℙⁿ_S` is given on `X_{sᵢ}` by the ratios of sections `s₀, …, sₙ`, it sends
`Tₖ / Tᵢ` to `sₖ / sᵢ`. -/
theorem appLE_chartCoordOver (s : Fin (n + 1) → Γ(L, ⊤)) {S : Scheme.{u}}
    (p : X ⟶ projectiveSpaceOver n S) (i : Fin (n + 1))
    (hchart : (nvCover s i).ι ≫ p ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
      toProjectiveSpaceAtUniverse (chartRatio s i) (span_range_chartRatio s i))
    (e : nvCover s i ≤ p ⁻¹ᵁ ProjectiveSpace.standardOpen n S i) (k : Fin (n + 1)) :
    (p.appLE (ProjectiveSpace.standardOpen n S i) (nvCover s i) e).hom
      (chartCoordOver.{u} n S i k) = ratio s i k := by
  let q := projectiveSpaceOver.toIntegralAtUniverse n S
  let D := Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i)
  have hpre : toProjectiveSpaceAtUniverse (chartRatio s i) (span_range_chartRatio s i) ⁻¹ᵁ D =
      ⊤ := by
    rw [preimage_basicOpen, chartRatio_self, Scheme.basicOpen_one]
  have e' : (⊤ : (nvCover s i).toScheme.Opens) ≤ ((nvCover s i).ι ≫ p ≫ q) ⁻¹ᵁ D :=
    fun x _ ↦ e x.2
  have h1 := CategoryTheory.ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE p q D
    (ProjectiveSpace.standardOpen n S i) (nvCover s i) le_rfl e) (chartCoord.{u} n i k)
  have h2 := CategoryTheory.ConcreteCategory.congr_hom
    (DCAG.AffineAlgebraEquivalence.appLE_congr_hom hchart e' hpre.ge) (chartCoord.{u} n i k)
  refine (ConcreteCategory.bijective_of_isIso (nvCover s i).topIso.inv).1 ?_
  exact (congrArg ((nvCover s i).topIso.inv).hom h1).trans
    ((topIso_inv_appLE (p ≫ q) e e' _).trans (h2.trans (appLE_chartCoord_top (chartRatio s i)
      (span_range_chartRatio s i) (chartRatio_self s i) k hpre.ge)))

/-! ### The chart cut down over an open of the base -/

/-- The part of `D₊(Tᵢ)` over `V` lies in `D₊(Tᵢ)`. -/
theorem chartOpenOver_le_standardOpen (n : ℕ) (S : Scheme.{u}) (i : Fin (n + 1)) (V : S.Opens) :
    DCAG.ChartImmersionAssembly.chartOpenOver n S i V ≤
      ProjectiveSpace.standardOpen n S i := inf_le_left

/-- The part of `D₊(Tᵢ)` over `V` lies over `V`. -/
theorem chartOpenOver_le_preimage (n : ℕ) (S : Scheme.{u}) (i : Fin (n + 1)) (V : S.Opens) :
    DCAG.ChartImmersionAssembly.chartOpenOver n S i V ≤
      pullback.fst (terminal.from S)
        (terminal.from (projectiveSpaceAtUniverse.{u} n)) ⁻¹ᵁ V := inf_le_right

/-- The coordinate `Tₖ / Tᵢ` as a section over the part of `D₊(Tᵢ)` over `V`. -/
def chartCoordChart (n : ℕ) (S : Scheme.{u}) (i : Fin (n + 1)) (V : S.Opens) (k : Fin (n + 1)) :
    Γ(projectiveSpaceOver n S, DCAG.ChartImmersionAssembly.chartOpenOver n S i V) :=
  ((projectiveSpaceOver n S).presheaf.map
    (homOfLE (chartOpenOver_le_standardOpen n S i V)).op).hom (chartCoordOver.{u} n S i k)

/-- On sections over the part of `D₊(Tᵢ)` over `V`, the morphism `p` sends `Tₖ / Tᵢ` to `sₖ / sᵢ`.
-/
theorem appLE_chartCoordChart (s : Fin (n + 1) → Γ(L, ⊤)) {S : Scheme.{u}}
    (p : X ⟶ projectiveSpaceOver n S) (i : Fin (n + 1))
    (hchart : (nvCover s i).ι ≫ p ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
      toProjectiveSpaceAtUniverse (chartRatio s i) (span_range_chartRatio s i))
    (V : S.Opens)
    (e : nvCover s i ≤ p ⁻¹ᵁ DCAG.ChartImmersionAssembly.chartOpenOver n S i V)
    (k : Fin (n + 1)) :
    (p.appLE (DCAG.ChartImmersionAssembly.chartOpenOver n S i V) (nvCover s i) e).hom
      (chartCoordChart.{u} n S i V k) = ratio s i k := by
  have h := Scheme.Hom.map_appLE p e (homOfLE (chartOpenOver_le_standardOpen n S i V)).op
  exact (CategoryTheory.ConcreteCategory.congr_hom h (chartCoordOver.{u} n S i k)).trans
    (appLE_chartCoordOver s p i hchart _ k)

/-- On functions from `V`, the morphism `p` is the map `Γ(S, V) ⟶ Γ(X, X_{sᵢ})` of `f`. -/
theorem appLE_baseSection (s : Fin (n + 1) → Γ(L, ⊤)) {S : Scheme.{u}} {f : X ⟶ S}
    (p : X ⟶ projectiveSpaceOver n S)
    (hpf : p ≫ pullback.fst (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} n)) = f)
    (i : Fin (n + 1)) (V : S.Opens) (hle : nvCover s i ≤ f ⁻¹ᵁ V)
    (e : nvCover s i ≤ p ⁻¹ᵁ DCAG.ChartImmersionAssembly.chartOpenOver n S i V)
    (r : Γ(S, V)) :
    (p.appLE (DCAG.ChartImmersionAssembly.chartOpenOver n S i V) (nvCover s i) e).hom
      (((pullback.fst (terminal.from S)
        (terminal.from (projectiveSpaceAtUniverse.{u} n))).appLE V
          (DCAG.ChartImmersionAssembly.chartOpenOver n S i V)
          (chartOpenOver_le_preimage n S i V)).hom r) =
      (f.appLE V (nvCover s i) hle).hom r := by
  have h := Scheme.Hom.appLE_comp_appLE p
    (pullback.fst (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} n)))
    V (DCAG.ChartImmersionAssembly.chartOpenOver n S i V) (nvCover s i)
    (chartOpenOver_le_preimage n S i V) e
  exact (CategoryTheory.ConcreteCategory.congr_hom h r).trans
    (CategoryTheory.ConcreteCategory.congr_hom
      (DCAG.AffineAlgebraEquivalence.appLE_congr_hom hpf _ hle) r)

/-- If the ratios `sₖ / sᵢ` and the functions from `V` generate `Γ(X, X_{sᵢ})`, the map to it from
the sections over the part of `D₊(Tᵢ)` over `V` is surjective. -/
theorem surjective_appLE_chartOpenOver (s : Fin (n + 1) → Γ(L, ⊤)) {S : Scheme.{u}} {f : X ⟶ S}
    (p : X ⟶ projectiveSpaceOver n S)
    (hpf : p ≫ pullback.fst (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} n)) = f)
    (i : Fin (n + 1))
    (hchart : (nvCover s i).ι ≫ p ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
      toProjectiveSpaceAtUniverse (chartRatio s i) (span_range_chartRatio s i))
    (V : S.Opens) (hle : nvCover s i ≤ f ⁻¹ᵁ V)
    (e : nvCover s i ≤ p ⁻¹ᵁ DCAG.ChartImmersionAssembly.chartOpenOver n S i V)
    (hgen : ∀ y : Γ(X, nvCover s i), y ∈ Subring.closure
      (Set.range (fun r ↦ (f.appLE V (nvCover s i) hle).hom r) ∪ Set.range (ratio s i))) :
    Function.Surjective
      (p.appLE (DCAG.ChartImmersionAssembly.chartOpenOver n S i V) (nvCover s i) e).hom := by
  have hsub : Subring.closure
      (Set.range (fun r ↦ (f.appLE V (nvCover s i) hle).hom r) ∪ Set.range (ratio s i)) ≤
      (p.appLE (DCAG.ChartImmersionAssembly.chartOpenOver n S i V)
        (nvCover s i) e).hom.range := by
    refine Subring.closure_le.mpr ?_
    rintro z (⟨r, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨_, appLE_baseSection s p hpf i V hle e r⟩
    · exact ⟨_, appLE_chartCoordChart s p i hchart V e k⟩
  exact fun y ↦ hsub (hgen y)

/-! ### The chart over an affine open of the base is affine -/

/-- The standard open `D₊(Tᵢ)` of `ℙⁿ_S` is affine over `S`. -/
instance isAffineHom_standardOpen_over (n : ℕ) (S : Scheme.{u}) (i : Fin (n + 1)) :
    IsAffineHom ((ProjectiveSpace.standardOpen n S i).ι ≫
      pullback.fst (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} n))) := by
  have sqA := isPullback_morphismRestrict (projectiveSpaceOver.toIntegralAtUniverse n S)
    (Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i))
  have sqB : IsPullback (projectiveSpaceOver.toIntegralAtUniverse n S)
      (pullback.fst (terminal.from S)
        (terminal.from (projectiveSpaceAtUniverse.{u} n)))
      (terminal.from (projectiveSpaceAtUniverse.{u} n)) (terminal.from S) :=
    (IsPullback.of_hasPullback (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} n))).flip
  have hD : IsAffine ((Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i) :
      (projectiveSpaceAtUniverse.{u} n).Opens)).toScheme :=
    Proj.isAffineOpen_basicOpen (coordGrading.{u} n) (MvPolynomial.X i)
      (X_mem_coordGrading_one i) Nat.one_pos
  have hterm : (Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i) :
        (projectiveSpaceAtUniverse.{u} n).Opens).ι ≫
      terminal.from (projectiveSpaceAtUniverse.{u} n) =
      terminal.from (Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i) :
        (projectiveSpaceAtUniverse.{u} n).Opens).toScheme :=
    terminal.hom_ext _ _
  have hg : IsAffineHom ((Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i) :
      (projectiveSpaceAtUniverse.{u} n).Opens).ι ≫
      terminal.from (projectiveSpaceAtUniverse.{u} n)) :=
    hterm ▸ inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (sqA.paste_vert sqB) hg

/-- The part of `D₊(Tᵢ)` over an affine open of `S` is affine. -/
theorem isAffineOpen_chartOpenOver (n : ℕ) (S : Scheme.{u}) (i : Fin (n + 1)) {V : S.Opens}
    (hV : IsAffineOpen V) :
    IsAffineOpen (DCAG.ChartImmersionAssembly.chartOpenOver n S i V) := by
  have hpre := hV.preimage ((ProjectiveSpace.standardOpen n S i).ι ≫
    pullback.fst (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} n)))
  have himg := hpre.image_of_isOpenImmersion (ProjectiveSpace.standardOpen n S i).ι
  have heq : (ProjectiveSpace.standardOpen n S i).ι ''ᵁ
      (((ProjectiveSpace.standardOpen n S i).ι ≫
        pullback.fst (terminal.from S)
          (terminal.from (projectiveSpaceAtUniverse.{u} n))) ⁻¹ᵁ V) =
      DCAG.ChartImmersionAssembly.chartOpenOver n S i V := by
    rw [Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι]
    rfl
  exact heq ▸ himg

/-! ### The chart-local closed immersion -/

/-- If a morphism is surjective on sections over opens `W` and `T`, its restriction `T ⟶ W` is
surjective on global sections. -/
theorem surjective_appTop_resLE_of_surjective {Y Z : Scheme.{u}} (g : Y ⟶ Z) {W : Z.Opens}
    {T : Y.Opens} (e : T ≤ g ⁻¹ᵁ W) (h : Function.Surjective (g.appLE W T e).hom) :
    Function.Surjective ((g.resLE W T e).appTop).hom := by
  intro y
  obtain ⟨x, hx⟩ := h ((T.topIso.hom).hom y)
  refine ⟨(W.topIso.inv).hom x, ?_⟩
  have hkey := CategoryTheory.ConcreteCategory.congr_hom (topIso_inv_resLE_appTop g e) x
  have hy : (T.topIso.inv).hom ((T.topIso.hom).hom y) = y :=
    CategoryTheory.ConcreteCategory.congr_hom T.topIso.hom_inv_id y
  exact hkey.trans ((congrArg (T.topIso.inv).hom hx).trans hy)

/-- If `X_{sᵢ}` lies over `V`, the morphism `p` sends it into the part of `D₊(Tᵢ)` over `V`. -/
theorem nvCover_le_preimage_chartOpenOver (s : Fin (n + 1) → Γ(L, ⊤)) {S : Scheme.{u}}
    {f : X ⟶ S} (p : X ⟶ projectiveSpaceOver n S)
    (hpf : p ≫ pullback.fst (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} n)) = f)
    (i : Fin (n + 1))
    (hchart : (nvCover s i).ι ≫ p ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
      toProjectiveSpaceAtUniverse (chartRatio s i) (span_range_chartRatio s i))
    (V : S.Opens) (hle : nvCover s i ≤ f ⁻¹ᵁ V) :
    nvCover s i ≤ p ⁻¹ᵁ DCAG.ChartImmersionAssembly.chartOpenOver n S i V := by
  rw [DCAG.ChartImmersionAssembly.chartOpenOver, Scheme.Hom.preimage_inf]
  refine le_inf
    (DCAG.ChartImmersionAssembly.nvCover_le_preimage_chartOpen s p i hchart) ?_
  rwa [← Scheme.Hom.comp_preimage, hpf]

/-- If `X_{sᵢ}` and `V` are affine and the ratios `sₖ / sᵢ` and the functions from `V` generate
`Γ(X, X_{sᵢ})`, then `p` is a closed immersion of `X_{sᵢ}` into the part of `D₊(Tᵢ)` over `V`. -/
theorem isClosedImmersion_resLE_chartOpenOver (s : Fin (n + 1) → Γ(L, ⊤)) {S : Scheme.{u}}
    {f : X ⟶ S} (p : X ⟶ projectiveSpaceOver n S)
    (hpf : p ≫ pullback.fst (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} n)) = f)
    (i : Fin (n + 1))
    (hchart : (nvCover s i).ι ≫ p ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
      toProjectiveSpaceAtUniverse (chartRatio s i) (span_range_chartRatio s i))
    {V : S.Opens} (hV : IsAffineOpen V) (hle : nvCover s i ≤ f ⁻¹ᵁ V)
    (haff : IsAffineOpen (nvCover s i))
    (hgen : ∀ y : Γ(X, nvCover s i), y ∈ Subring.closure
      (Set.range (fun r ↦ (f.appLE V (nvCover s i) hle).hom r) ∪ Set.range (ratio s i))) :
    IsClosedImmersion (p.resLE (DCAG.ChartImmersionAssembly.chartOpenOver n S i V)
      (nvCover s i) (nvCover_le_preimage_chartOpenOver s p hpf i hchart V hle)) := by
  have h1 : IsAffine (nvCover s i).toScheme := haff
  have h2 : IsAffine (DCAG.ChartImmersionAssembly.chartOpenOver n S i V).toScheme :=
    isAffineOpen_chartOpenOver n S i hV
  exact IsClosedImmersion.of_surjective_of_isAffine _
    (surjective_appTop_resLE_of_surjective p _
      (surjective_appLE_chartOpenOver s p hpf i hchart V hle _ hgen))

/-- Under the same assumptions, `p` is an immersion of `X_{sᵢ}` into `D₊(Tᵢ)`. -/
theorem exists_isImmersion_standardOpen (s : Fin (n + 1) → Γ(L, ⊤)) {S : Scheme.{u}}
    {f : X ⟶ S} (p : X ⟶ projectiveSpaceOver n S)
    (hpf : p ≫ pullback.fst (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} n)) = f)
    (i : Fin (n + 1))
    (hchart : (nvCover s i).ι ≫ p ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
      toProjectiveSpaceAtUniverse (chartRatio s i) (span_range_chartRatio s i))
    {V : S.Opens} (hV : IsAffineOpen V) (hle : nvCover s i ≤ f ⁻¹ᵁ V)
    (haff : IsAffineOpen (nvCover s i))
    (hgen : ∀ y : Γ(X, nvCover s i), y ∈ Subring.closure
      (Set.range (fun r ↦ (f.appLE V (nvCover s i) hle).hom r) ∪ Set.range (ratio s i))) :
    ∃ g : (nvCover s i).toScheme ⟶ (ProjectiveSpace.standardOpen n S i).toScheme,
      IsImmersion g ∧
        g ≫ (ProjectiveSpace.standardOpen n S i).ι = (nvCover s i).ι ≫ p := by
  have := isClosedImmersion_resLE_chartOpenOver s p hpf i hchart hV hle haff hgen
  exact DCAG.AmpleImmersionReduction.exists_isImmersion_standardOpen_of_isClosedImmersion_le
    s p i (DCAG.ChartImmersionAssembly.chartOpenOver n S i V)
    (chartOpenOver_le_standardOpen n S i V) _ (Scheme.Hom.resLE_comp_ι _ _)

/-- If a subset of `U` generates an `R`-algebra `A`, then `U` and the image of `R` generate the ring
`A`. -/
theorem mem_closure_of_adjoin_eq_top {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {T U : Set A} (hTU : T ⊆ U) (h : Algebra.adjoin R T = ⊤) (x : A) :
    x ∈ Subring.closure (Set.range (algebraMap R A) ∪ U) := by
  have hx : x ∈ Algebra.adjoin R T := h ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact Subring.subset_closure (Or.inr (hTU hy))
  | algebraMap r => exact Subring.subset_closure (Or.inl ⟨r, rfl⟩)
  | add y z _ _ hy hz => exact add_mem hy hz
  | mul y z _ _ hy hz => exact mul_mem hy hz

end DCAG.ChartDictionary
