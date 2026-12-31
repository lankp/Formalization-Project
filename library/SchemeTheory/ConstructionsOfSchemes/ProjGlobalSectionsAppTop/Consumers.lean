/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjGlobalSectionsAppTop/Consumers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjGlobalSectionsAppTop.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Ratio
public import SchemeTheory.ConstructionsOfSchemes.SectionsToProjectiveSpace.Basic
public import SchemeTheory.ConstructionsOfSchemes.SegreEmbedding.PolyChart

/-!
# Pullback and scaling of the morphism to projective space

The morphism to projective space of a generating family of global sections of the structure sheaf is
compatible with pullback, and it does not change when the family is multiplied by a unit.

## Main results

* `DCAG.ProjGlobalSectionsAppTop.toProjectiveSpaceAtUniverse_unit_mul`: the morphism to projective
  space does not change when the family is multiplied by a unit.
* `DCAG.ProjGlobalSectionsAppTop.comp_toProjectiveSpaceAtUniverse`: the morphism to projective space
  of a family of sections, preceded by a morphism `g`, is that of the pulled back family.

## References

* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open HomogeneousLocalization

universe u

namespace DCAG.ProjGlobalSectionsAppTop

/-! ### Recognizing a chart morphism built from a second ring map -/

section Charts

variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{u}} {t : A} {d : ℕ}

/-- The chart morphism restricted along an inclusion `V ≤ X_{f t}`, on global sections. -/
theorem homOfLE_toBasicOpenOfGlobalSections_appTop (f : A →+* Γ(X, ⊤)) (h0d : 0 < d)
    (hd : t ∈ 𝒜 d) {V : X.Opens} (hle : V ≤ X.basicOpen (f t)) :
    (Proj.basicOpenIsoAway 𝒜 t hd h0d).hom ≫ (Proj.basicOpen 𝒜 t).topIso.inv ≫
        (X.homOfLE hle ≫ Proj.toBasicOpenOfGlobalSections 𝒜 f rfl h0d hd).appTop =
      CommRingCat.ofHom ((X.presheaf.map (homOfLE hle).op).hom.comp (projAwayHom 𝒜 f)) ≫
        V.topIso.inv := by
  rw [Scheme.Hom.comp_appTop, toBasicOpenOfGlobalSections_appTop_assoc 𝒜 f h0d hd,
    DCAG.SectionsToProjectiveSpace.topIso_inv_homOfLE_appTop hle, CommRingCat.ofHom_comp,
    CommRingCat.ofHom_hom, Category.assoc]

/-- Two ring maps whose chart morphisms have the same effect on sections have the same chart
morphism, after restricting the larger chart to the smaller one. -/
theorem toBasicOpenOfGlobalSections_eq_of_projAwayHom (f₁ f₂ : A →+* Γ(X, ⊤)) (h0d : 0 < d)
    (hd : t ∈ 𝒜 d) (hle : X.basicOpen (f₂ t) ≤ X.basicOpen (f₁ t))
    (hψ : (X.presheaf.map (homOfLE hle).op).hom.comp (projAwayHom 𝒜 f₁) = projAwayHom 𝒜 f₂) :
    X.homOfLE hle ≫ Proj.toBasicOpenOfGlobalSections 𝒜 f₁ rfl h0d hd =
      Proj.toBasicOpenOfGlobalSections 𝒜 f₂ rfl h0d hd := by
  refine eq_toBasicOpenOfGlobalSections 𝒜 f₂ h0d hd _ ?_
  rw [homOfLE_toBasicOpenOfGlobalSections_appTop 𝒜 f₁ h0d hd hle, hψ]

/-- `AlgebraicGeometry.Scheme.Hom.resLE` on global sections is
`AlgebraicGeometry.Scheme.Hom.appLE`. -/
theorem topIso_inv_resLE_appTop {Y Z : Scheme.{u}} (g : Y ⟶ Z) {U : Z.Opens} {V : Y.Opens}
    (e : V ≤ g ⁻¹ᵁ U) :
    U.topIso.inv ≫ (g.resLE U V e).appTop = g.appLE U V e ≫ V.topIso.inv := by
  change U.topIso.inv ≫ (g.resLE U V e).app ⊤ = _
  rw [Scheme.Hom.resLE_app_top]
  exact Iso.inv_hom_id_assoc _ _

/-- The chart morphism precomposed with the restriction of `g : Y ⟶ X`, on global sections. -/
theorem resLE_toBasicOpenOfGlobalSections_appTop {Y : Scheme.{u}} (g : Y ⟶ X)
    (f : A →+* Γ(X, ⊤)) (h0d : 0 < d) (hd : t ∈ 𝒜 d) {V : Y.Opens}
    (e : V ≤ g ⁻¹ᵁ X.basicOpen (f t)) :
    (Proj.basicOpenIsoAway 𝒜 t hd h0d).hom ≫ (Proj.basicOpen 𝒜 t).topIso.inv ≫
        (g.resLE (X.basicOpen (f t)) V e ≫
          Proj.toBasicOpenOfGlobalSections 𝒜 f rfl h0d hd).appTop =
      CommRingCat.ofHom ((g.appLE (X.basicOpen (f t)) V e).hom.comp (projAwayHom 𝒜 f)) ≫
        V.topIso.inv := by
  rw [Scheme.Hom.comp_appTop, toBasicOpenOfGlobalSections_appTop_assoc 𝒜 f h0d hd,
    topIso_inv_resLE_appTop, CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, Category.assoc]

/-- If two ring homomorphisms `projAwayHom` agree up to pullback along `g`, then the chart morphism
of the pulled back ring map is the restriction of `g` followed by the chart morphism. -/
theorem toBasicOpenOfGlobalSections_eq_of_projAwayHom_resLE {Y : Scheme.{u}} (g : Y ⟶ X)
    (f : A →+* Γ(X, ⊤)) (f' : A →+* Γ(Y, ⊤)) (h0d : 0 < d) (hd : t ∈ 𝒜 d)
    (e : Y.basicOpen (f' t) ≤ g ⁻¹ᵁ X.basicOpen (f t))
    (hψ : (g.appLE (X.basicOpen (f t)) (Y.basicOpen (f' t)) e).hom.comp (projAwayHom 𝒜 f) =
      projAwayHom 𝒜 f') :
    g.resLE (X.basicOpen (f t)) (Y.basicOpen (f' t)) e ≫
        Proj.toBasicOpenOfGlobalSections 𝒜 f rfl h0d hd =
      Proj.toBasicOpenOfGlobalSections 𝒜 f' rfl h0d hd := by
  refine eq_toBasicOpenOfGlobalSections 𝒜 f' h0d hd _ ?_
  rw [resLE_toBasicOpenOfGlobalSections_appTop 𝒜 g f h0d hd e, hψ]

end Charts

/-! ### Scaling a ring map by a unit -/

section Scaling

variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{u}} {t : A} {d : ℕ}

/-- A ring homomorphism sends an inverse of `x` to an inverse of the image of `x`. -/
private theorem mul_map_eq_one {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {x y : R}
    {r : S} (hxy : x * y = 1) (h : φ x = r) : r * φ y = 1 := by
  rw [← h, ← map_mul, hxy, map_one]

/-- `a ^ k · x · cᵏ = x · (c · a)ᵏ`: the cancellation that makes the chart's ring homomorphism
blind to a scaling of the ring map. -/
theorem mul_pow_cancel {R : Type*} [CommRing R] (a c x y : R) (k : ℕ) (h : y = a ^ k * x) :
    y * c ^ k = x * (c * a) ^ k := by
  rw [h, mul_pow]; ring

/-- The ring homomorphism of the chart does not change when the ring map is multiplied in degree `m`
by `aᵐ`. -/
theorem projAwayHom_comp_of_scaling (f₁ f₂ : A →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) (hd : t ∈ 𝒜 d)
    (hle : X.basicOpen (f₂ t) ≤ X.basicOpen (f₁ t)) (ht : f₁ t = a * f₂ t)
    (hpow : ∀ (k : ℕ) (p : A), p ∈ 𝒜 (k • d) → f₁ p = a ^ k * f₂ p) :
    (X.presheaf.map (homOfLE hle).op).hom.comp (projAwayHom 𝒜 f₁) = projAwayHom 𝒜 f₂ := by
  refine away_ringHom_ext 𝒜 hd fun k p hp ↦ ?_
  have hv₁ : resTop (X.basicOpen (f₁ t)) (f₁ t) * resTopBasicOpenInv (f₁ t) = 1 :=
    (isUnit_resTop_basicOpen (f₁ t)).unit.mul_inv
  have hc : resTop (X.basicOpen (f₂ t)) (f₁ t) *
      (X.presheaf.map (homOfLE hle).op).hom (resTopBasicOpenInv (f₁ t)) = 1 := by
    exact mul_map_eq_one _ hv₁ (resTop_resTop hle _)
  have hca : resTop (X.basicOpen (f₂ t)) (f₁ t) =
      resTop (X.basicOpen (f₂ t)) a * resTop (X.basicOpen (f₂ t)) (f₂ t) := by
    rw [ht, map_mul]
  rw [hca] at hc
  have hb : resTop (X.basicOpen (f₂ t)) (f₂ t) *
      ((X.presheaf.map (homOfLE hle).op).hom (resTopBasicOpenInv (f₁ t)) *
        resTop (X.basicOpen (f₂ t)) a) = 1 := by
    linear_combination hc
  rw [RingHom.comp_apply, projAwayHom_apply_mk_of_mul_eq_one 𝒜 f₁ hd k p hp hv₁,
    projAwayHom_apply_mk_of_mul_eq_one 𝒜 f₂ hd k p hp hb, map_mul, map_pow,
    resTop_resTop hle, hpow k p hp, map_mul, map_pow]
  exact mul_pow_cancel _ _ _ _ k rfl

end Scaling

/-! ### The two statements -/

section Statements

open DCAG.SectionsToProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {n : ℕ}

/-- Scaling a family of sections by `a` multiplies `sectionsHom` on an element of degree `m` by
`aᵐ`. -/
theorem sectionsHom_scaled (a : Γ(X, ⊤)) (s : Fin (n + 1) → Γ(X, ⊤)) {m : ℕ}
    {p : coordRing.{u} n} (hp : p ∈ coordGrading.{u} n m) :
    sectionsHom (fun i ↦ a * s i) p = a ^ m * sectionsHom s p :=
  DCAG.AlgebraicGeometry.PolyChart.eval₂_mul_left_of_isHomogeneous _ s a
    ((MvPolynomial.mem_homogeneousSubmodule _ _).1 hp)

/-- Two chart morphisms on a restricted open, glued over `ι`, give the commutation with `g`. -/
private theorem comp_eq_comp_of_restrict {C : Type*} [Category C] {V U Y X T Z : C} (q : V ⟶ U)
    (ιV : V ⟶ Y) (ιU : U ⟶ X) (g : Y ⟶ X) (P : U ⟶ T) (Q : V ⟶ T) (I : T ⟶ Z) (FX : X ⟶ Z)
    (FY : Y ⟶ Z) (hq : q ≫ ιU = ιV ≫ g) (hkey : q ≫ P = Q) (hX : ιU ≫ FX = P ≫ I)
    (hY : ιV ≫ FY = Q ≫ I) : ιV ≫ FY = ιV ≫ g ≫ FX := by
  rw [hY, ← hkey, Category.assoc, ← hX, ← Category.assoc, hq, Category.assoc]

/-- The morphism to projective space does not change when the family is multiplied by a unit. -/
theorem toProjectiveSpaceAtUniverse_unit_mul (u : Γ(X, ⊤)ˣ) (s : Fin (n + 1) → Γ(X, ⊤))
    (hs : Ideal.span (Set.range s) = ⊤)
    (hus : Ideal.span (Set.range fun i ↦ (u : Γ(X, ⊤)) * s i) = ⊤) :
    toProjectiveSpaceAtUniverse (fun i ↦ (u : Γ(X, ⊤)) * s i) hus =
      toProjectiveSpaceAtUniverse s hs := by
  have hcov : IsOpenCover
      (fun i : Fin (n + 1) ↦ X.basicOpen (sectionsHom s (MvPolynomial.X i))) := by
    simpa [IsOpenCover] using iSup_basicOpen_eq_top s hs
  refine (X.openCoverOfIsOpenCover _ hcov).hom_ext _ _ fun (i : Fin (n + 1)) ↦ ?_
  have hd : (MvPolynomial.X i : coordRing.{u} n) ∈ coordGrading.{u} n 1 :=
    X_mem_coordGrading_one i
  have heq : X.basicOpen (sectionsHom (fun j ↦ (u : Γ(X, ⊤)) * s j) (MvPolynomial.X i)) =
      X.basicOpen (sectionsHom s (MvPolynomial.X i)) := by
    rw [sectionsHom_X, sectionsHom_X, Scheme.basicOpen_mul,
      X.basicOpen_of_isUnit u.isUnit, top_inf_eq]
  have hι : ∀ (s' : Fin (n + 1) → Γ(X, ⊤)) (hs' : Ideal.span (Set.range s') = ⊤),
      (X.basicOpen (sectionsHom s' (MvPolynomial.X i))).ι ≫ toProjectiveSpaceAtUniverse s' hs' =
        Proj.toBasicOpenOfGlobalSections (coordGrading.{u} n) (sectionsHom s') rfl Nat.one_pos
            hd ≫ (Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i)).ι :=
    fun _ _ ↦ ι_comp_fromOfGlobalSections _ _ _ Nat.one_pos hd
  have key : X.homOfLE heq.ge ≫ Proj.toBasicOpenOfGlobalSections (coordGrading.{u} n)
        (sectionsHom fun j ↦ (u : Γ(X, ⊤)) * s j) rfl Nat.one_pos hd =
      Proj.toBasicOpenOfGlobalSections (coordGrading.{u} n) (sectionsHom s) rfl Nat.one_pos hd :=
    toBasicOpenOfGlobalSections_eq_of_projAwayHom _ _ _ Nat.one_pos hd heq.ge
      (projAwayHom_comp_of_scaling _ _ _ (u : Γ(X, ⊤)) hd heq.ge (by simp)
        fun k p hp ↦ by simpa using sectionsHom_scaled (u : Γ(X, ⊤)) s hp)
  rw [Scheme.openCoverOfIsOpenCover_f]
  have := comp_eq_comp_of_restrict (X.homOfLE heq.ge) _ _ (𝟙 X) _ _ _ _ _ (by simp) key
    (hι _ hus) (hι s hs)
  rw [Category.id_comp] at this
  exact this.symm

/-- Pushing a family of sections forward along `g : Y ⟶ X` pushes `sectionsHom` forward. -/
theorem sectionsHom_appTop {Y X : Scheme.{u}} {n : ℕ} (g : Y ⟶ X) (s : Fin (n + 1) → Γ(X, ⊤))
    (p : coordRing.{u} n) :
    sectionsHom (fun i ↦ g.appTop (s i)) p = g.appTop (sectionsHom s p) := by
  refine MvPolynomial.induction_on
    (motive := fun q ↦ sectionsHom (fun i ↦ g.appTop (s i)) q = g.appTop (sectionsHom s q)) p
    (fun a ↦ ?_) (fun q r hq hr ↦ by simp [hq, hr]) (fun q j hq ↦ by simp [hq])
  simp [sectionsHom, coeffHom]

/-- Restriction to `U` followed by `AlgebraicGeometry.Scheme.Hom.appLE` is `appTop` followed by
restriction to `V`. -/
theorem resTop_appLE {Y X : Scheme.{u}} (g : Y ⟶ X) {U : X.Opens} {V : Y.Opens}
    (e : V ≤ g ⁻¹ᵁ U) :
    X.presheaf.map (homOfLE (le_top (a := U))).op ≫ g.appLE U V e =
      g.appTop ≫ Y.presheaf.map (homOfLE (le_top (a := V))).op :=
  Scheme.Hom.map_appLE g e (homOfLE le_top).op

/-- `resTop_appLE` applied to a section. -/
theorem appLE_resTop {Y X : Scheme.{u}} (g : Y ⟶ X) {U : X.Opens} {V : Y.Opens}
    (e : V ≤ g ⁻¹ᵁ U) (a : Γ(X, ⊤)) :
    (g.appLE U V e).hom (resTop U a) = resTop V (g.appTop a) :=
  CategoryTheory.ConcreteCategory.congr_hom (resTop_appLE g e) a

/-- On the open where `s i` generates, the ring map of the pulled-back sections is the ring map of
`s`, followed by pullback of functions. -/
private theorem appLE_comp_projAwayHom {Y X : Scheme.{u}} {n : ℕ} (g : Y ⟶ X)
    (s : Fin (n + 1) → Γ(X, ⊤)) (i : Fin (n + 1))
    (e : Y.basicOpen (sectionsHom (fun j ↦ g.appTop (s j)) (MvPolynomial.X i)) ≤
      g ⁻¹ᵁ X.basicOpen (sectionsHom s (MvPolynomial.X i))) :
    (g.appLE _ _ e).hom.comp
        (projAwayHom (coordGrading.{u} n) (sectionsHom s)) =
      projAwayHom (coordGrading.{u} n) (sectionsHom fun j ↦ g.appTop (s j)) := by
  have hd := X_mem_coordGrading_one.{u} i
  refine away_ringHom_ext _ hd fun k p hp ↦ ?_
  have hv : resTop (X.basicOpen (sectionsHom s (MvPolynomial.X i)))
        (sectionsHom s (MvPolynomial.X i)) *
      resTopBasicOpenInv (sectionsHom s (MvPolynomial.X i)) = 1 :=
    (isUnit_resTop_basicOpen _).unit.mul_inv
  have hv' := mul_map_eq_one (g.appLE _ _ e).hom hv
    ((appLE_resTop g e _).trans (congrArg _ (sectionsHom_appTop g s (MvPolynomial.X i)).symm))
  rw [RingHom.comp_apply,
    projAwayHom_apply_mk_of_mul_eq_one _ (sectionsHom s) hd k p hp hv,
    projAwayHom_apply_mk_of_mul_eq_one _ (sectionsHom fun j ↦ g.appTop (s j)) hd k p hp hv',
    map_mul, map_pow, appLE_resTop, sectionsHom_appTop g s p]

/-- For `g : Y ⟶ X`, the morphism to projective space of a family of sections on `X`, preceded by
`g`, is that of the pulled back family. -/
theorem comp_toProjectiveSpaceAtUniverse {Y : Scheme.{u}} (g : Y ⟶ X) (s : Fin (n + 1) → Γ(X, ⊤))
    (hs : Ideal.span (Set.range s) = ⊤)
    (hgs : Ideal.span (Set.range fun i ↦ g.appTop (s i)) = ⊤) :
    g ≫ toProjectiveSpaceAtUniverse s hs =
      toProjectiveSpaceAtUniverse (fun i ↦ g.appTop (s i)) hgs := by
  have hcov : IsOpenCover (fun i : Fin (n + 1) ↦
      Y.basicOpen (sectionsHom (fun j ↦ g.appTop (s j)) (MvPolynomial.X i))) := by
    simpa [IsOpenCover] using iSup_basicOpen_eq_top (fun j ↦ g.appTop (s j)) hgs
  refine (Y.openCoverOfIsOpenCover _ hcov).hom_ext _ _ fun (i : Fin (n + 1)) ↦ ?_
  have hd := X_mem_coordGrading_one.{u} i
  have he : Y.basicOpen (sectionsHom (fun j ↦ g.appTop (s j)) (MvPolynomial.X i)) ≤
      g ⁻¹ᵁ X.basicOpen (sectionsHom s (MvPolynomial.X i)) := by
    rw [sectionsHom_X, sectionsHom_X, Scheme.preimage_basicOpen]
    exact le_rfl
  rw [Scheme.openCoverOfIsOpenCover_f]
  exact (comp_eq_comp_of_restrict (g.resLE _ _ he) _ _ g _ _ _ _ _
    (Scheme.Hom.resLE_comp_ι _ _)
    (toBasicOpenOfGlobalSections_eq_of_projAwayHom_resLE (coordGrading.{u} n) g (sectionsHom s)
      (sectionsHom fun j ↦ g.appTop (s j)) Nat.one_pos hd he (appLE_comp_projAwayHom g s i he))
    (ι_comp_fromOfGlobalSections _ (sectionsHom s) _ Nat.one_pos hd)
    (ι_comp_fromOfGlobalSections _ (sectionsHom fun j ↦ g.appTop (s j)) _ Nat.one_pos hd)).symm

end Statements

end DCAG.ProjGlobalSectionsAppTop
